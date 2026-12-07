import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q010
import roots.K28Q011

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G037
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem107 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C107.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem108 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C108.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem109 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C109.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem110 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C110.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row137248
local instance : Fact (Nat.Prime 243109) := ⟨Elkies28.K28Q010.datum083.prime⟩
noncomputable def split : SplitData 243109 where
  t0 := Elkies28.K28Q010.datum083.translatedRoot
  t1 := Elkies28.K28Q010.datum084.translatedRoot
  t2 := Elkies28.K28Q010.datum085.translatedRoot
  exponent := Elkies28.K28Q010.datum083.exponent
  root0 := Elkies28.K28Q010.datum083.root
  root1 := Elkies28.K28Q010.datum084.root
  root2 := Elkies28.K28Q010.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21500, by decide⟩ ⟨21501, by decide⟩ ⟨21502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137248) = [(21500, 2), (21501, 2), (21502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum083 (mem107 Elkies28.K28Q010.datum083 hm0) ⟨21500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum084 (mem107 Elkies28.K28Q010.datum084 hm1) ⟨21501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum085 (mem107 Elkies28.K28Q010.datum085 hm2) ⟨21502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137248

namespace Row137249
local instance : Fact (Nat.Prime 243119) := ⟨Elkies28.K28Q010.datum086.prime⟩
noncomputable def split : SplitData 243119 where
  t0 := Elkies28.K28Q010.datum086.translatedRoot
  t1 := Elkies28.K28Q010.datum087.translatedRoot
  t2 := Elkies28.K28Q010.datum088.translatedRoot
  exponent := Elkies28.K28Q010.datum086.exponent
  root0 := Elkies28.K28Q010.datum086.root
  root1 := Elkies28.K28Q010.datum087.root
  root2 := Elkies28.K28Q010.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21503, by decide⟩ ⟨21504, by decide⟩ ⟨21505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137249) = [(21503, 2), (21504, 2), (21505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum086 (mem107 Elkies28.K28Q010.datum086 hm0) ⟨21503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum087 (mem107 Elkies28.K28Q010.datum087 hm1) ⟨21504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum088 (mem107 Elkies28.K28Q010.datum088 hm2) ⟨21505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137249

namespace Row137250
local instance : Fact (Nat.Prime 243121) := ⟨Elkies28.K28Q010.datum089.prime⟩
noncomputable def split : SplitData 243121 where
  t0 := Elkies28.K28Q010.datum089.translatedRoot
  t1 := Elkies28.K28Q010.datum090.translatedRoot
  t2 := Elkies28.K28Q010.datum091.translatedRoot
  exponent := Elkies28.K28Q010.datum089.exponent
  root0 := Elkies28.K28Q010.datum089.root
  root1 := Elkies28.K28Q010.datum090.root
  root2 := Elkies28.K28Q010.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21506, by decide⟩ ⟨21507, by decide⟩ ⟨21508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137250) = [(21506, 2), (21507, 2), (21508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum089 (mem107 Elkies28.K28Q010.datum089 hm0) ⟨21506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum090 (mem107 Elkies28.K28Q010.datum090 hm1) ⟨21507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum091 (mem107 Elkies28.K28Q010.datum091 hm2) ⟨21508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137250

namespace Row137251
local instance : Fact (Nat.Prime 243149) := ⟨Elkies28.K28Q010.datum093.prime⟩
noncomputable def split : SplitData 243149 where
  t0 := Elkies28.K28Q010.datum093.translatedRoot
  t1 := Elkies28.K28Q010.datum094.translatedRoot
  t2 := Elkies28.K28Q010.datum095.translatedRoot
  exponent := Elkies28.K28Q010.datum093.exponent
  root0 := Elkies28.K28Q010.datum093.root
  root1 := Elkies28.K28Q010.datum094.root
  root2 := Elkies28.K28Q010.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21510, by decide⟩ ⟨21511, by decide⟩ ⟨21512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137251) = [(21510, 2), (21511, 2), (21512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum093 (mem107 Elkies28.K28Q010.datum093 hm0) ⟨21510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum094 (mem107 Elkies28.K28Q010.datum094 hm1) ⟨21511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum095 (mem107 Elkies28.K28Q010.datum095 hm2) ⟨21512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137251

namespace Row137252
local instance : Fact (Nat.Prime 243161) := ⟨Elkies28.K28Q010.datum096.prime⟩
noncomputable def split : SplitData 243161 where
  t0 := Elkies28.K28Q010.datum096.translatedRoot
  t1 := Elkies28.K28Q010.datum097.translatedRoot
  t2 := Elkies28.K28Q010.datum098.translatedRoot
  exponent := Elkies28.K28Q010.datum096.exponent
  root0 := Elkies28.K28Q010.datum096.root
  root1 := Elkies28.K28Q010.datum097.root
  root2 := Elkies28.K28Q010.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21513, by decide⟩ ⟨21514, by decide⟩ ⟨21515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137252) = [(21513, 2), (21514, 2), (21515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum096 (mem107 Elkies28.K28Q010.datum096 hm0) ⟨21513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum097 (mem107 Elkies28.K28Q010.datum097 hm1) ⟨21514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum098 (mem107 Elkies28.K28Q010.datum098 hm2) ⟨21515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137252

namespace Row137253
local instance : Fact (Nat.Prime 243263) := ⟨Elkies28.K28Q010.datum104.prime⟩
noncomputable def split : SplitData 243263 where
  t0 := Elkies28.K28Q010.datum104.translatedRoot
  t1 := Elkies28.K28Q010.datum105.translatedRoot
  t2 := Elkies28.K28Q010.datum106.translatedRoot
  exponent := Elkies28.K28Q010.datum104.exponent
  root0 := Elkies28.K28Q010.datum104.root
  root1 := Elkies28.K28Q010.datum105.root
  root2 := Elkies28.K28Q010.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21521, by decide⟩ ⟨21522, by decide⟩ ⟨21523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137253) = [(21521, 2), (21522, 2), (21523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum104 (mem107 Elkies28.K28Q010.datum104 hm0) ⟨21521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum105 (mem107 Elkies28.K28Q010.datum105 hm1) ⟨21522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum106 (mem107 Elkies28.K28Q010.datum106 hm2) ⟨21523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137253

namespace Row137254
local instance : Fact (Nat.Prime 243311) := ⟨Elkies28.K28Q010.datum107.prime⟩
noncomputable def split : SplitData 243311 where
  t0 := Elkies28.K28Q010.datum107.translatedRoot
  t1 := Elkies28.K28Q010.datum108.translatedRoot
  t2 := Elkies28.K28Q010.datum109.translatedRoot
  exponent := Elkies28.K28Q010.datum107.exponent
  root0 := Elkies28.K28Q010.datum107.root
  root1 := Elkies28.K28Q010.datum108.root
  root2 := Elkies28.K28Q010.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21524, by decide⟩ ⟨21525, by decide⟩ ⟨21526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137254) = [(21524, 2), (21525, 2), (21526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum107 (mem107 Elkies28.K28Q010.datum107 hm0) ⟨21524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum108 (mem107 Elkies28.K28Q010.datum108 hm1) ⟨21525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum109 (mem107 Elkies28.K28Q010.datum109 hm2) ⟨21526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137254

namespace Row137255
local instance : Fact (Nat.Prime 243421) := ⟨Elkies28.K28Q010.datum112.prime⟩
noncomputable def split : SplitData 243421 where
  t0 := Elkies28.K28Q010.datum112.translatedRoot
  t1 := Elkies28.K28Q010.datum113.translatedRoot
  t2 := Elkies28.K28Q010.datum114.translatedRoot
  exponent := Elkies28.K28Q010.datum112.exponent
  root0 := Elkies28.K28Q010.datum112.root
  root1 := Elkies28.K28Q010.datum113.root
  root2 := Elkies28.K28Q010.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21529, by decide⟩ ⟨21530, by decide⟩ ⟨21531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137255) = [(21529, 2), (21530, 2), (21531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum112 (mem107 Elkies28.K28Q010.datum112 hm0) ⟨21529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum113 (mem107 Elkies28.K28Q010.datum113 hm1) ⟨21530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum114 (mem107 Elkies28.K28Q010.datum114 hm2) ⟨21531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137255

namespace Row137256
local instance : Fact (Nat.Prime 243469) := ⟨Elkies28.K28Q010.datum117.prime⟩
noncomputable def split : SplitData 243469 where
  t0 := Elkies28.K28Q010.datum117.translatedRoot
  t1 := Elkies28.K28Q010.datum118.translatedRoot
  t2 := Elkies28.K28Q010.datum119.translatedRoot
  exponent := Elkies28.K28Q010.datum117.exponent
  root0 := Elkies28.K28Q010.datum117.root
  root1 := Elkies28.K28Q010.datum118.root
  root2 := Elkies28.K28Q010.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21534, by decide⟩ ⟨21535, by decide⟩ ⟨21536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137256) = [(21534, 2), (21535, 2), (21536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum117 (mem107 Elkies28.K28Q010.datum117 hm0) ⟨21534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum118 (mem107 Elkies28.K28Q010.datum118 hm1) ⟨21535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum119 (mem107 Elkies28.K28Q010.datum119 hm2) ⟨21536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137256

namespace Row137257
local instance : Fact (Nat.Prime 243517) := ⟨Elkies28.K28Q010.datum121.prime⟩
noncomputable def split : SplitData 243517 where
  t0 := Elkies28.K28Q010.datum121.translatedRoot
  t1 := Elkies28.K28Q010.datum122.translatedRoot
  t2 := Elkies28.K28Q010.datum123.translatedRoot
  exponent := Elkies28.K28Q010.datum121.exponent
  root0 := Elkies28.K28Q010.datum121.root
  root1 := Elkies28.K28Q010.datum122.root
  root2 := Elkies28.K28Q010.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21538, by decide⟩ ⟨21539, by decide⟩ ⟨21540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137257) = [(21538, 2), (21539, 2), (21540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum121 (mem107 Elkies28.K28Q010.datum121 hm0) ⟨21538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum122 (mem107 Elkies28.K28Q010.datum122 hm1) ⟨21539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum123 (mem107 Elkies28.K28Q010.datum123 hm2) ⟨21540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137257

namespace Row137258
local instance : Fact (Nat.Prime 243533) := ⟨Elkies28.K28Q010.datum125.prime⟩
noncomputable def split : SplitData 243533 where
  t0 := Elkies28.K28Q010.datum125.translatedRoot
  t1 := Elkies28.K28Q010.datum126.translatedRoot
  t2 := Elkies28.K28Q010.datum127.translatedRoot
  exponent := Elkies28.K28Q010.datum125.exponent
  root0 := Elkies28.K28Q010.datum125.root
  root1 := Elkies28.K28Q010.datum126.root
  root2 := Elkies28.K28Q010.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21542, by decide⟩ ⟨21543, by decide⟩ ⟨21544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137258) = [(21542, 2), (21543, 2), (21544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum125 (mem107 Elkies28.K28Q010.datum125 hm0) ⟨21542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum126 (mem107 Elkies28.K28Q010.datum126 hm1) ⟨21543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum127 (mem107 Elkies28.K28Q010.datum127 hm2) ⟨21544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137258

namespace Row137259
local instance : Fact (Nat.Prime 243671) := ⟨Elkies28.K28Q010.datum134.prime⟩
noncomputable def split : SplitData 243671 where
  t0 := Elkies28.K28Q010.datum134.translatedRoot
  t1 := Elkies28.K28Q010.datum135.translatedRoot
  t2 := Elkies28.K28Q010.datum136.translatedRoot
  exponent := Elkies28.K28Q010.datum134.exponent
  root0 := Elkies28.K28Q010.datum134.root
  root1 := Elkies28.K28Q010.datum135.root
  root2 := Elkies28.K28Q010.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21551, by decide⟩ ⟨21552, by decide⟩ ⟨21553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137259) = [(21551, 2), (21552, 2), (21553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum134 (mem107 Elkies28.K28Q010.datum134 hm0) ⟨21551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum135 (mem107 Elkies28.K28Q010.datum135 hm1) ⟨21552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum136 (mem107 Elkies28.K28Q010.datum136 hm2) ⟨21553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137259

namespace Row137260
local instance : Fact (Nat.Prime 243863) := ⟨Elkies28.K28Q010.datum147.prime⟩
noncomputable def split : SplitData 243863 where
  t0 := Elkies28.K28Q010.datum147.translatedRoot
  t1 := Elkies28.K28Q010.datum148.translatedRoot
  t2 := Elkies28.K28Q010.datum149.translatedRoot
  exponent := Elkies28.K28Q010.datum147.exponent
  root0 := Elkies28.K28Q010.datum147.root
  root1 := Elkies28.K28Q010.datum148.root
  root2 := Elkies28.K28Q010.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21564, by decide⟩ ⟨21565, by decide⟩ ⟨21566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137260) = [(21564, 2), (21565, 2), (21566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum147 (mem107 Elkies28.K28Q010.datum147 hm0) ⟨21564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum148 (mem107 Elkies28.K28Q010.datum148 hm1) ⟨21565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum149 (mem107 Elkies28.K28Q010.datum149 hm2) ⟨21566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137260

namespace Row137261
local instance : Fact (Nat.Prime 244121) := ⟨Elkies28.K28Q010.datum155.prime⟩
noncomputable def split : SplitData 244121 where
  t0 := Elkies28.K28Q010.datum155.translatedRoot
  t1 := Elkies28.K28Q010.datum156.translatedRoot
  t2 := Elkies28.K28Q010.datum157.translatedRoot
  exponent := Elkies28.K28Q010.datum155.exponent
  root0 := Elkies28.K28Q010.datum155.root
  root1 := Elkies28.K28Q010.datum156.root
  root2 := Elkies28.K28Q010.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21572, by decide⟩ ⟨21573, by decide⟩ ⟨21574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137261) = [(21572, 2), (21573, 2), (21574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum155 (mem107 Elkies28.K28Q010.datum155 hm0) ⟨21572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum156 (mem107 Elkies28.K28Q010.datum156 hm1) ⟨21573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum157 (mem107 Elkies28.K28Q010.datum157 hm2) ⟨21574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137261

namespace Row137262
local instance : Fact (Nat.Prime 244177) := ⟨Elkies28.K28Q010.datum159.prime⟩
noncomputable def split : SplitData 244177 where
  t0 := Elkies28.K28Q010.datum159.translatedRoot
  t1 := Elkies28.K28Q010.datum160.translatedRoot
  t2 := Elkies28.K28Q010.datum161.translatedRoot
  exponent := Elkies28.K28Q010.datum159.exponent
  root0 := Elkies28.K28Q010.datum159.root
  root1 := Elkies28.K28Q010.datum160.root
  root2 := Elkies28.K28Q010.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21576, by decide⟩ ⟨21577, by decide⟩ ⟨21578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137262) = [(21576, 2), (21577, 2), (21578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum159 (mem107 Elkies28.K28Q010.datum159 hm0) ⟨21576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum160 (mem107 Elkies28.K28Q010.datum160 hm1) ⟨21577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum161 (mem107 Elkies28.K28Q010.datum161 hm2) ⟨21578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137262

namespace Row137263
local instance : Fact (Nat.Prime 244247) := ⟨Elkies28.K28Q010.datum162.prime⟩
noncomputable def split : SplitData 244247 where
  t0 := Elkies28.K28Q010.datum162.translatedRoot
  t1 := Elkies28.K28Q010.datum163.translatedRoot
  t2 := Elkies28.K28Q010.datum164.translatedRoot
  exponent := Elkies28.K28Q010.datum162.exponent
  root0 := Elkies28.K28Q010.datum162.root
  root1 := Elkies28.K28Q010.datum163.root
  root2 := Elkies28.K28Q010.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21579, by decide⟩ ⟨21580, by decide⟩ ⟨21581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137263) = [(21579, 2), (21580, 2), (21581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum162 (mem107 Elkies28.K28Q010.datum162 hm0) ⟨21579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum163 (mem107 Elkies28.K28Q010.datum163 hm1) ⟨21580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum164 (mem107 Elkies28.K28Q010.datum164 hm2) ⟨21581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137263

namespace Row137264
local instance : Fact (Nat.Prime 244403) := ⟨Elkies28.K28Q010.datum174.prime⟩
noncomputable def split : SplitData 244403 where
  t0 := Elkies28.K28Q010.datum174.translatedRoot
  t1 := Elkies28.K28Q010.datum175.translatedRoot
  t2 := Elkies28.K28Q010.datum176.translatedRoot
  exponent := Elkies28.K28Q010.datum174.exponent
  root0 := Elkies28.K28Q010.datum174.root
  root1 := Elkies28.K28Q010.datum175.root
  root2 := Elkies28.K28Q010.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21591, by decide⟩ ⟨21592, by decide⟩ ⟨21593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137264) = [(21591, 2), (21592, 2), (21593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum174 (mem107 Elkies28.K28Q010.datum174 hm0) ⟨21591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum175 (mem107 Elkies28.K28Q010.datum175 hm1) ⟨21592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum176 (mem107 Elkies28.K28Q010.datum176 hm2) ⟨21593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137264

namespace Row137265
local instance : Fact (Nat.Prime 244493) := ⟨Elkies28.K28Q010.datum185.prime⟩
noncomputable def split : SplitData 244493 where
  t0 := Elkies28.K28Q010.datum185.translatedRoot
  t1 := Elkies28.K28Q010.datum186.translatedRoot
  t2 := Elkies28.K28Q010.datum187.translatedRoot
  exponent := Elkies28.K28Q010.datum185.exponent
  root0 := Elkies28.K28Q010.datum185.root
  root1 := Elkies28.K28Q010.datum186.root
  root2 := Elkies28.K28Q010.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21602, by decide⟩ ⟨21603, by decide⟩ ⟨21604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137265) = [(21602, 2), (21603, 2), (21604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum185 (mem108 Elkies28.K28Q010.datum185 hm0) ⟨21602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum186 (mem108 Elkies28.K28Q010.datum186 hm1) ⟨21603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum187 (mem108 Elkies28.K28Q010.datum187 hm2) ⟨21604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137265

namespace Row137266
local instance : Fact (Nat.Prime 244507) := ⟨Elkies28.K28Q010.datum188.prime⟩
noncomputable def split : SplitData 244507 where
  t0 := Elkies28.K28Q010.datum188.translatedRoot
  t1 := Elkies28.K28Q010.datum189.translatedRoot
  t2 := Elkies28.K28Q010.datum190.translatedRoot
  exponent := Elkies28.K28Q010.datum188.exponent
  root0 := Elkies28.K28Q010.datum188.root
  root1 := Elkies28.K28Q010.datum189.root
  root2 := Elkies28.K28Q010.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21605, by decide⟩ ⟨21606, by decide⟩ ⟨21607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137266) = [(21605, 2), (21606, 2), (21607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum188 (mem108 Elkies28.K28Q010.datum188 hm0) ⟨21605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum189 (mem108 Elkies28.K28Q010.datum189 hm1) ⟨21606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum190 (mem108 Elkies28.K28Q010.datum190 hm2) ⟨21607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137266

namespace Row137267
local instance : Fact (Nat.Prime 244691) := ⟨Elkies28.K28Q010.datum197.prime⟩
noncomputable def split : SplitData 244691 where
  t0 := Elkies28.K28Q010.datum197.translatedRoot
  t1 := Elkies28.K28Q010.datum198.translatedRoot
  t2 := Elkies28.K28Q010.datum199.translatedRoot
  exponent := Elkies28.K28Q010.datum197.exponent
  root0 := Elkies28.K28Q010.datum197.root
  root1 := Elkies28.K28Q010.datum198.root
  root2 := Elkies28.K28Q010.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21614, by decide⟩ ⟨21615, by decide⟩ ⟨21616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137267) = [(21614, 2), (21615, 2), (21616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum197 (mem108 Elkies28.K28Q010.datum197 hm0) ⟨21614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum198 (mem108 Elkies28.K28Q010.datum198 hm1) ⟨21615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum199 (mem108 Elkies28.K28Q010.datum199 hm2) ⟨21616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137267

namespace Row137268
local instance : Fact (Nat.Prime 244703) := ⟨Elkies28.K28Q010.datum200.prime⟩
noncomputable def split : SplitData 244703 where
  t0 := Elkies28.K28Q010.datum200.translatedRoot
  t1 := Elkies28.K28Q010.datum201.translatedRoot
  t2 := Elkies28.K28Q010.datum202.translatedRoot
  exponent := Elkies28.K28Q010.datum200.exponent
  root0 := Elkies28.K28Q010.datum200.root
  root1 := Elkies28.K28Q010.datum201.root
  root2 := Elkies28.K28Q010.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21617, by decide⟩ ⟨21618, by decide⟩ ⟨21619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137268) = [(21617, 2), (21618, 2), (21619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum200 (mem108 Elkies28.K28Q010.datum200 hm0) ⟨21617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum201 (mem108 Elkies28.K28Q010.datum201 hm1) ⟨21618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum202 (mem108 Elkies28.K28Q010.datum202 hm2) ⟨21619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137268

namespace Row137269
local instance : Fact (Nat.Prime 244841) := ⟨Elkies28.K28Q010.datum210.prime⟩
noncomputable def split : SplitData 244841 where
  t0 := Elkies28.K28Q010.datum210.translatedRoot
  t1 := Elkies28.K28Q010.datum211.translatedRoot
  t2 := Elkies28.K28Q010.datum212.translatedRoot
  exponent := Elkies28.K28Q010.datum210.exponent
  root0 := Elkies28.K28Q010.datum210.root
  root1 := Elkies28.K28Q010.datum211.root
  root2 := Elkies28.K28Q010.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21627, by decide⟩ ⟨21628, by decide⟩ ⟨21629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137269) = [(21627, 2), (21628, 2), (21629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum210 (mem108 Elkies28.K28Q010.datum210 hm0) ⟨21627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum211 (mem108 Elkies28.K28Q010.datum211 hm1) ⟨21628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum212 (mem108 Elkies28.K28Q010.datum212 hm2) ⟨21629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137269

namespace Row137270
local instance : Fact (Nat.Prime 244939) := ⟨Elkies28.K28Q010.datum219.prime⟩
noncomputable def split : SplitData 244939 where
  t0 := Elkies28.K28Q010.datum219.translatedRoot
  t1 := Elkies28.K28Q010.datum220.translatedRoot
  t2 := Elkies28.K28Q010.datum221.translatedRoot
  exponent := Elkies28.K28Q010.datum219.exponent
  root0 := Elkies28.K28Q010.datum219.root
  root1 := Elkies28.K28Q010.datum220.root
  root2 := Elkies28.K28Q010.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21636, by decide⟩ ⟨21637, by decide⟩ ⟨21638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137270) = [(21636, 2), (21637, 2), (21638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum219 (mem108 Elkies28.K28Q010.datum219 hm0) ⟨21636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum220 (mem108 Elkies28.K28Q010.datum220 hm1) ⟨21637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum221 (mem108 Elkies28.K28Q010.datum221 hm2) ⟨21638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137270

namespace Row137271
local instance : Fact (Nat.Prime 244957) := ⟨Elkies28.K28Q010.datum222.prime⟩
noncomputable def split : SplitData 244957 where
  t0 := Elkies28.K28Q010.datum222.translatedRoot
  t1 := Elkies28.K28Q010.datum223.translatedRoot
  t2 := Elkies28.K28Q010.datum224.translatedRoot
  exponent := Elkies28.K28Q010.datum222.exponent
  root0 := Elkies28.K28Q010.datum222.root
  root1 := Elkies28.K28Q010.datum223.root
  root2 := Elkies28.K28Q010.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21639, by decide⟩ ⟨21640, by decide⟩ ⟨21641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137271) = [(21639, 2), (21640, 2), (21641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum222 (mem108 Elkies28.K28Q010.datum222 hm0) ⟨21639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum223 (mem108 Elkies28.K28Q010.datum223 hm1) ⟨21640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum224 (mem108 Elkies28.K28Q010.datum224 hm2) ⟨21641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137271

namespace Row137272
local instance : Fact (Nat.Prime 245071) := ⟨Elkies28.K28Q010.datum230.prime⟩
noncomputable def split : SplitData 245071 where
  t0 := Elkies28.K28Q010.datum230.translatedRoot
  t1 := Elkies28.K28Q010.datum231.translatedRoot
  t2 := Elkies28.K28Q010.datum232.translatedRoot
  exponent := Elkies28.K28Q010.datum230.exponent
  root0 := Elkies28.K28Q010.datum230.root
  root1 := Elkies28.K28Q010.datum231.root
  root2 := Elkies28.K28Q010.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21647, by decide⟩ ⟨21648, by decide⟩ ⟨21649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137272) = [(21647, 2), (21648, 2), (21649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum230 (mem108 Elkies28.K28Q010.datum230 hm0) ⟨21647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum231 (mem108 Elkies28.K28Q010.datum231 hm1) ⟨21648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum232 (mem108 Elkies28.K28Q010.datum232 hm2) ⟨21649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137272

namespace Row137273
local instance : Fact (Nat.Prime 245279) := ⟨Elkies28.K28Q010.datum243.prime⟩
noncomputable def split : SplitData 245279 where
  t0 := Elkies28.K28Q010.datum243.translatedRoot
  t1 := Elkies28.K28Q010.datum244.translatedRoot
  t2 := Elkies28.K28Q010.datum245.translatedRoot
  exponent := Elkies28.K28Q010.datum243.exponent
  root0 := Elkies28.K28Q010.datum243.root
  root1 := Elkies28.K28Q010.datum244.root
  root2 := Elkies28.K28Q010.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21660, by decide⟩ ⟨21661, by decide⟩ ⟨21662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137273) = [(21660, 2), (21661, 2), (21662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum243 (mem108 Elkies28.K28Q010.datum243 hm0) ⟨21660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum244 (mem108 Elkies28.K28Q010.datum244 hm1) ⟨21661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum245 (mem108 Elkies28.K28Q010.datum245 hm2) ⟨21662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137273

namespace Row137274
local instance : Fact (Nat.Prime 245339) := ⟨Elkies28.K28Q010.datum249.prime⟩
noncomputable def split : SplitData 245339 where
  t0 := Elkies28.K28Q010.datum249.translatedRoot
  t1 := Elkies28.K28Q010.datum250.translatedRoot
  t2 := Elkies28.K28Q010.datum251.translatedRoot
  exponent := Elkies28.K28Q010.datum249.exponent
  root0 := Elkies28.K28Q010.datum249.root
  root1 := Elkies28.K28Q010.datum250.root
  root2 := Elkies28.K28Q010.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21666, by decide⟩ ⟨21667, by decide⟩ ⟨21668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137274) = [(21666, 2), (21667, 2), (21668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum249 (mem108 Elkies28.K28Q010.datum249 hm0) ⟨21666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum250 (mem108 Elkies28.K28Q010.datum250 hm1) ⟨21667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum251 (mem108 Elkies28.K28Q010.datum251 hm2) ⟨21668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137274

namespace Row137275
local instance : Fact (Nat.Prime 245419) := ⟨Elkies28.K28Q010.datum252.prime⟩
noncomputable def split : SplitData 245419 where
  t0 := Elkies28.K28Q010.datum252.translatedRoot
  t1 := Elkies28.K28Q010.datum253.translatedRoot
  t2 := Elkies28.K28Q010.datum254.translatedRoot
  exponent := Elkies28.K28Q010.datum252.exponent
  root0 := Elkies28.K28Q010.datum252.root
  root1 := Elkies28.K28Q010.datum253.root
  root2 := Elkies28.K28Q010.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21669, by decide⟩ ⟨21670, by decide⟩ ⟨21671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137275) = [(21669, 2), (21670, 2), (21671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum252 (mem108 Elkies28.K28Q010.datum252 hm0) ⟨21669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum253 (mem108 Elkies28.K28Q010.datum253 hm1) ⟨21670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum254 (mem108 Elkies28.K28Q010.datum254 hm2) ⟨21671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137275

namespace Row137276
local instance : Fact (Nat.Prime 245527) := ⟨Elkies28.K28Q010.datum258.prime⟩
noncomputable def split : SplitData 245527 where
  t0 := Elkies28.K28Q010.datum258.translatedRoot
  t1 := Elkies28.K28Q010.datum259.translatedRoot
  t2 := Elkies28.K28Q010.datum260.translatedRoot
  exponent := Elkies28.K28Q010.datum258.exponent
  root0 := Elkies28.K28Q010.datum258.root
  root1 := Elkies28.K28Q010.datum259.root
  root2 := Elkies28.K28Q010.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21675, by decide⟩ ⟨21676, by decide⟩ ⟨21677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137276) = [(21675, 2), (21676, 2), (21677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum258 (mem108 Elkies28.K28Q010.datum258 hm0) ⟨21675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum259 (mem108 Elkies28.K28Q010.datum259 hm1) ⟨21676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum260 (mem108 Elkies28.K28Q010.datum260 hm2) ⟨21677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137276

namespace Row137277
local instance : Fact (Nat.Prime 245593) := ⟨Elkies28.K28Q010.datum263.prime⟩
noncomputable def split : SplitData 245593 where
  t0 := Elkies28.K28Q010.datum263.translatedRoot
  t1 := Elkies28.K28Q010.datum264.translatedRoot
  t2 := Elkies28.K28Q010.datum265.translatedRoot
  exponent := Elkies28.K28Q010.datum263.exponent
  root0 := Elkies28.K28Q010.datum263.root
  root1 := Elkies28.K28Q010.datum264.root
  root2 := Elkies28.K28Q010.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21680, by decide⟩ ⟨21681, by decide⟩ ⟨21682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137277) = [(21680, 2), (21681, 2), (21682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum263 (mem108 Elkies28.K28Q010.datum263 hm0) ⟨21680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum264 (mem108 Elkies28.K28Q010.datum264 hm1) ⟨21681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum265 (mem108 Elkies28.K28Q010.datum265 hm2) ⟨21682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137277

namespace Row137278
local instance : Fact (Nat.Prime 245639) := ⟨Elkies28.K28Q010.datum269.prime⟩
noncomputable def split : SplitData 245639 where
  t0 := Elkies28.K28Q010.datum269.translatedRoot
  t1 := Elkies28.K28Q010.datum270.translatedRoot
  t2 := Elkies28.K28Q010.datum271.translatedRoot
  exponent := Elkies28.K28Q010.datum269.exponent
  root0 := Elkies28.K28Q010.datum269.root
  root1 := Elkies28.K28Q010.datum270.root
  root2 := Elkies28.K28Q010.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21686, by decide⟩ ⟨21687, by decide⟩ ⟨21688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137278) = [(21686, 2), (21687, 2), (21688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum269 (mem108 Elkies28.K28Q010.datum269 hm0) ⟨21686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum270 (mem108 Elkies28.K28Q010.datum270 hm1) ⟨21687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum271 (mem108 Elkies28.K28Q010.datum271 hm2) ⟨21688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137278

namespace Row137279
local instance : Fact (Nat.Prime 245723) := ⟨Elkies28.K28Q010.datum276.prime⟩
noncomputable def split : SplitData 245723 where
  t0 := Elkies28.K28Q010.datum276.translatedRoot
  t1 := Elkies28.K28Q010.datum277.translatedRoot
  t2 := Elkies28.K28Q010.datum278.translatedRoot
  exponent := Elkies28.K28Q010.datum276.exponent
  root0 := Elkies28.K28Q010.datum276.root
  root1 := Elkies28.K28Q010.datum277.root
  root2 := Elkies28.K28Q010.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21693, by decide⟩ ⟨21694, by decide⟩ ⟨21695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137279) = [(21693, 2), (21694, 2), (21695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum276 (mem108 Elkies28.K28Q010.datum276 hm0) ⟨21693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum277 (mem108 Elkies28.K28Q010.datum277 hm1) ⟨21694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum278 (mem108 Elkies28.K28Q010.datum278 hm2) ⟨21695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137279

namespace Row137280
local instance : Fact (Nat.Prime 245771) := ⟨Elkies28.K28Q010.datum283.prime⟩
noncomputable def split : SplitData 245771 where
  t0 := Elkies28.K28Q010.datum283.translatedRoot
  t1 := Elkies28.K28Q010.datum284.translatedRoot
  t2 := Elkies28.K28Q010.datum285.translatedRoot
  exponent := Elkies28.K28Q010.datum283.exponent
  root0 := Elkies28.K28Q010.datum283.root
  root1 := Elkies28.K28Q010.datum284.root
  root2 := Elkies28.K28Q010.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21700, by decide⟩ ⟨21701, by decide⟩ ⟨21702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137280) = [(21700, 2), (21701, 2), (21702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum283 (mem108 Elkies28.K28Q010.datum283 hm0) ⟨21700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum284 (mem108 Elkies28.K28Q010.datum284 hm1) ⟨21701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum285 (mem108 Elkies28.K28Q010.datum285 hm2) ⟨21702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137280

namespace Row137281
local instance : Fact (Nat.Prime 245863) := ⟨Elkies28.K28Q010.datum289.prime⟩
noncomputable def split : SplitData 245863 where
  t0 := Elkies28.K28Q010.datum289.translatedRoot
  t1 := Elkies28.K28Q010.datum290.translatedRoot
  t2 := Elkies28.K28Q010.datum291.translatedRoot
  exponent := Elkies28.K28Q010.datum289.exponent
  root0 := Elkies28.K28Q010.datum289.root
  root1 := Elkies28.K28Q010.datum290.root
  root2 := Elkies28.K28Q010.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21706, by decide⟩ ⟨21707, by decide⟩ ⟨21708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137281) = [(21706, 2), (21707, 2), (21708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum289 (mem108 Elkies28.K28Q010.datum289 hm0) ⟨21706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum290 (mem108 Elkies28.K28Q010.datum290 hm1) ⟨21707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum291 (mem108 Elkies28.K28Q010.datum291 hm2) ⟨21708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137281

namespace Row137282
local instance : Fact (Nat.Prime 245899) := ⟨Elkies28.K28Q010.datum293.prime⟩
noncomputable def split : SplitData 245899 where
  t0 := Elkies28.K28Q010.datum293.translatedRoot
  t1 := Elkies28.K28Q010.datum294.translatedRoot
  t2 := Elkies28.K28Q010.datum295.translatedRoot
  exponent := Elkies28.K28Q010.datum293.exponent
  root0 := Elkies28.K28Q010.datum293.root
  root1 := Elkies28.K28Q010.datum294.root
  root2 := Elkies28.K28Q010.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21710, by decide⟩ ⟨21711, by decide⟩ ⟨21712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137282) = [(21710, 2), (21711, 2), (21712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum293 (mem108 Elkies28.K28Q010.datum293 hm0) ⟨21710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum294 (mem108 Elkies28.K28Q010.datum294 hm1) ⟨21711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum295 (mem108 Elkies28.K28Q010.datum295 hm2) ⟨21712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137282

namespace Row137283
local instance : Fact (Nat.Prime 245983) := ⟨Elkies28.K28Q010.datum300.prime⟩
noncomputable def split : SplitData 245983 where
  t0 := Elkies28.K28Q010.datum300.translatedRoot
  t1 := Elkies28.K28Q010.datum301.translatedRoot
  t2 := Elkies28.K28Q010.datum302.translatedRoot
  exponent := Elkies28.K28Q010.datum300.exponent
  root0 := Elkies28.K28Q010.datum300.root
  root1 := Elkies28.K28Q010.datum301.root
  root2 := Elkies28.K28Q010.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21717, by decide⟩ ⟨21718, by decide⟩ ⟨21719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137283) = [(21717, 2), (21718, 2), (21719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum300 (mem108 Elkies28.K28Q010.datum300 hm0) ⟨21717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum301 (mem108 Elkies28.K28Q010.datum301 hm1) ⟨21718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum302 (mem108 Elkies28.K28Q010.datum302 hm2) ⟨21719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137283

namespace Row137284
local instance : Fact (Nat.Prime 246011) := ⟨Elkies28.K28Q010.datum304.prime⟩
noncomputable def split : SplitData 246011 where
  t0 := Elkies28.K28Q010.datum304.translatedRoot
  t1 := Elkies28.K28Q010.datum305.translatedRoot
  t2 := Elkies28.K28Q010.datum306.translatedRoot
  exponent := Elkies28.K28Q010.datum304.exponent
  root0 := Elkies28.K28Q010.datum304.root
  root1 := Elkies28.K28Q010.datum305.root
  root2 := Elkies28.K28Q010.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21721, by decide⟩ ⟨21722, by decide⟩ ⟨21723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137284) = [(21721, 2), (21722, 2), (21723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum304 (mem108 Elkies28.K28Q010.datum304 hm0) ⟨21721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum305 (mem108 Elkies28.K28Q010.datum305 hm1) ⟨21722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum306 (mem108 Elkies28.K28Q010.datum306 hm2) ⟨21723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137284

namespace Row137285
local instance : Fact (Nat.Prime 246073) := ⟨Elkies28.K28Q010.datum308.prime⟩
noncomputable def split : SplitData 246073 where
  t0 := Elkies28.K28Q010.datum308.translatedRoot
  t1 := Elkies28.K28Q010.datum309.translatedRoot
  t2 := Elkies28.K28Q010.datum310.translatedRoot
  exponent := Elkies28.K28Q010.datum308.exponent
  root0 := Elkies28.K28Q010.datum308.root
  root1 := Elkies28.K28Q010.datum309.root
  root2 := Elkies28.K28Q010.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21725, by decide⟩ ⟨21726, by decide⟩ ⟨21727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137285) = [(21725, 2), (21726, 2), (21727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum308 (mem108 Elkies28.K28Q010.datum308 hm0) ⟨21725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum309 (mem108 Elkies28.K28Q010.datum309 hm1) ⟨21726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum310 (mem108 Elkies28.K28Q010.datum310 hm2) ⟨21727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137285

namespace Row137286
local instance : Fact (Nat.Prime 246119) := ⟨Elkies28.K28Q010.datum311.prime⟩
noncomputable def split : SplitData 246119 where
  t0 := Elkies28.K28Q010.datum311.translatedRoot
  t1 := Elkies28.K28Q010.datum312.translatedRoot
  t2 := Elkies28.K28Q010.datum313.translatedRoot
  exponent := Elkies28.K28Q010.datum311.exponent
  root0 := Elkies28.K28Q010.datum311.root
  root1 := Elkies28.K28Q010.datum312.root
  root2 := Elkies28.K28Q010.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21728, by decide⟩ ⟨21729, by decide⟩ ⟨21730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137286) = [(21728, 2), (21729, 2), (21730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum311 (mem108 Elkies28.K28Q010.datum311 hm0) ⟨21728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum312 (mem108 Elkies28.K28Q010.datum312 hm1) ⟨21729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum313 (mem108 Elkies28.K28Q010.datum313 hm2) ⟨21730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137286

namespace Row137287
local instance : Fact (Nat.Prime 246277) := ⟨Elkies28.K28Q010.datum326.prime⟩
noncomputable def split : SplitData 246277 where
  t0 := Elkies28.K28Q010.datum326.translatedRoot
  t1 := Elkies28.K28Q010.datum327.translatedRoot
  t2 := Elkies28.K28Q010.datum328.translatedRoot
  exponent := Elkies28.K28Q010.datum326.exponent
  root0 := Elkies28.K28Q010.datum326.root
  root1 := Elkies28.K28Q010.datum327.root
  root2 := Elkies28.K28Q010.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21743, by decide⟩ ⟨21744, by decide⟩ ⟨21745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137287) = [(21743, 2), (21744, 2), (21745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum326 (mem108 Elkies28.K28Q010.datum326 hm0) ⟨21743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum327 (mem108 Elkies28.K28Q010.datum327 hm1) ⟨21744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum328 (mem108 Elkies28.K28Q010.datum328 hm2) ⟨21745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137287

namespace Row137288
local instance : Fact (Nat.Prime 246317) := ⟨Elkies28.K28Q010.datum329.prime⟩
noncomputable def split : SplitData 246317 where
  t0 := Elkies28.K28Q010.datum329.translatedRoot
  t1 := Elkies28.K28Q010.datum330.translatedRoot
  t2 := Elkies28.K28Q010.datum331.translatedRoot
  exponent := Elkies28.K28Q010.datum329.exponent
  root0 := Elkies28.K28Q010.datum329.root
  root1 := Elkies28.K28Q010.datum330.root
  root2 := Elkies28.K28Q010.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21746, by decide⟩ ⟨21747, by decide⟩ ⟨21748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137288) = [(21746, 2), (21747, 2), (21748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum329 (mem108 Elkies28.K28Q010.datum329 hm0) ⟨21746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum330 (mem108 Elkies28.K28Q010.datum330 hm1) ⟨21747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum331 (mem108 Elkies28.K28Q010.datum331 hm2) ⟨21748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137288

namespace Row137289
local instance : Fact (Nat.Prime 246349) := ⟨Elkies28.K28Q010.datum334.prime⟩
noncomputable def split : SplitData 246349 where
  t0 := Elkies28.K28Q010.datum334.translatedRoot
  t1 := Elkies28.K28Q010.datum335.translatedRoot
  t2 := Elkies28.K28Q010.datum336.translatedRoot
  exponent := Elkies28.K28Q010.datum334.exponent
  root0 := Elkies28.K28Q010.datum334.root
  root1 := Elkies28.K28Q010.datum335.root
  root2 := Elkies28.K28Q010.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21751, by decide⟩ ⟨21752, by decide⟩ ⟨21753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137289) = [(21751, 2), (21752, 2), (21753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum334 (mem108 Elkies28.K28Q010.datum334 hm0) ⟨21751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum335 (mem108 Elkies28.K28Q010.datum335 hm1) ⟨21752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum336 (mem108 Elkies28.K28Q010.datum336 hm2) ⟨21753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137289

namespace Row137290
local instance : Fact (Nat.Prime 246497) := ⟨Elkies28.K28Q010.datum340.prime⟩
noncomputable def split : SplitData 246497 where
  t0 := Elkies28.K28Q010.datum340.translatedRoot
  t1 := Elkies28.K28Q010.datum341.translatedRoot
  t2 := Elkies28.K28Q010.datum342.translatedRoot
  exponent := Elkies28.K28Q010.datum340.exponent
  root0 := Elkies28.K28Q010.datum340.root
  root1 := Elkies28.K28Q010.datum341.root
  root2 := Elkies28.K28Q010.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21757, by decide⟩ ⟨21758, by decide⟩ ⟨21759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137290) = [(21757, 2), (21758, 2), (21759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum340 (mem108 Elkies28.K28Q010.datum340 hm0) ⟨21757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum341 (mem108 Elkies28.K28Q010.datum341 hm1) ⟨21758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum342 (mem108 Elkies28.K28Q010.datum342 hm2) ⟨21759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137290

namespace Row137291
local instance : Fact (Nat.Prime 246511) := ⟨Elkies28.K28Q010.datum344.prime⟩
noncomputable def split : SplitData 246511 where
  t0 := Elkies28.K28Q010.datum344.translatedRoot
  t1 := Elkies28.K28Q010.datum345.translatedRoot
  t2 := Elkies28.K28Q010.datum346.translatedRoot
  exponent := Elkies28.K28Q010.datum344.exponent
  root0 := Elkies28.K28Q010.datum344.root
  root1 := Elkies28.K28Q010.datum345.root
  root2 := Elkies28.K28Q010.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21761, by decide⟩ ⟨21762, by decide⟩ ⟨21763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137291) = [(21761, 2), (21762, 2), (21763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum344 (mem108 Elkies28.K28Q010.datum344 hm0) ⟨21761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum345 (mem108 Elkies28.K28Q010.datum345 hm1) ⟨21762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum346 (mem108 Elkies28.K28Q010.datum346 hm2) ⟨21763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137291

namespace Row137292
local instance : Fact (Nat.Prime 246557) := ⟨Elkies28.K28Q010.datum349.prime⟩
noncomputable def split : SplitData 246557 where
  t0 := Elkies28.K28Q010.datum349.translatedRoot
  t1 := Elkies28.K28Q010.datum350.translatedRoot
  t2 := Elkies28.K28Q010.datum351.translatedRoot
  exponent := Elkies28.K28Q010.datum349.exponent
  root0 := Elkies28.K28Q010.datum349.root
  root1 := Elkies28.K28Q010.datum350.root
  root2 := Elkies28.K28Q010.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21766, by decide⟩ ⟨21767, by decide⟩ ⟨21768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137292) = [(21766, 2), (21767, 2), (21768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum349 (mem108 Elkies28.K28Q010.datum349 hm0) ⟨21766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum350 (mem108 Elkies28.K28Q010.datum350 hm1) ⟨21767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum351 (mem108 Elkies28.K28Q010.datum351 hm2) ⟨21768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137292

namespace Row137293
local instance : Fact (Nat.Prime 246577) := ⟨Elkies28.K28Q010.datum353.prime⟩
noncomputable def split : SplitData 246577 where
  t0 := Elkies28.K28Q010.datum353.translatedRoot
  t1 := Elkies28.K28Q010.datum354.translatedRoot
  t2 := Elkies28.K28Q010.datum355.translatedRoot
  exponent := Elkies28.K28Q010.datum353.exponent
  root0 := Elkies28.K28Q010.datum353.root
  root1 := Elkies28.K28Q010.datum354.root
  root2 := Elkies28.K28Q010.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21770, by decide⟩ ⟨21771, by decide⟩ ⟨21772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137293) = [(21770, 2), (21771, 2), (21772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum353 (mem108 Elkies28.K28Q010.datum353 hm0) ⟨21770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum354 (mem108 Elkies28.K28Q010.datum354 hm1) ⟨21771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum355 (mem108 Elkies28.K28Q010.datum355 hm2) ⟨21772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137293

namespace Row137294
local instance : Fact (Nat.Prime 246689) := ⟨Elkies28.K28Q010.datum358.prime⟩
noncomputable def split : SplitData 246689 where
  t0 := Elkies28.K28Q010.datum358.translatedRoot
  t1 := Elkies28.K28Q010.datum359.translatedRoot
  t2 := Elkies28.K28Q010.datum360.translatedRoot
  exponent := Elkies28.K28Q010.datum358.exponent
  root0 := Elkies28.K28Q010.datum358.root
  root1 := Elkies28.K28Q010.datum359.root
  root2 := Elkies28.K28Q010.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21775, by decide⟩ ⟨21776, by decide⟩ ⟨21777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137294) = [(21775, 2), (21776, 2), (21777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum358 (mem108 Elkies28.K28Q010.datum358 hm0) ⟨21775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum359 (mem108 Elkies28.K28Q010.datum359 hm1) ⟨21776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum360 (mem108 Elkies28.K28Q010.datum360 hm2) ⟨21777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137294

namespace Row137295
local instance : Fact (Nat.Prime 246793) := ⟨Elkies28.K28Q010.datum365.prime⟩
noncomputable def split : SplitData 246793 where
  t0 := Elkies28.K28Q010.datum365.translatedRoot
  t1 := Elkies28.K28Q010.datum366.translatedRoot
  t2 := Elkies28.K28Q010.datum367.translatedRoot
  exponent := Elkies28.K28Q010.datum365.exponent
  root0 := Elkies28.K28Q010.datum365.root
  root1 := Elkies28.K28Q010.datum366.root
  root2 := Elkies28.K28Q010.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21782, by decide⟩ ⟨21783, by decide⟩ ⟨21784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137295) = [(21782, 2), (21783, 2), (21784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum365 (mem108 Elkies28.K28Q010.datum365 hm0) ⟨21782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum366 (mem108 Elkies28.K28Q010.datum366 hm1) ⟨21783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum367 (mem108 Elkies28.K28Q010.datum367 hm2) ⟨21784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137295

namespace Row137296
local instance : Fact (Nat.Prime 246809) := ⟨Elkies28.K28Q010.datum369.prime⟩
noncomputable def split : SplitData 246809 where
  t0 := Elkies28.K28Q010.datum369.translatedRoot
  t1 := Elkies28.K28Q010.datum370.translatedRoot
  t2 := Elkies28.K28Q010.datum371.translatedRoot
  exponent := Elkies28.K28Q010.datum369.exponent
  root0 := Elkies28.K28Q010.datum369.root
  root1 := Elkies28.K28Q010.datum370.root
  root2 := Elkies28.K28Q010.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21786, by decide⟩ ⟨21787, by decide⟩ ⟨21788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137296) = [(21786, 2), (21787, 2), (21788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum369 (mem108 Elkies28.K28Q010.datum369 hm0) ⟨21786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum370 (mem108 Elkies28.K28Q010.datum370 hm1) ⟨21787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum371 (mem108 Elkies28.K28Q010.datum371 hm2) ⟨21788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137296

namespace Row137297
local instance : Fact (Nat.Prime 246923) := ⟨Elkies28.K28Q010.datum378.prime⟩
noncomputable def split : SplitData 246923 where
  t0 := Elkies28.K28Q010.datum378.translatedRoot
  t1 := Elkies28.K28Q010.datum379.translatedRoot
  t2 := Elkies28.K28Q010.datum380.translatedRoot
  exponent := Elkies28.K28Q010.datum378.exponent
  root0 := Elkies28.K28Q010.datum378.root
  root1 := Elkies28.K28Q010.datum379.root
  root2 := Elkies28.K28Q010.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21795, by decide⟩ ⟨21796, by decide⟩ ⟨21797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137297) = [(21795, 2), (21796, 2), (21797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ Elkies28.K28C108.rawData := by simp [Elkies28.K28C108.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum378 (mem108 Elkies28.K28Q010.datum378 hm0) ⟨21795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum379 (mem108 Elkies28.K28Q010.datum379 hm1) ⟨21796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum380 (mem108 Elkies28.K28Q010.datum380 hm2) ⟨21797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137297

namespace Row137298
local instance : Fact (Nat.Prime 246947) := ⟨Elkies28.K28Q010.datum384.prime⟩
noncomputable def split : SplitData 246947 where
  t0 := Elkies28.K28Q010.datum384.translatedRoot
  t1 := Elkies28.K28Q010.datum385.translatedRoot
  t2 := Elkies28.K28Q010.datum386.translatedRoot
  exponent := Elkies28.K28Q010.datum384.exponent
  root0 := Elkies28.K28Q010.datum384.root
  root1 := Elkies28.K28Q010.datum385.root
  root2 := Elkies28.K28Q010.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21801, by decide⟩ ⟨21802, by decide⟩ ⟨21803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137298) = [(21801, 2), (21802, 2), (21803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum384 (mem109 Elkies28.K28Q010.datum384 hm0) ⟨21801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum385 (mem109 Elkies28.K28Q010.datum385 hm1) ⟨21802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum386 (mem109 Elkies28.K28Q010.datum386 hm2) ⟨21803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137298

namespace Row137299
local instance : Fact (Nat.Prime 246979) := ⟨Elkies28.K28Q010.datum388.prime⟩
noncomputable def split : SplitData 246979 where
  t0 := Elkies28.K28Q010.datum388.translatedRoot
  t1 := Elkies28.K28Q010.datum389.translatedRoot
  t2 := Elkies28.K28Q010.datum390.translatedRoot
  exponent := Elkies28.K28Q010.datum388.exponent
  root0 := Elkies28.K28Q010.datum388.root
  root1 := Elkies28.K28Q010.datum389.root
  root2 := Elkies28.K28Q010.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21805, by decide⟩ ⟨21806, by decide⟩ ⟨21807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137299) = [(21805, 2), (21806, 2), (21807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum388 (mem109 Elkies28.K28Q010.datum388 hm0) ⟨21805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum389 (mem109 Elkies28.K28Q010.datum389 hm1) ⟨21806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum390 (mem109 Elkies28.K28Q010.datum390 hm2) ⟨21807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137299

namespace Row137300
local instance : Fact (Nat.Prime 247007) := ⟨Elkies28.K28Q010.datum392.prime⟩
noncomputable def split : SplitData 247007 where
  t0 := Elkies28.K28Q010.datum392.translatedRoot
  t1 := Elkies28.K28Q010.datum393.translatedRoot
  t2 := Elkies28.K28Q010.datum394.translatedRoot
  exponent := Elkies28.K28Q010.datum392.exponent
  root0 := Elkies28.K28Q010.datum392.root
  root1 := Elkies28.K28Q010.datum393.root
  root2 := Elkies28.K28Q010.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21809, by decide⟩ ⟨21810, by decide⟩ ⟨21811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137300) = [(21809, 2), (21810, 2), (21811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum392 (mem109 Elkies28.K28Q010.datum392 hm0) ⟨21809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum393 (mem109 Elkies28.K28Q010.datum393 hm1) ⟨21810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum394 (mem109 Elkies28.K28Q010.datum394 hm2) ⟨21811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137300

namespace Row137301
local instance : Fact (Nat.Prime 247067) := ⟨Elkies28.K28Q010.datum396.prime⟩
noncomputable def split : SplitData 247067 where
  t0 := Elkies28.K28Q010.datum396.translatedRoot
  t1 := Elkies28.K28Q010.datum397.translatedRoot
  t2 := Elkies28.K28Q010.datum398.translatedRoot
  exponent := Elkies28.K28Q010.datum396.exponent
  root0 := Elkies28.K28Q010.datum396.root
  root1 := Elkies28.K28Q010.datum397.root
  root2 := Elkies28.K28Q010.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21813, by decide⟩ ⟨21814, by decide⟩ ⟨21815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137301) = [(21813, 2), (21814, 2), (21815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum396 (mem109 Elkies28.K28Q010.datum396 hm0) ⟨21813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum397 (mem109 Elkies28.K28Q010.datum397 hm1) ⟨21814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum398 (mem109 Elkies28.K28Q010.datum398 hm2) ⟨21815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137301

namespace Row137302
local instance : Fact (Nat.Prime 247069) := ⟨Elkies28.K28Q010.datum399.prime⟩
noncomputable def split : SplitData 247069 where
  t0 := Elkies28.K28Q010.datum399.translatedRoot
  t1 := Elkies28.K28Q011.datum000.translatedRoot
  t2 := Elkies28.K28Q011.datum001.translatedRoot
  exponent := Elkies28.K28Q010.datum399.exponent
  root0 := Elkies28.K28Q010.datum399.root
  root1 := Elkies28.K28Q011.datum000.root
  root2 := Elkies28.K28Q011.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21816, by decide⟩ ⟨21817, by decide⟩ ⟨21818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137302) = [(21816, 2), (21817, 2), (21818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum399 (mem109 Elkies28.K28Q010.datum399 hm0) ⟨21816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum000 (mem109 Elkies28.K28Q011.datum000 hm1) ⟨21817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum001 (mem109 Elkies28.K28Q011.datum001 hm2) ⟨21818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137302

namespace Row137303
local instance : Fact (Nat.Prime 247099) := ⟨Elkies28.K28Q011.datum003.prime⟩
noncomputable def split : SplitData 247099 where
  t0 := Elkies28.K28Q011.datum003.translatedRoot
  t1 := Elkies28.K28Q011.datum004.translatedRoot
  t2 := Elkies28.K28Q011.datum005.translatedRoot
  exponent := Elkies28.K28Q011.datum003.exponent
  root0 := Elkies28.K28Q011.datum003.root
  root1 := Elkies28.K28Q011.datum004.root
  root2 := Elkies28.K28Q011.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21820, by decide⟩ ⟨21821, by decide⟩ ⟨21822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137303) = [(21820, 2), (21821, 2), (21822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum003 (mem109 Elkies28.K28Q011.datum003 hm0) ⟨21820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum004 (mem109 Elkies28.K28Q011.datum004 hm1) ⟨21821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum005 (mem109 Elkies28.K28Q011.datum005 hm2) ⟨21822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137303

namespace Row137304
local instance : Fact (Nat.Prime 247141) := ⟨Elkies28.K28Q011.datum006.prime⟩
noncomputable def split : SplitData 247141 where
  t0 := Elkies28.K28Q011.datum006.translatedRoot
  t1 := Elkies28.K28Q011.datum007.translatedRoot
  t2 := Elkies28.K28Q011.datum008.translatedRoot
  exponent := Elkies28.K28Q011.datum006.exponent
  root0 := Elkies28.K28Q011.datum006.root
  root1 := Elkies28.K28Q011.datum007.root
  root2 := Elkies28.K28Q011.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21823, by decide⟩ ⟨21824, by decide⟩ ⟨21825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137304) = [(21823, 2), (21824, 2), (21825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum006 (mem109 Elkies28.K28Q011.datum006 hm0) ⟨21823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum007 (mem109 Elkies28.K28Q011.datum007 hm1) ⟨21824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum008 (mem109 Elkies28.K28Q011.datum008 hm2) ⟨21825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137304

namespace Row137305
local instance : Fact (Nat.Prime 247183) := ⟨Elkies28.K28Q011.datum009.prime⟩
noncomputable def split : SplitData 247183 where
  t0 := Elkies28.K28Q011.datum009.translatedRoot
  t1 := Elkies28.K28Q011.datum010.translatedRoot
  t2 := Elkies28.K28Q011.datum011.translatedRoot
  exponent := Elkies28.K28Q011.datum009.exponent
  root0 := Elkies28.K28Q011.datum009.root
  root1 := Elkies28.K28Q011.datum010.root
  root2 := Elkies28.K28Q011.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21826, by decide⟩ ⟨21827, by decide⟩ ⟨21828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137305) = [(21826, 2), (21827, 2), (21828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum009 (mem109 Elkies28.K28Q011.datum009 hm0) ⟨21826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum010 (mem109 Elkies28.K28Q011.datum010 hm1) ⟨21827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum011 (mem109 Elkies28.K28Q011.datum011 hm2) ⟨21828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137305

namespace Row137306
local instance : Fact (Nat.Prime 247193) := ⟨Elkies28.K28Q011.datum012.prime⟩
noncomputable def split : SplitData 247193 where
  t0 := Elkies28.K28Q011.datum012.translatedRoot
  t1 := Elkies28.K28Q011.datum013.translatedRoot
  t2 := Elkies28.K28Q011.datum014.translatedRoot
  exponent := Elkies28.K28Q011.datum012.exponent
  root0 := Elkies28.K28Q011.datum012.root
  root1 := Elkies28.K28Q011.datum013.root
  root2 := Elkies28.K28Q011.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21829, by decide⟩ ⟨21830, by decide⟩ ⟨21831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137306) = [(21829, 2), (21830, 2), (21831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum012 (mem109 Elkies28.K28Q011.datum012 hm0) ⟨21829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum013 (mem109 Elkies28.K28Q011.datum013 hm1) ⟨21830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum014 (mem109 Elkies28.K28Q011.datum014 hm2) ⟨21831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137306

namespace Row137307
local instance : Fact (Nat.Prime 247439) := ⟨Elkies28.K28Q011.datum023.prime⟩
noncomputable def split : SplitData 247439 where
  t0 := Elkies28.K28Q011.datum023.translatedRoot
  t1 := Elkies28.K28Q011.datum024.translatedRoot
  t2 := Elkies28.K28Q011.datum025.translatedRoot
  exponent := Elkies28.K28Q011.datum023.exponent
  root0 := Elkies28.K28Q011.datum023.root
  root1 := Elkies28.K28Q011.datum024.root
  root2 := Elkies28.K28Q011.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21840, by decide⟩ ⟨21841, by decide⟩ ⟨21842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137307) = [(21840, 2), (21841, 2), (21842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum023 (mem109 Elkies28.K28Q011.datum023 hm0) ⟨21840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum024 (mem109 Elkies28.K28Q011.datum024 hm1) ⟨21841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum025 (mem109 Elkies28.K28Q011.datum025 hm2) ⟨21842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137307

namespace Row137308
local instance : Fact (Nat.Prime 247463) := ⟨Elkies28.K28Q011.datum026.prime⟩
noncomputable def split : SplitData 247463 where
  t0 := Elkies28.K28Q011.datum026.translatedRoot
  t1 := Elkies28.K28Q011.datum027.translatedRoot
  t2 := Elkies28.K28Q011.datum028.translatedRoot
  exponent := Elkies28.K28Q011.datum026.exponent
  root0 := Elkies28.K28Q011.datum026.root
  root1 := Elkies28.K28Q011.datum027.root
  root2 := Elkies28.K28Q011.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21843, by decide⟩ ⟨21844, by decide⟩ ⟨21845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137308) = [(21843, 2), (21844, 2), (21845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum026 (mem109 Elkies28.K28Q011.datum026 hm0) ⟨21843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum027 (mem109 Elkies28.K28Q011.datum027 hm1) ⟨21844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum028 (mem109 Elkies28.K28Q011.datum028 hm2) ⟨21845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137308

namespace Row137309
local instance : Fact (Nat.Prime 247613) := ⟨Elkies28.K28Q011.datum041.prime⟩
noncomputable def split : SplitData 247613 where
  t0 := Elkies28.K28Q011.datum041.translatedRoot
  t1 := Elkies28.K28Q011.datum042.translatedRoot
  t2 := Elkies28.K28Q011.datum043.translatedRoot
  exponent := Elkies28.K28Q011.datum041.exponent
  root0 := Elkies28.K28Q011.datum041.root
  root1 := Elkies28.K28Q011.datum042.root
  root2 := Elkies28.K28Q011.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21858, by decide⟩ ⟨21859, by decide⟩ ⟨21860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137309) = [(21858, 2), (21859, 2), (21860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum041 (mem109 Elkies28.K28Q011.datum041 hm0) ⟨21858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum042 (mem109 Elkies28.K28Q011.datum042 hm1) ⟨21859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum043 (mem109 Elkies28.K28Q011.datum043 hm2) ⟨21860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137309

namespace Row137310
local instance : Fact (Nat.Prime 247633) := ⟨Elkies28.K28Q011.datum044.prime⟩
noncomputable def split : SplitData 247633 where
  t0 := Elkies28.K28Q011.datum044.translatedRoot
  t1 := Elkies28.K28Q011.datum045.translatedRoot
  t2 := Elkies28.K28Q011.datum046.translatedRoot
  exponent := Elkies28.K28Q011.datum044.exponent
  root0 := Elkies28.K28Q011.datum044.root
  root1 := Elkies28.K28Q011.datum045.root
  root2 := Elkies28.K28Q011.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21861, by decide⟩ ⟨21862, by decide⟩ ⟨21863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137310) = [(21861, 2), (21862, 2), (21863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum044 (mem109 Elkies28.K28Q011.datum044 hm0) ⟨21861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum045 (mem109 Elkies28.K28Q011.datum045 hm1) ⟨21862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum046 (mem109 Elkies28.K28Q011.datum046 hm2) ⟨21863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137310

namespace Row137311
local instance : Fact (Nat.Prime 247717) := ⟨Elkies28.K28Q011.datum052.prime⟩
noncomputable def split : SplitData 247717 where
  t0 := Elkies28.K28Q011.datum052.translatedRoot
  t1 := Elkies28.K28Q011.datum053.translatedRoot
  t2 := Elkies28.K28Q011.datum054.translatedRoot
  exponent := Elkies28.K28Q011.datum052.exponent
  root0 := Elkies28.K28Q011.datum052.root
  root1 := Elkies28.K28Q011.datum053.root
  root2 := Elkies28.K28Q011.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21869, by decide⟩ ⟨21870, by decide⟩ ⟨21871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137311) = [(21869, 2), (21870, 2), (21871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum052 (mem109 Elkies28.K28Q011.datum052 hm0) ⟨21869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum053 (mem109 Elkies28.K28Q011.datum053 hm1) ⟨21870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum054 (mem109 Elkies28.K28Q011.datum054 hm2) ⟨21871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137311

namespace Row137312
local instance : Fact (Nat.Prime 247771) := ⟨Elkies28.K28Q011.datum058.prime⟩
noncomputable def split : SplitData 247771 where
  t0 := Elkies28.K28Q011.datum058.translatedRoot
  t1 := Elkies28.K28Q011.datum059.translatedRoot
  t2 := Elkies28.K28Q011.datum060.translatedRoot
  exponent := Elkies28.K28Q011.datum058.exponent
  root0 := Elkies28.K28Q011.datum058.root
  root1 := Elkies28.K28Q011.datum059.root
  root2 := Elkies28.K28Q011.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21875, by decide⟩ ⟨21876, by decide⟩ ⟨21877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137312) = [(21875, 2), (21876, 2), (21877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum058 (mem109 Elkies28.K28Q011.datum058 hm0) ⟨21875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum059 (mem109 Elkies28.K28Q011.datum059 hm1) ⟨21876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum060 (mem109 Elkies28.K28Q011.datum060 hm2) ⟨21877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137312

namespace Row137313
local instance : Fact (Nat.Prime 247879) := ⟨Elkies28.K28Q011.datum067.prime⟩
noncomputable def split : SplitData 247879 where
  t0 := Elkies28.K28Q011.datum067.translatedRoot
  t1 := Elkies28.K28Q011.datum068.translatedRoot
  t2 := Elkies28.K28Q011.datum069.translatedRoot
  exponent := Elkies28.K28Q011.datum067.exponent
  root0 := Elkies28.K28Q011.datum067.root
  root1 := Elkies28.K28Q011.datum068.root
  root2 := Elkies28.K28Q011.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21884, by decide⟩ ⟨21885, by decide⟩ ⟨21886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137313) = [(21884, 2), (21885, 2), (21886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum067 (mem109 Elkies28.K28Q011.datum067 hm0) ⟨21884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum068 (mem109 Elkies28.K28Q011.datum068 hm1) ⟨21885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum069 (mem109 Elkies28.K28Q011.datum069 hm2) ⟨21886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137313

namespace Row137314
local instance : Fact (Nat.Prime 247889) := ⟨Elkies28.K28Q011.datum070.prime⟩
noncomputable def split : SplitData 247889 where
  t0 := Elkies28.K28Q011.datum070.translatedRoot
  t1 := Elkies28.K28Q011.datum071.translatedRoot
  t2 := Elkies28.K28Q011.datum072.translatedRoot
  exponent := Elkies28.K28Q011.datum070.exponent
  root0 := Elkies28.K28Q011.datum070.root
  root1 := Elkies28.K28Q011.datum071.root
  root2 := Elkies28.K28Q011.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21887, by decide⟩ ⟨21888, by decide⟩ ⟨21889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137314) = [(21887, 2), (21888, 2), (21889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum070 (mem109 Elkies28.K28Q011.datum070 hm0) ⟨21887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum071 (mem109 Elkies28.K28Q011.datum071 hm1) ⟨21888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum072 (mem109 Elkies28.K28Q011.datum072 hm2) ⟨21889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137314

namespace Row137315
local instance : Fact (Nat.Prime 247901) := ⟨Elkies28.K28Q011.datum073.prime⟩
noncomputable def split : SplitData 247901 where
  t0 := Elkies28.K28Q011.datum073.translatedRoot
  t1 := Elkies28.K28Q011.datum074.translatedRoot
  t2 := Elkies28.K28Q011.datum075.translatedRoot
  exponent := Elkies28.K28Q011.datum073.exponent
  root0 := Elkies28.K28Q011.datum073.root
  root1 := Elkies28.K28Q011.datum074.root
  root2 := Elkies28.K28Q011.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21890, by decide⟩ ⟨21891, by decide⟩ ⟨21892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137315) = [(21890, 2), (21891, 2), (21892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum073 (mem109 Elkies28.K28Q011.datum073 hm0) ⟨21890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum074 (mem109 Elkies28.K28Q011.datum074 hm1) ⟨21891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum075 (mem109 Elkies28.K28Q011.datum075 hm2) ⟨21892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137315

namespace Row137316
local instance : Fact (Nat.Prime 247939) := ⟨Elkies28.K28Q011.datum077.prime⟩
noncomputable def split : SplitData 247939 where
  t0 := Elkies28.K28Q011.datum077.translatedRoot
  t1 := Elkies28.K28Q011.datum078.translatedRoot
  t2 := Elkies28.K28Q011.datum079.translatedRoot
  exponent := Elkies28.K28Q011.datum077.exponent
  root0 := Elkies28.K28Q011.datum077.root
  root1 := Elkies28.K28Q011.datum078.root
  root2 := Elkies28.K28Q011.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21894, by decide⟩ ⟨21895, by decide⟩ ⟨21896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137316) = [(21894, 2), (21895, 2), (21896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum077 (mem109 Elkies28.K28Q011.datum077 hm0) ⟨21894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum078 (mem109 Elkies28.K28Q011.datum078 hm1) ⟨21895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum079 (mem109 Elkies28.K28Q011.datum079 hm2) ⟨21896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137316

namespace Row137317
local instance : Fact (Nat.Prime 247991) := ⟨Elkies28.K28Q011.datum082.prime⟩
noncomputable def split : SplitData 247991 where
  t0 := Elkies28.K28Q011.datum082.translatedRoot
  t1 := Elkies28.K28Q011.datum083.translatedRoot
  t2 := Elkies28.K28Q011.datum084.translatedRoot
  exponent := Elkies28.K28Q011.datum082.exponent
  root0 := Elkies28.K28Q011.datum082.root
  root1 := Elkies28.K28Q011.datum083.root
  root2 := Elkies28.K28Q011.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21899, by decide⟩ ⟨21900, by decide⟩ ⟨21901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137317) = [(21899, 2), (21900, 2), (21901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum082 (mem109 Elkies28.K28Q011.datum082 hm0) ⟨21899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum083 (mem109 Elkies28.K28Q011.datum083 hm1) ⟨21900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum084 (mem109 Elkies28.K28Q011.datum084 hm2) ⟨21901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137317

namespace Row137318
local instance : Fact (Nat.Prime 248099) := ⟨Elkies28.K28Q011.datum091.prime⟩
noncomputable def split : SplitData 248099 where
  t0 := Elkies28.K28Q011.datum091.translatedRoot
  t1 := Elkies28.K28Q011.datum092.translatedRoot
  t2 := Elkies28.K28Q011.datum093.translatedRoot
  exponent := Elkies28.K28Q011.datum091.exponent
  root0 := Elkies28.K28Q011.datum091.root
  root1 := Elkies28.K28Q011.datum092.root
  root2 := Elkies28.K28Q011.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21908, by decide⟩ ⟨21909, by decide⟩ ⟨21910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137318) = [(21908, 2), (21909, 2), (21910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum091 (mem109 Elkies28.K28Q011.datum091 hm0) ⟨21908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum092 (mem109 Elkies28.K28Q011.datum092 hm1) ⟨21909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum093 (mem109 Elkies28.K28Q011.datum093 hm2) ⟨21910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137318

namespace Row137319
local instance : Fact (Nat.Prime 248141) := ⟨Elkies28.K28Q011.datum096.prime⟩
noncomputable def split : SplitData 248141 where
  t0 := Elkies28.K28Q011.datum096.translatedRoot
  t1 := Elkies28.K28Q011.datum097.translatedRoot
  t2 := Elkies28.K28Q011.datum098.translatedRoot
  exponent := Elkies28.K28Q011.datum096.exponent
  root0 := Elkies28.K28Q011.datum096.root
  root1 := Elkies28.K28Q011.datum097.root
  root2 := Elkies28.K28Q011.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21913, by decide⟩ ⟨21914, by decide⟩ ⟨21915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137319) = [(21913, 2), (21914, 2), (21915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum096 (mem109 Elkies28.K28Q011.datum096 hm0) ⟨21913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum097 (mem109 Elkies28.K28Q011.datum097 hm1) ⟨21914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum098 (mem109 Elkies28.K28Q011.datum098 hm2) ⟨21915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137319

namespace Row137320
local instance : Fact (Nat.Prime 248177) := ⟨Elkies28.K28Q011.datum101.prime⟩
noncomputable def split : SplitData 248177 where
  t0 := Elkies28.K28Q011.datum101.translatedRoot
  t1 := Elkies28.K28Q011.datum102.translatedRoot
  t2 := Elkies28.K28Q011.datum103.translatedRoot
  exponent := Elkies28.K28Q011.datum101.exponent
  root0 := Elkies28.K28Q011.datum101.root
  root1 := Elkies28.K28Q011.datum102.root
  root2 := Elkies28.K28Q011.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21918, by decide⟩ ⟨21919, by decide⟩ ⟨21920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137320) = [(21918, 2), (21919, 2), (21920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum101 (mem109 Elkies28.K28Q011.datum101 hm0) ⟨21918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum102 (mem109 Elkies28.K28Q011.datum102 hm1) ⟨21919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum103 (mem109 Elkies28.K28Q011.datum103 hm2) ⟨21920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137320

namespace Row137321
local instance : Fact (Nat.Prime 248179) := ⟨Elkies28.K28Q011.datum104.prime⟩
noncomputable def split : SplitData 248179 where
  t0 := Elkies28.K28Q011.datum104.translatedRoot
  t1 := Elkies28.K28Q011.datum105.translatedRoot
  t2 := Elkies28.K28Q011.datum106.translatedRoot
  exponent := Elkies28.K28Q011.datum104.exponent
  root0 := Elkies28.K28Q011.datum104.root
  root1 := Elkies28.K28Q011.datum105.root
  root2 := Elkies28.K28Q011.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21921, by decide⟩ ⟨21922, by decide⟩ ⟨21923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137321) = [(21921, 2), (21922, 2), (21923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum104 (mem109 Elkies28.K28Q011.datum104 hm0) ⟨21921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum105 (mem109 Elkies28.K28Q011.datum105 hm1) ⟨21922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum106 (mem109 Elkies28.K28Q011.datum106 hm2) ⟨21923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137321

namespace Row137322
local instance : Fact (Nat.Prime 248189) := ⟨Elkies28.K28Q011.datum107.prime⟩
noncomputable def split : SplitData 248189 where
  t0 := Elkies28.K28Q011.datum107.translatedRoot
  t1 := Elkies28.K28Q011.datum108.translatedRoot
  t2 := Elkies28.K28Q011.datum109.translatedRoot
  exponent := Elkies28.K28Q011.datum107.exponent
  root0 := Elkies28.K28Q011.datum107.root
  root1 := Elkies28.K28Q011.datum108.root
  root2 := Elkies28.K28Q011.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21924, by decide⟩ ⟨21925, by decide⟩ ⟨21926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137322) = [(21924, 2), (21925, 2), (21926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum107 (mem109 Elkies28.K28Q011.datum107 hm0) ⟨21924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum108 (mem109 Elkies28.K28Q011.datum108 hm1) ⟨21925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum109 (mem109 Elkies28.K28Q011.datum109 hm2) ⟨21926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137322

namespace Row137323
local instance : Fact (Nat.Prime 248447) := ⟨Elkies28.K28Q011.datum122.prime⟩
noncomputable def split : SplitData 248447 where
  t0 := Elkies28.K28Q011.datum122.translatedRoot
  t1 := Elkies28.K28Q011.datum123.translatedRoot
  t2 := Elkies28.K28Q011.datum124.translatedRoot
  exponent := Elkies28.K28Q011.datum122.exponent
  root0 := Elkies28.K28Q011.datum122.root
  root1 := Elkies28.K28Q011.datum123.root
  root2 := Elkies28.K28Q011.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21939, by decide⟩ ⟨21940, by decide⟩ ⟨21941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137323) = [(21939, 2), (21940, 2), (21941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum122 (mem109 Elkies28.K28Q011.datum122 hm0) ⟨21939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum123 (mem109 Elkies28.K28Q011.datum123 hm1) ⟨21940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum124 (mem109 Elkies28.K28Q011.datum124 hm2) ⟨21941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137323

namespace Row137324
local instance : Fact (Nat.Prime 248543) := ⟨Elkies28.K28Q011.datum129.prime⟩
noncomputable def split : SplitData 248543 where
  t0 := Elkies28.K28Q011.datum129.translatedRoot
  t1 := Elkies28.K28Q011.datum130.translatedRoot
  t2 := Elkies28.K28Q011.datum131.translatedRoot
  exponent := Elkies28.K28Q011.datum129.exponent
  root0 := Elkies28.K28Q011.datum129.root
  root1 := Elkies28.K28Q011.datum130.root
  root2 := Elkies28.K28Q011.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21946, by decide⟩ ⟨21947, by decide⟩ ⟨21948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137324) = [(21946, 2), (21947, 2), (21948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum129 (mem109 Elkies28.K28Q011.datum129 hm0) ⟨21946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum130 (mem109 Elkies28.K28Q011.datum130 hm1) ⟨21947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum131 (mem109 Elkies28.K28Q011.datum131 hm2) ⟨21948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137324

namespace Row137325
local instance : Fact (Nat.Prime 248593) := ⟨Elkies28.K28Q011.datum135.prime⟩
noncomputable def split : SplitData 248593 where
  t0 := Elkies28.K28Q011.datum135.translatedRoot
  t1 := Elkies28.K28Q011.datum136.translatedRoot
  t2 := Elkies28.K28Q011.datum137.translatedRoot
  exponent := Elkies28.K28Q011.datum135.exponent
  root0 := Elkies28.K28Q011.datum135.root
  root1 := Elkies28.K28Q011.datum136.root
  root2 := Elkies28.K28Q011.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21952, by decide⟩ ⟨21953, by decide⟩ ⟨21954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137325) = [(21952, 2), (21953, 2), (21954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum135 (mem109 Elkies28.K28Q011.datum135 hm0) ⟨21952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum136 (mem109 Elkies28.K28Q011.datum136 hm1) ⟨21953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum137 (mem109 Elkies28.K28Q011.datum137 hm2) ⟨21954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137325

namespace Row137326
local instance : Fact (Nat.Prime 248597) := ⟨Elkies28.K28Q011.datum138.prime⟩
noncomputable def split : SplitData 248597 where
  t0 := Elkies28.K28Q011.datum138.translatedRoot
  t1 := Elkies28.K28Q011.datum139.translatedRoot
  t2 := Elkies28.K28Q011.datum140.translatedRoot
  exponent := Elkies28.K28Q011.datum138.exponent
  root0 := Elkies28.K28Q011.datum138.root
  root1 := Elkies28.K28Q011.datum139.root
  root2 := Elkies28.K28Q011.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21955, by decide⟩ ⟨21956, by decide⟩ ⟨21957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137326) = [(21955, 2), (21956, 2), (21957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum138 (mem109 Elkies28.K28Q011.datum138 hm0) ⟨21955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum139 (mem109 Elkies28.K28Q011.datum139 hm1) ⟨21956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum140 (mem109 Elkies28.K28Q011.datum140 hm2) ⟨21957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137326

namespace Row137327
local instance : Fact (Nat.Prime 248719) := ⟨Elkies28.K28Q011.datum147.prime⟩
noncomputable def split : SplitData 248719 where
  t0 := Elkies28.K28Q011.datum147.translatedRoot
  t1 := Elkies28.K28Q011.datum148.translatedRoot
  t2 := Elkies28.K28Q011.datum149.translatedRoot
  exponent := Elkies28.K28Q011.datum147.exponent
  root0 := Elkies28.K28Q011.datum147.root
  root1 := Elkies28.K28Q011.datum148.root
  root2 := Elkies28.K28Q011.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21964, by decide⟩ ⟨21965, by decide⟩ ⟨21966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137327) = [(21964, 2), (21965, 2), (21966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum147 (mem109 Elkies28.K28Q011.datum147 hm0) ⟨21964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum148 (mem109 Elkies28.K28Q011.datum148 hm1) ⟨21965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum149 (mem109 Elkies28.K28Q011.datum149 hm2) ⟨21966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137327

namespace Row137328
local instance : Fact (Nat.Prime 248789) := ⟨Elkies28.K28Q011.datum154.prime⟩
noncomputable def split : SplitData 248789 where
  t0 := Elkies28.K28Q011.datum154.translatedRoot
  t1 := Elkies28.K28Q011.datum155.translatedRoot
  t2 := Elkies28.K28Q011.datum156.translatedRoot
  exponent := Elkies28.K28Q011.datum154.exponent
  root0 := Elkies28.K28Q011.datum154.root
  root1 := Elkies28.K28Q011.datum155.root
  root2 := Elkies28.K28Q011.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21971, by decide⟩ ⟨21972, by decide⟩ ⟨21973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137328) = [(21971, 2), (21972, 2), (21973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum154 (mem109 Elkies28.K28Q011.datum154 hm0) ⟨21971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum155 (mem109 Elkies28.K28Q011.datum155 hm1) ⟨21972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum156 (mem109 Elkies28.K28Q011.datum156 hm2) ⟨21973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137328

namespace Row137329
local instance : Fact (Nat.Prime 248797) := ⟨Elkies28.K28Q011.datum157.prime⟩
noncomputable def split : SplitData 248797 where
  t0 := Elkies28.K28Q011.datum157.translatedRoot
  t1 := Elkies28.K28Q011.datum158.translatedRoot
  t2 := Elkies28.K28Q011.datum159.translatedRoot
  exponent := Elkies28.K28Q011.datum157.exponent
  root0 := Elkies28.K28Q011.datum157.root
  root1 := Elkies28.K28Q011.datum158.root
  root2 := Elkies28.K28Q011.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21974, by decide⟩ ⟨21975, by decide⟩ ⟨21976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137329) = [(21974, 2), (21975, 2), (21976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum157 (mem109 Elkies28.K28Q011.datum157 hm0) ⟨21974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum158 (mem109 Elkies28.K28Q011.datum158 hm1) ⟨21975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum159 (mem109 Elkies28.K28Q011.datum159 hm2) ⟨21976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137329

namespace Row137330
local instance : Fact (Nat.Prime 248903) := ⟨Elkies28.K28Q011.datum167.prime⟩
noncomputable def split : SplitData 248903 where
  t0 := Elkies28.K28Q011.datum167.translatedRoot
  t1 := Elkies28.K28Q011.datum168.translatedRoot
  t2 := Elkies28.K28Q011.datum169.translatedRoot
  exponent := Elkies28.K28Q011.datum167.exponent
  root0 := Elkies28.K28Q011.datum167.root
  root1 := Elkies28.K28Q011.datum168.root
  root2 := Elkies28.K28Q011.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21984, by decide⟩ ⟨21985, by decide⟩ ⟨21986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137330) = [(21984, 2), (21985, 2), (21986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum167 (mem109 Elkies28.K28Q011.datum167 hm0) ⟨21984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum168 (mem109 Elkies28.K28Q011.datum168 hm1) ⟨21985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum169 (mem109 Elkies28.K28Q011.datum169 hm2) ⟨21986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137330

namespace Row137331
local instance : Fact (Nat.Prime 248987) := ⟨Elkies28.K28Q011.datum171.prime⟩
noncomputable def split : SplitData 248987 where
  t0 := Elkies28.K28Q011.datum171.translatedRoot
  t1 := Elkies28.K28Q011.datum172.translatedRoot
  t2 := Elkies28.K28Q011.datum173.translatedRoot
  exponent := Elkies28.K28Q011.datum171.exponent
  root0 := Elkies28.K28Q011.datum171.root
  root1 := Elkies28.K28Q011.datum172.root
  root2 := Elkies28.K28Q011.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21988, by decide⟩ ⟨21989, by decide⟩ ⟨21990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137331) = [(21988, 2), (21989, 2), (21990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum171 (mem109 Elkies28.K28Q011.datum171 hm0) ⟨21988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum172 (mem109 Elkies28.K28Q011.datum172 hm1) ⟨21989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum173 (mem109 Elkies28.K28Q011.datum173 hm2) ⟨21990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137331

namespace Row137332
local instance : Fact (Nat.Prime 249089) := ⟨Elkies28.K28Q011.datum176.prime⟩
noncomputable def split : SplitData 249089 where
  t0 := Elkies28.K28Q011.datum176.translatedRoot
  t1 := Elkies28.K28Q011.datum177.translatedRoot
  t2 := Elkies28.K28Q011.datum178.translatedRoot
  exponent := Elkies28.K28Q011.datum176.exponent
  root0 := Elkies28.K28Q011.datum176.root
  root1 := Elkies28.K28Q011.datum177.root
  root2 := Elkies28.K28Q011.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21993, by decide⟩ ⟨21994, by decide⟩ ⟨21995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137332) = [(21993, 2), (21994, 2), (21995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum176 (mem109 Elkies28.K28Q011.datum176 hm0) ⟨21993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum177 (mem109 Elkies28.K28Q011.datum177 hm1) ⟨21994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum178 (mem109 Elkies28.K28Q011.datum178 hm2) ⟨21995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137332

namespace Row137333
local instance : Fact (Nat.Prime 249181) := ⟨Elkies28.K28Q011.datum181.prime⟩
noncomputable def split : SplitData 249181 where
  t0 := Elkies28.K28Q011.datum181.translatedRoot
  t1 := Elkies28.K28Q011.datum182.translatedRoot
  t2 := Elkies28.K28Q011.datum183.translatedRoot
  exponent := Elkies28.K28Q011.datum181.exponent
  root0 := Elkies28.K28Q011.datum181.root
  root1 := Elkies28.K28Q011.datum182.root
  root2 := Elkies28.K28Q011.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21998, by decide⟩ ⟨21999, by decide⟩ ⟨22000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137333) = [(21998, 2), (21999, 2), (22000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ Elkies28.K28C109.rawData := by simp [Elkies28.K28C109.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum181 (mem109 Elkies28.K28Q011.datum181 hm0) ⟨21998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum182 (mem109 Elkies28.K28Q011.datum182 hm1) ⟨21999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum183 (mem110 Elkies28.K28Q011.datum183 hm2) ⟨22000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137333

namespace Row137334
local instance : Fact (Nat.Prime 249217) := ⟨Elkies28.K28Q011.datum187.prime⟩
noncomputable def split : SplitData 249217 where
  t0 := Elkies28.K28Q011.datum187.translatedRoot
  t1 := Elkies28.K28Q011.datum188.translatedRoot
  t2 := Elkies28.K28Q011.datum189.translatedRoot
  exponent := Elkies28.K28Q011.datum187.exponent
  root0 := Elkies28.K28Q011.datum187.root
  root1 := Elkies28.K28Q011.datum188.root
  root2 := Elkies28.K28Q011.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22004, by decide⟩ ⟨22005, by decide⟩ ⟨22006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137334) = [(22004, 2), (22005, 2), (22006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum187 (mem110 Elkies28.K28Q011.datum187 hm0) ⟨22004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum188 (mem110 Elkies28.K28Q011.datum188 hm1) ⟨22005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum189 (mem110 Elkies28.K28Q011.datum189 hm2) ⟨22006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137334

namespace Row137335
local instance : Fact (Nat.Prime 249257) := ⟨Elkies28.K28Q011.datum192.prime⟩
noncomputable def split : SplitData 249257 where
  t0 := Elkies28.K28Q011.datum192.translatedRoot
  t1 := Elkies28.K28Q011.datum193.translatedRoot
  t2 := Elkies28.K28Q011.datum194.translatedRoot
  exponent := Elkies28.K28Q011.datum192.exponent
  root0 := Elkies28.K28Q011.datum192.root
  root1 := Elkies28.K28Q011.datum193.root
  root2 := Elkies28.K28Q011.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22009, by decide⟩ ⟨22010, by decide⟩ ⟨22011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137335) = [(22009, 2), (22010, 2), (22011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum192 (mem110 Elkies28.K28Q011.datum192 hm0) ⟨22009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum193 (mem110 Elkies28.K28Q011.datum193 hm1) ⟨22010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum194 (mem110 Elkies28.K28Q011.datum194 hm2) ⟨22011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137335

namespace Row137336
local instance : Fact (Nat.Prime 249427) := ⟨Elkies28.K28Q011.datum202.prime⟩
noncomputable def split : SplitData 249427 where
  t0 := Elkies28.K28Q011.datum202.translatedRoot
  t1 := Elkies28.K28Q011.datum203.translatedRoot
  t2 := Elkies28.K28Q011.datum204.translatedRoot
  exponent := Elkies28.K28Q011.datum202.exponent
  root0 := Elkies28.K28Q011.datum202.root
  root1 := Elkies28.K28Q011.datum203.root
  root2 := Elkies28.K28Q011.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22019, by decide⟩ ⟨22020, by decide⟩ ⟨22021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137336) = [(22019, 2), (22020, 2), (22021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum202 (mem110 Elkies28.K28Q011.datum202 hm0) ⟨22019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum203 (mem110 Elkies28.K28Q011.datum203 hm1) ⟨22020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum204 (mem110 Elkies28.K28Q011.datum204 hm2) ⟨22021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137336

namespace Row137337
local instance : Fact (Nat.Prime 249499) := ⟨Elkies28.K28Q011.datum207.prime⟩
noncomputable def split : SplitData 249499 where
  t0 := Elkies28.K28Q011.datum207.translatedRoot
  t1 := Elkies28.K28Q011.datum208.translatedRoot
  t2 := Elkies28.K28Q011.datum209.translatedRoot
  exponent := Elkies28.K28Q011.datum207.exponent
  root0 := Elkies28.K28Q011.datum207.root
  root1 := Elkies28.K28Q011.datum208.root
  root2 := Elkies28.K28Q011.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22024, by decide⟩ ⟨22025, by decide⟩ ⟨22026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137337) = [(22024, 2), (22025, 2), (22026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum207 (mem110 Elkies28.K28Q011.datum207 hm0) ⟨22024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum208 (mem110 Elkies28.K28Q011.datum208 hm1) ⟨22025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum209 (mem110 Elkies28.K28Q011.datum209 hm2) ⟨22026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137337

namespace Row137338
local instance : Fact (Nat.Prime 249517) := ⟨Elkies28.K28Q011.datum211.prime⟩
noncomputable def split : SplitData 249517 where
  t0 := Elkies28.K28Q011.datum211.translatedRoot
  t1 := Elkies28.K28Q011.datum212.translatedRoot
  t2 := Elkies28.K28Q011.datum213.translatedRoot
  exponent := Elkies28.K28Q011.datum211.exponent
  root0 := Elkies28.K28Q011.datum211.root
  root1 := Elkies28.K28Q011.datum212.root
  root2 := Elkies28.K28Q011.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22028, by decide⟩ ⟨22029, by decide⟩ ⟨22030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137338) = [(22028, 2), (22029, 2), (22030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum211 (mem110 Elkies28.K28Q011.datum211 hm0) ⟨22028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum212 (mem110 Elkies28.K28Q011.datum212 hm1) ⟨22029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum213 (mem110 Elkies28.K28Q011.datum213 hm2) ⟨22030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137338

namespace Row137339
local instance : Fact (Nat.Prime 249521) := ⟨Elkies28.K28Q011.datum214.prime⟩
noncomputable def split : SplitData 249521 where
  t0 := Elkies28.K28Q011.datum214.translatedRoot
  t1 := Elkies28.K28Q011.datum215.translatedRoot
  t2 := Elkies28.K28Q011.datum216.translatedRoot
  exponent := Elkies28.K28Q011.datum214.exponent
  root0 := Elkies28.K28Q011.datum214.root
  root1 := Elkies28.K28Q011.datum215.root
  root2 := Elkies28.K28Q011.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22031, by decide⟩ ⟨22032, by decide⟩ ⟨22033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137339) = [(22031, 2), (22032, 2), (22033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum214 (mem110 Elkies28.K28Q011.datum214 hm0) ⟨22031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum215 (mem110 Elkies28.K28Q011.datum215 hm1) ⟨22032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum216 (mem110 Elkies28.K28Q011.datum216 hm2) ⟨22033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137339

namespace Row137340
local instance : Fact (Nat.Prime 249607) := ⟨Elkies28.K28Q011.datum222.prime⟩
noncomputable def split : SplitData 249607 where
  t0 := Elkies28.K28Q011.datum222.translatedRoot
  t1 := Elkies28.K28Q011.datum223.translatedRoot
  t2 := Elkies28.K28Q011.datum224.translatedRoot
  exponent := Elkies28.K28Q011.datum222.exponent
  root0 := Elkies28.K28Q011.datum222.root
  root1 := Elkies28.K28Q011.datum223.root
  root2 := Elkies28.K28Q011.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22039, by decide⟩ ⟨22040, by decide⟩ ⟨22041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137340) = [(22039, 2), (22040, 2), (22041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum222 (mem110 Elkies28.K28Q011.datum222 hm0) ⟨22039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum223 (mem110 Elkies28.K28Q011.datum223 hm1) ⟨22040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum224 (mem110 Elkies28.K28Q011.datum224 hm2) ⟨22041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137340

namespace Row137341
local instance : Fact (Nat.Prime 249647) := ⟨Elkies28.K28Q011.datum225.prime⟩
noncomputable def split : SplitData 249647 where
  t0 := Elkies28.K28Q011.datum225.translatedRoot
  t1 := Elkies28.K28Q011.datum226.translatedRoot
  t2 := Elkies28.K28Q011.datum227.translatedRoot
  exponent := Elkies28.K28Q011.datum225.exponent
  root0 := Elkies28.K28Q011.datum225.root
  root1 := Elkies28.K28Q011.datum226.root
  root2 := Elkies28.K28Q011.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22042, by decide⟩ ⟨22043, by decide⟩ ⟨22044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137341) = [(22042, 2), (22043, 2), (22044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum225 (mem110 Elkies28.K28Q011.datum225 hm0) ⟨22042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum226 (mem110 Elkies28.K28Q011.datum226 hm1) ⟨22043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum227 (mem110 Elkies28.K28Q011.datum227 hm2) ⟨22044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137341

namespace Row137342
local instance : Fact (Nat.Prime 249677) := ⟨Elkies28.K28Q011.datum228.prime⟩
noncomputable def split : SplitData 249677 where
  t0 := Elkies28.K28Q011.datum228.translatedRoot
  t1 := Elkies28.K28Q011.datum229.translatedRoot
  t2 := Elkies28.K28Q011.datum230.translatedRoot
  exponent := Elkies28.K28Q011.datum228.exponent
  root0 := Elkies28.K28Q011.datum228.root
  root1 := Elkies28.K28Q011.datum229.root
  root2 := Elkies28.K28Q011.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22045, by decide⟩ ⟨22046, by decide⟩ ⟨22047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137342) = [(22045, 2), (22046, 2), (22047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum228 (mem110 Elkies28.K28Q011.datum228 hm0) ⟨22045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum229 (mem110 Elkies28.K28Q011.datum229 hm1) ⟨22046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum230 (mem110 Elkies28.K28Q011.datum230 hm2) ⟨22047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137342

namespace Row137343
local instance : Fact (Nat.Prime 249727) := ⟨Elkies28.K28Q011.datum233.prime⟩
noncomputable def split : SplitData 249727 where
  t0 := Elkies28.K28Q011.datum233.translatedRoot
  t1 := Elkies28.K28Q011.datum234.translatedRoot
  t2 := Elkies28.K28Q011.datum235.translatedRoot
  exponent := Elkies28.K28Q011.datum233.exponent
  root0 := Elkies28.K28Q011.datum233.root
  root1 := Elkies28.K28Q011.datum234.root
  root2 := Elkies28.K28Q011.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22050, by decide⟩ ⟨22051, by decide⟩ ⟨22052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137343) = [(22050, 2), (22051, 2), (22052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum233 (mem110 Elkies28.K28Q011.datum233 hm0) ⟨22050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum234 (mem110 Elkies28.K28Q011.datum234 hm1) ⟨22051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum235 (mem110 Elkies28.K28Q011.datum235 hm2) ⟨22052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137343

namespace Row137344
local instance : Fact (Nat.Prime 249797) := ⟨Elkies28.K28Q011.datum238.prime⟩
noncomputable def split : SplitData 249797 where
  t0 := Elkies28.K28Q011.datum238.translatedRoot
  t1 := Elkies28.K28Q011.datum239.translatedRoot
  t2 := Elkies28.K28Q011.datum240.translatedRoot
  exponent := Elkies28.K28Q011.datum238.exponent
  root0 := Elkies28.K28Q011.datum238.root
  root1 := Elkies28.K28Q011.datum239.root
  root2 := Elkies28.K28Q011.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22055, by decide⟩ ⟨22056, by decide⟩ ⟨22057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137344) = [(22055, 2), (22056, 2), (22057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum238 (mem110 Elkies28.K28Q011.datum238 hm0) ⟨22055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum239 (mem110 Elkies28.K28Q011.datum239 hm1) ⟨22056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum240 (mem110 Elkies28.K28Q011.datum240 hm2) ⟨22057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137344

namespace Row137345
local instance : Fact (Nat.Prime 249811) := ⟨Elkies28.K28Q011.datum241.prime⟩
noncomputable def split : SplitData 249811 where
  t0 := Elkies28.K28Q011.datum241.translatedRoot
  t1 := Elkies28.K28Q011.datum242.translatedRoot
  t2 := Elkies28.K28Q011.datum243.translatedRoot
  exponent := Elkies28.K28Q011.datum241.exponent
  root0 := Elkies28.K28Q011.datum241.root
  root1 := Elkies28.K28Q011.datum242.root
  root2 := Elkies28.K28Q011.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22058, by decide⟩ ⟨22059, by decide⟩ ⟨22060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137345) = [(22058, 2), (22059, 2), (22060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum241 (mem110 Elkies28.K28Q011.datum241 hm0) ⟨22058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum242 (mem110 Elkies28.K28Q011.datum242 hm1) ⟨22059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum243 (mem110 Elkies28.K28Q011.datum243 hm2) ⟨22060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137345

namespace Row137346
local instance : Fact (Nat.Prime 249943) := ⟨Elkies28.K28Q011.datum250.prime⟩
noncomputable def split : SplitData 249943 where
  t0 := Elkies28.K28Q011.datum250.translatedRoot
  t1 := Elkies28.K28Q011.datum251.translatedRoot
  t2 := Elkies28.K28Q011.datum252.translatedRoot
  exponent := Elkies28.K28Q011.datum250.exponent
  root0 := Elkies28.K28Q011.datum250.root
  root1 := Elkies28.K28Q011.datum251.root
  root2 := Elkies28.K28Q011.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22067, by decide⟩ ⟨22068, by decide⟩ ⟨22069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137346) = [(22067, 2), (22068, 2), (22069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum250 (mem110 Elkies28.K28Q011.datum250 hm0) ⟨22067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum251 (mem110 Elkies28.K28Q011.datum251 hm1) ⟨22068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum252 (mem110 Elkies28.K28Q011.datum252 hm2) ⟨22069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137346

namespace Row137347
local instance : Fact (Nat.Prime 250051) := ⟨Elkies28.K28Q011.datum262.prime⟩
noncomputable def split : SplitData 250051 where
  t0 := Elkies28.K28Q011.datum262.translatedRoot
  t1 := Elkies28.K28Q011.datum263.translatedRoot
  t2 := Elkies28.K28Q011.datum264.translatedRoot
  exponent := Elkies28.K28Q011.datum262.exponent
  root0 := Elkies28.K28Q011.datum262.root
  root1 := Elkies28.K28Q011.datum263.root
  root2 := Elkies28.K28Q011.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22079, by decide⟩ ⟨22080, by decide⟩ ⟨22081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137347) = [(22079, 2), (22080, 2), (22081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum262 (mem110 Elkies28.K28Q011.datum262 hm0) ⟨22079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum263 (mem110 Elkies28.K28Q011.datum263 hm1) ⟨22080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum264 (mem110 Elkies28.K28Q011.datum264 hm2) ⟨22081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137347

def part000 : List (Fin 149155) := [rowFin 137248, rowFin 137249, rowFin 137250, rowFin 137251, rowFin 137252, rowFin 137253, rowFin 137254, rowFin 137255, rowFin 137256, rowFin 137257]

def part001 : List (Fin 149155) := [rowFin 137258, rowFin 137259, rowFin 137260, rowFin 137261, rowFin 137262, rowFin 137263, rowFin 137264, rowFin 137265, rowFin 137266, rowFin 137267]

def part002 : List (Fin 149155) := [rowFin 137268, rowFin 137269, rowFin 137270, rowFin 137271, rowFin 137272, rowFin 137273, rowFin 137274, rowFin 137275, rowFin 137276, rowFin 137277]

def part003 : List (Fin 149155) := [rowFin 137278, rowFin 137279, rowFin 137280, rowFin 137281, rowFin 137282, rowFin 137283, rowFin 137284, rowFin 137285, rowFin 137286, rowFin 137287]

def part004 : List (Fin 149155) := [rowFin 137288, rowFin 137289, rowFin 137290, rowFin 137291, rowFin 137292, rowFin 137293, rowFin 137294, rowFin 137295, rowFin 137296, rowFin 137297]

def part005 : List (Fin 149155) := [rowFin 137298, rowFin 137299, rowFin 137300, rowFin 137301, rowFin 137302, rowFin 137303, rowFin 137304, rowFin 137305, rowFin 137306, rowFin 137307]

def part006 : List (Fin 149155) := [rowFin 137308, rowFin 137309, rowFin 137310, rowFin 137311, rowFin 137312, rowFin 137313, rowFin 137314, rowFin 137315, rowFin 137316, rowFin 137317]

def part007 : List (Fin 149155) := [rowFin 137318, rowFin 137319, rowFin 137320, rowFin 137321, rowFin 137322, rowFin 137323, rowFin 137324, rowFin 137325, rowFin 137326, rowFin 137327]

def part008 : List (Fin 149155) := [rowFin 137328, rowFin 137329, rowFin 137330, rowFin 137331, rowFin 137332, rowFin 137333, rowFin 137334, rowFin 137335, rowFin 137336, rowFin 137337]

def part009 : List (Fin 149155) := [rowFin 137338, rowFin 137339, rowFin 137340, rowFin 137341, rowFin 137342, rowFin 137343, rowFin 137344, rowFin 137345, rowFin 137346, rowFin 137347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137248.done (And.intro Row137249.done (And.intro Row137250.done (And.intro Row137251.done (And.intro Row137252.done (And.intro Row137253.done (And.intro Row137254.done (And.intro Row137255.done (And.intro Row137256.done (Row137257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137258.done (And.intro Row137259.done (And.intro Row137260.done (And.intro Row137261.done (And.intro Row137262.done (And.intro Row137263.done (And.intro Row137264.done (And.intro Row137265.done (And.intro Row137266.done (Row137267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137268.done (And.intro Row137269.done (And.intro Row137270.done (And.intro Row137271.done (And.intro Row137272.done (And.intro Row137273.done (And.intro Row137274.done (And.intro Row137275.done (And.intro Row137276.done (Row137277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137278.done (And.intro Row137279.done (And.intro Row137280.done (And.intro Row137281.done (And.intro Row137282.done (And.intro Row137283.done (And.intro Row137284.done (And.intro Row137285.done (And.intro Row137286.done (Row137287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137288.done (And.intro Row137289.done (And.intro Row137290.done (And.intro Row137291.done (And.intro Row137292.done (And.intro Row137293.done (And.intro Row137294.done (And.intro Row137295.done (And.intro Row137296.done (Row137297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137298.done (And.intro Row137299.done (And.intro Row137300.done (And.intro Row137301.done (And.intro Row137302.done (And.intro Row137303.done (And.intro Row137304.done (And.intro Row137305.done (And.intro Row137306.done (Row137307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137308.done (And.intro Row137309.done (And.intro Row137310.done (And.intro Row137311.done (And.intro Row137312.done (And.intro Row137313.done (And.intro Row137314.done (And.intro Row137315.done (And.intro Row137316.done (Row137317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137318.done (And.intro Row137319.done (And.intro Row137320.done (And.intro Row137321.done (And.intro Row137322.done (And.intro Row137323.done (And.intro Row137324.done (And.intro Row137325.done (And.intro Row137326.done (Row137327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137328.done (And.intro Row137329.done (And.intro Row137330.done (And.intro Row137331.done (And.intro Row137332.done (And.intro Row137333.done (And.intro Row137334.done (And.intro Row137335.done (And.intro Row137336.done (Row137337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137338.done (And.intro Row137339.done (And.intro Row137340.done (And.intro Row137341.done (And.intro Row137342.done (And.intro Row137343.done (And.intro Row137344.done (And.intro Row137345.done (And.intro Row137346.done (Row137347.done)))))))))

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
end Elkies28.ScalarShards.G037
