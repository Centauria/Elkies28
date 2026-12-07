import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z040

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G147
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem437 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C437.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem438 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C438.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))

private lemma mem439 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C439.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))

private lemma mem440 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C440.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))

namespace Row148248
local instance : Fact (Nat.Prime 1125253) := ⟨Elkies28.K28Z040.datum042.prime⟩
noncomputable def split : SplitData 1125253 where
  t0 := Elkies28.K28Z040.datum042.translatedRoot
  t1 := Elkies28.K28Z040.datum043.translatedRoot
  t2 := Elkies28.K28Z040.datum044.translatedRoot
  exponent := Elkies28.K28Z040.datum042.exponent
  root0 := Elkies28.K28Z040.datum042.root
  root1 := Elkies28.K28Z040.datum043.root
  root2 := Elkies28.K28Z040.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87459, by decide⟩ ⟨87460, by decide⟩ ⟨87461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148248) = [(87459, 2), (87460, 2), (87461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum042 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum043 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum044 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum042 (mem437 Elkies28.K28Z040.datum042 hm0) ⟨87459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum043 (mem437 Elkies28.K28Z040.datum043 hm1) ⟨87460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum044 (mem437 Elkies28.K28Z040.datum044 hm2) ⟨87461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148248

namespace Row148249
local instance : Fact (Nat.Prime 1125283) := ⟨Elkies28.K28Z040.datum045.prime⟩
noncomputable def split : SplitData 1125283 where
  t0 := Elkies28.K28Z040.datum045.translatedRoot
  t1 := Elkies28.K28Z040.datum046.translatedRoot
  t2 := Elkies28.K28Z040.datum047.translatedRoot
  exponent := Elkies28.K28Z040.datum045.exponent
  root0 := Elkies28.K28Z040.datum045.root
  root1 := Elkies28.K28Z040.datum046.root
  root2 := Elkies28.K28Z040.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87462, by decide⟩ ⟨87463, by decide⟩ ⟨87464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148249) = [(87462, 2), (87463, 2), (87464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum045 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum046 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum047 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum045 (mem437 Elkies28.K28Z040.datum045 hm0) ⟨87462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum046 (mem437 Elkies28.K28Z040.datum046 hm1) ⟨87463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum047 (mem437 Elkies28.K28Z040.datum047 hm2) ⟨87464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148249

namespace Row148250
local instance : Fact (Nat.Prime 1125391) := ⟨Elkies28.K28Z040.datum050.prime⟩
noncomputable def split : SplitData 1125391 where
  t0 := Elkies28.K28Z040.datum050.translatedRoot
  t1 := Elkies28.K28Z040.datum051.translatedRoot
  t2 := Elkies28.K28Z040.datum052.translatedRoot
  exponent := Elkies28.K28Z040.datum050.exponent
  root0 := Elkies28.K28Z040.datum050.root
  root1 := Elkies28.K28Z040.datum051.root
  root2 := Elkies28.K28Z040.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87467, by decide⟩ ⟨87468, by decide⟩ ⟨87469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148250) = [(87467, 2), (87468, 2), (87469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum050 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum051 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum052 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum050 (mem437 Elkies28.K28Z040.datum050 hm0) ⟨87467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum051 (mem437 Elkies28.K28Z040.datum051 hm1) ⟨87468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum052 (mem437 Elkies28.K28Z040.datum052 hm2) ⟨87469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148250

namespace Row148251
local instance : Fact (Nat.Prime 1125569) := ⟨Elkies28.K28Z040.datum061.prime⟩
noncomputable def split : SplitData 1125569 where
  t0 := Elkies28.K28Z040.datum061.translatedRoot
  t1 := Elkies28.K28Z040.datum062.translatedRoot
  t2 := Elkies28.K28Z040.datum063.translatedRoot
  exponent := Elkies28.K28Z040.datum061.exponent
  root0 := Elkies28.K28Z040.datum061.root
  root1 := Elkies28.K28Z040.datum062.root
  root2 := Elkies28.K28Z040.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87478, by decide⟩ ⟨87479, by decide⟩ ⟨87480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148251) = [(87478, 2), (87479, 2), (87480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum061 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum062 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum063 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum061 (mem437 Elkies28.K28Z040.datum061 hm0) ⟨87478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum062 (mem437 Elkies28.K28Z040.datum062 hm1) ⟨87479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum063 (mem437 Elkies28.K28Z040.datum063 hm2) ⟨87480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148251

namespace Row148252
local instance : Fact (Nat.Prime 1125571) := ⟨Elkies28.K28Z040.datum064.prime⟩
noncomputable def split : SplitData 1125571 where
  t0 := Elkies28.K28Z040.datum064.translatedRoot
  t1 := Elkies28.K28Z040.datum065.translatedRoot
  t2 := Elkies28.K28Z040.datum066.translatedRoot
  exponent := Elkies28.K28Z040.datum064.exponent
  root0 := Elkies28.K28Z040.datum064.root
  root1 := Elkies28.K28Z040.datum065.root
  root2 := Elkies28.K28Z040.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87481, by decide⟩ ⟨87482, by decide⟩ ⟨87483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148252) = [(87481, 2), (87482, 2), (87483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum064 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum065 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum066 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum064 (mem437 Elkies28.K28Z040.datum064 hm0) ⟨87481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum065 (mem437 Elkies28.K28Z040.datum065 hm1) ⟨87482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum066 (mem437 Elkies28.K28Z040.datum066 hm2) ⟨87483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148252

namespace Row148253
local instance : Fact (Nat.Prime 1125629) := ⟨Elkies28.K28Z040.datum068.prime⟩
noncomputable def split : SplitData 1125629 where
  t0 := Elkies28.K28Z040.datum068.translatedRoot
  t1 := Elkies28.K28Z040.datum069.translatedRoot
  t2 := Elkies28.K28Z040.datum070.translatedRoot
  exponent := Elkies28.K28Z040.datum068.exponent
  root0 := Elkies28.K28Z040.datum068.root
  root1 := Elkies28.K28Z040.datum069.root
  root2 := Elkies28.K28Z040.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87485, by decide⟩ ⟨87486, by decide⟩ ⟨87487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148253) = [(87485, 2), (87486, 2), (87487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum068 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum069 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum070 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum068 (mem437 Elkies28.K28Z040.datum068 hm0) ⟨87485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum069 (mem437 Elkies28.K28Z040.datum069 hm1) ⟨87486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum070 (mem437 Elkies28.K28Z040.datum070 hm2) ⟨87487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148253

namespace Row148254
local instance : Fact (Nat.Prime 1125653) := ⟨Elkies28.K28Z040.datum072.prime⟩
noncomputable def split : SplitData 1125653 where
  t0 := Elkies28.K28Z040.datum072.translatedRoot
  t1 := Elkies28.K28Z040.datum073.translatedRoot
  t2 := Elkies28.K28Z040.datum074.translatedRoot
  exponent := Elkies28.K28Z040.datum072.exponent
  root0 := Elkies28.K28Z040.datum072.root
  root1 := Elkies28.K28Z040.datum073.root
  root2 := Elkies28.K28Z040.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87489, by decide⟩ ⟨87490, by decide⟩ ⟨87491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148254) = [(87489, 2), (87490, 2), (87491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum072 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum073 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum074 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum072 (mem437 Elkies28.K28Z040.datum072 hm0) ⟨87489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum073 (mem437 Elkies28.K28Z040.datum073 hm1) ⟨87490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum074 (mem437 Elkies28.K28Z040.datum074 hm2) ⟨87491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148254

namespace Row148255
local instance : Fact (Nat.Prime 1125857) := ⟨Elkies28.K28Z040.datum084.prime⟩
noncomputable def split : SplitData 1125857 where
  t0 := Elkies28.K28Z040.datum084.translatedRoot
  t1 := Elkies28.K28Z040.datum085.translatedRoot
  t2 := Elkies28.K28Z040.datum086.translatedRoot
  exponent := Elkies28.K28Z040.datum084.exponent
  root0 := Elkies28.K28Z040.datum084.root
  root1 := Elkies28.K28Z040.datum085.root
  root2 := Elkies28.K28Z040.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87501, by decide⟩ ⟨87502, by decide⟩ ⟨87503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148255) = [(87501, 2), (87502, 2), (87503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum084 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum085 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum086 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum084 (mem437 Elkies28.K28Z040.datum084 hm0) ⟨87501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum085 (mem437 Elkies28.K28Z040.datum085 hm1) ⟨87502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum086 (mem437 Elkies28.K28Z040.datum086 hm2) ⟨87503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148255

namespace Row148256
local instance : Fact (Nat.Prime 1125899) := ⟨Elkies28.K28Z040.datum087.prime⟩
noncomputable def split : SplitData 1125899 where
  t0 := Elkies28.K28Z040.datum087.translatedRoot
  t1 := Elkies28.K28Z040.datum088.translatedRoot
  t2 := Elkies28.K28Z040.datum089.translatedRoot
  exponent := Elkies28.K28Z040.datum087.exponent
  root0 := Elkies28.K28Z040.datum087.root
  root1 := Elkies28.K28Z040.datum088.root
  root2 := Elkies28.K28Z040.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87504, by decide⟩ ⟨87505, by decide⟩ ⟨87506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148256) = [(87504, 2), (87505, 2), (87506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum087 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum088 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum089 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum087 (mem437 Elkies28.K28Z040.datum087 hm0) ⟨87504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum088 (mem437 Elkies28.K28Z040.datum088 hm1) ⟨87505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum089 (mem437 Elkies28.K28Z040.datum089 hm2) ⟨87506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148256

namespace Row148257
local instance : Fact (Nat.Prime 1126211) := ⟨Elkies28.K28Z040.datum097.prime⟩
noncomputable def split : SplitData 1126211 where
  t0 := Elkies28.K28Z040.datum097.translatedRoot
  t1 := Elkies28.K28Z040.datum098.translatedRoot
  t2 := Elkies28.K28Z040.datum099.translatedRoot
  exponent := Elkies28.K28Z040.datum097.exponent
  root0 := Elkies28.K28Z040.datum097.root
  root1 := Elkies28.K28Z040.datum098.root
  root2 := Elkies28.K28Z040.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87514, by decide⟩ ⟨87515, by decide⟩ ⟨87516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148257) = [(87514, 2), (87515, 2), (87516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum097 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum098 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum099 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum097 (mem437 Elkies28.K28Z040.datum097 hm0) ⟨87514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum098 (mem437 Elkies28.K28Z040.datum098 hm1) ⟨87515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum099 (mem437 Elkies28.K28Z040.datum099 hm2) ⟨87516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148257

namespace Row148258
local instance : Fact (Nat.Prime 1126357) := ⟨Elkies28.K28Z040.datum107.prime⟩
noncomputable def split : SplitData 1126357 where
  t0 := Elkies28.K28Z040.datum107.translatedRoot
  t1 := Elkies28.K28Z040.datum108.translatedRoot
  t2 := Elkies28.K28Z040.datum109.translatedRoot
  exponent := Elkies28.K28Z040.datum107.exponent
  root0 := Elkies28.K28Z040.datum107.root
  root1 := Elkies28.K28Z040.datum108.root
  root2 := Elkies28.K28Z040.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87524, by decide⟩ ⟨87525, by decide⟩ ⟨87526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148258) = [(87524, 2), (87525, 2), (87526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum107 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum108 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum109 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum107 (mem437 Elkies28.K28Z040.datum107 hm0) ⟨87524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum108 (mem437 Elkies28.K28Z040.datum108 hm1) ⟨87525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum109 (mem437 Elkies28.K28Z040.datum109 hm2) ⟨87526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148258

namespace Row148259
local instance : Fact (Nat.Prime 1126399) := ⟨Elkies28.K28Z040.datum112.prime⟩
noncomputable def split : SplitData 1126399 where
  t0 := Elkies28.K28Z040.datum112.translatedRoot
  t1 := Elkies28.K28Z040.datum113.translatedRoot
  t2 := Elkies28.K28Z040.datum114.translatedRoot
  exponent := Elkies28.K28Z040.datum112.exponent
  root0 := Elkies28.K28Z040.datum112.root
  root1 := Elkies28.K28Z040.datum113.root
  root2 := Elkies28.K28Z040.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87529, by decide⟩ ⟨87530, by decide⟩ ⟨87531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148259) = [(87529, 2), (87530, 2), (87531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum112 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum113 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum114 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum112 (mem437 Elkies28.K28Z040.datum112 hm0) ⟨87529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum113 (mem437 Elkies28.K28Z040.datum113 hm1) ⟨87530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum114 (mem437 Elkies28.K28Z040.datum114 hm2) ⟨87531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148259

namespace Row148260
local instance : Fact (Nat.Prime 1126421) := ⟨Elkies28.K28Z040.datum115.prime⟩
noncomputable def split : SplitData 1126421 where
  t0 := Elkies28.K28Z040.datum115.translatedRoot
  t1 := Elkies28.K28Z040.datum116.translatedRoot
  t2 := Elkies28.K28Z040.datum117.translatedRoot
  exponent := Elkies28.K28Z040.datum115.exponent
  root0 := Elkies28.K28Z040.datum115.root
  root1 := Elkies28.K28Z040.datum116.root
  root2 := Elkies28.K28Z040.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87532, by decide⟩ ⟨87533, by decide⟩ ⟨87534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148260) = [(87532, 2), (87533, 2), (87534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum115 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum116 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum117 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum115 (mem437 Elkies28.K28Z040.datum115 hm0) ⟨87532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum116 (mem437 Elkies28.K28Z040.datum116 hm1) ⟨87533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum117 (mem437 Elkies28.K28Z040.datum117 hm2) ⟨87534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148260

namespace Row148261
local instance : Fact (Nat.Prime 1126483) := ⟨Elkies28.K28Z040.datum119.prime⟩
noncomputable def split : SplitData 1126483 where
  t0 := Elkies28.K28Z040.datum119.translatedRoot
  t1 := Elkies28.K28Z040.datum120.translatedRoot
  t2 := Elkies28.K28Z040.datum121.translatedRoot
  exponent := Elkies28.K28Z040.datum119.exponent
  root0 := Elkies28.K28Z040.datum119.root
  root1 := Elkies28.K28Z040.datum120.root
  root2 := Elkies28.K28Z040.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87536, by decide⟩ ⟨87537, by decide⟩ ⟨87538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148261) = [(87536, 2), (87537, 2), (87538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum119 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum120 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum121 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum119 (mem437 Elkies28.K28Z040.datum119 hm0) ⟨87536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum120 (mem437 Elkies28.K28Z040.datum120 hm1) ⟨87537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum121 (mem437 Elkies28.K28Z040.datum121 hm2) ⟨87538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148261

namespace Row148262
local instance : Fact (Nat.Prime 1127033) := ⟨Elkies28.K28Z040.datum145.prime⟩
noncomputable def split : SplitData 1127033 where
  t0 := Elkies28.K28Z040.datum145.translatedRoot
  t1 := Elkies28.K28Z040.datum146.translatedRoot
  t2 := Elkies28.K28Z040.datum147.translatedRoot
  exponent := Elkies28.K28Z040.datum145.exponent
  root0 := Elkies28.K28Z040.datum145.root
  root1 := Elkies28.K28Z040.datum146.root
  root2 := Elkies28.K28Z040.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87562, by decide⟩ ⟨87563, by decide⟩ ⟨87564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148262) = [(87562, 2), (87563, 2), (87564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum145 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum146 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum147 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum145 (mem437 Elkies28.K28Z040.datum145 hm0) ⟨87562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum146 (mem437 Elkies28.K28Z040.datum146 hm1) ⟨87563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum147 (mem437 Elkies28.K28Z040.datum147 hm2) ⟨87564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148262

namespace Row148263
local instance : Fact (Nat.Prime 1127051) := ⟨Elkies28.K28Z040.datum148.prime⟩
noncomputable def split : SplitData 1127051 where
  t0 := Elkies28.K28Z040.datum148.translatedRoot
  t1 := Elkies28.K28Z040.datum149.translatedRoot
  t2 := Elkies28.K28Z040.datum150.translatedRoot
  exponent := Elkies28.K28Z040.datum148.exponent
  root0 := Elkies28.K28Z040.datum148.root
  root1 := Elkies28.K28Z040.datum149.root
  root2 := Elkies28.K28Z040.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87565, by decide⟩ ⟨87566, by decide⟩ ⟨87567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148263) = [(87565, 2), (87566, 2), (87567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum148 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum149 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum150 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum148 (mem437 Elkies28.K28Z040.datum148 hm0) ⟨87565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum149 (mem437 Elkies28.K28Z040.datum149 hm1) ⟨87566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum150 (mem437 Elkies28.K28Z040.datum150 hm2) ⟨87567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148263

namespace Row148264
local instance : Fact (Nat.Prime 1127183) := ⟨Elkies28.K28Z040.datum154.prime⟩
noncomputable def split : SplitData 1127183 where
  t0 := Elkies28.K28Z040.datum154.translatedRoot
  t1 := Elkies28.K28Z040.datum155.translatedRoot
  t2 := Elkies28.K28Z040.datum156.translatedRoot
  exponent := Elkies28.K28Z040.datum154.exponent
  root0 := Elkies28.K28Z040.datum154.root
  root1 := Elkies28.K28Z040.datum155.root
  root2 := Elkies28.K28Z040.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87571, by decide⟩ ⟨87572, by decide⟩ ⟨87573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148264) = [(87571, 2), (87572, 2), (87573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum154 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum155 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum156 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum154 (mem437 Elkies28.K28Z040.datum154 hm0) ⟨87571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum155 (mem437 Elkies28.K28Z040.datum155 hm1) ⟨87572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum156 (mem437 Elkies28.K28Z040.datum156 hm2) ⟨87573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148264

namespace Row148265
local instance : Fact (Nat.Prime 1127297) := ⟨Elkies28.K28Z040.datum162.prime⟩
noncomputable def split : SplitData 1127297 where
  t0 := Elkies28.K28Z040.datum162.translatedRoot
  t1 := Elkies28.K28Z040.datum163.translatedRoot
  t2 := Elkies28.K28Z040.datum164.translatedRoot
  exponent := Elkies28.K28Z040.datum162.exponent
  root0 := Elkies28.K28Z040.datum162.root
  root1 := Elkies28.K28Z040.datum163.root
  root2 := Elkies28.K28Z040.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87579, by decide⟩ ⟨87580, by decide⟩ ⟨87581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148265) = [(87579, 2), (87580, 2), (87581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum162 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum163 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum164 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum162 (mem437 Elkies28.K28Z040.datum162 hm0) ⟨87579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum163 (mem437 Elkies28.K28Z040.datum163 hm1) ⟨87580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum164 (mem437 Elkies28.K28Z040.datum164 hm2) ⟨87581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148265

namespace Row148266
local instance : Fact (Nat.Prime 1127407) := ⟨Elkies28.K28Z040.datum171.prime⟩
noncomputable def split : SplitData 1127407 where
  t0 := Elkies28.K28Z040.datum171.translatedRoot
  t1 := Elkies28.K28Z040.datum172.translatedRoot
  t2 := Elkies28.K28Z040.datum173.translatedRoot
  exponent := Elkies28.K28Z040.datum171.exponent
  root0 := Elkies28.K28Z040.datum171.root
  root1 := Elkies28.K28Z040.datum172.root
  root2 := Elkies28.K28Z040.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87588, by decide⟩ ⟨87589, by decide⟩ ⟨87590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148266) = [(87588, 2), (87589, 2), (87590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum171 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum172 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum173 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum171 (mem437 Elkies28.K28Z040.datum171 hm0) ⟨87588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum172 (mem437 Elkies28.K28Z040.datum172 hm1) ⟨87589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum173 (mem437 Elkies28.K28Z040.datum173 hm2) ⟨87590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148266

namespace Row148267
local instance : Fact (Nat.Prime 1127411) := ⟨Elkies28.K28Z040.datum174.prime⟩
noncomputable def split : SplitData 1127411 where
  t0 := Elkies28.K28Z040.datum174.translatedRoot
  t1 := Elkies28.K28Z040.datum175.translatedRoot
  t2 := Elkies28.K28Z040.datum176.translatedRoot
  exponent := Elkies28.K28Z040.datum174.exponent
  root0 := Elkies28.K28Z040.datum174.root
  root1 := Elkies28.K28Z040.datum175.root
  root2 := Elkies28.K28Z040.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87591, by decide⟩ ⟨87592, by decide⟩ ⟨87593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148267) = [(87591, 2), (87592, 2), (87593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum174 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum175 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum176 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum174 (mem437 Elkies28.K28Z040.datum174 hm0) ⟨87591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum175 (mem437 Elkies28.K28Z040.datum175 hm1) ⟨87592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum176 (mem437 Elkies28.K28Z040.datum176 hm2) ⟨87593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148267

namespace Row148268
local instance : Fact (Nat.Prime 1127443) := ⟨Elkies28.K28Z040.datum177.prime⟩
noncomputable def split : SplitData 1127443 where
  t0 := Elkies28.K28Z040.datum177.translatedRoot
  t1 := Elkies28.K28Z040.datum178.translatedRoot
  t2 := Elkies28.K28Z040.datum179.translatedRoot
  exponent := Elkies28.K28Z040.datum177.exponent
  root0 := Elkies28.K28Z040.datum177.root
  root1 := Elkies28.K28Z040.datum178.root
  root2 := Elkies28.K28Z040.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87594, by decide⟩ ⟨87595, by decide⟩ ⟨87596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148268) = [(87594, 2), (87595, 2), (87596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum177 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum178 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum179 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum177 (mem437 Elkies28.K28Z040.datum177 hm0) ⟨87594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum178 (mem437 Elkies28.K28Z040.datum178 hm1) ⟨87595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum179 (mem437 Elkies28.K28Z040.datum179 hm2) ⟨87596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148268

namespace Row148269
local instance : Fact (Nat.Prime 1127531) := ⟨Elkies28.K28Z040.datum185.prime⟩
noncomputable def split : SplitData 1127531 where
  t0 := Elkies28.K28Z040.datum185.translatedRoot
  t1 := Elkies28.K28Z040.datum186.translatedRoot
  t2 := Elkies28.K28Z040.datum187.translatedRoot
  exponent := Elkies28.K28Z040.datum185.exponent
  root0 := Elkies28.K28Z040.datum185.root
  root1 := Elkies28.K28Z040.datum186.root
  root2 := Elkies28.K28Z040.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87602, by decide⟩ ⟨87603, by decide⟩ ⟨87604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148269) = [(87602, 2), (87603, 2), (87604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum185 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum186 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum187 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum185 (mem438 Elkies28.K28Z040.datum185 hm0) ⟨87602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum186 (mem438 Elkies28.K28Z040.datum186 hm1) ⟨87603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum187 (mem438 Elkies28.K28Z040.datum187 hm2) ⟨87604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148269

namespace Row148270
local instance : Fact (Nat.Prime 1127617) := ⟨Elkies28.K28Z040.datum190.prime⟩
noncomputable def split : SplitData 1127617 where
  t0 := Elkies28.K28Z040.datum190.translatedRoot
  t1 := Elkies28.K28Z040.datum191.translatedRoot
  t2 := Elkies28.K28Z040.datum192.translatedRoot
  exponent := Elkies28.K28Z040.datum190.exponent
  root0 := Elkies28.K28Z040.datum190.root
  root1 := Elkies28.K28Z040.datum191.root
  root2 := Elkies28.K28Z040.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87607, by decide⟩ ⟨87608, by decide⟩ ⟨87609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148270) = [(87607, 2), (87608, 2), (87609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum190 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum191 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum192 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum190 (mem438 Elkies28.K28Z040.datum190 hm0) ⟨87607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum191 (mem438 Elkies28.K28Z040.datum191 hm1) ⟨87608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum192 (mem438 Elkies28.K28Z040.datum192 hm2) ⟨87609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148270

namespace Row148271
local instance : Fact (Nat.Prime 1127683) := ⟨Elkies28.K28Z040.datum195.prime⟩
noncomputable def split : SplitData 1127683 where
  t0 := Elkies28.K28Z040.datum195.translatedRoot
  t1 := Elkies28.K28Z040.datum196.translatedRoot
  t2 := Elkies28.K28Z040.datum197.translatedRoot
  exponent := Elkies28.K28Z040.datum195.exponent
  root0 := Elkies28.K28Z040.datum195.root
  root1 := Elkies28.K28Z040.datum196.root
  root2 := Elkies28.K28Z040.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87612, by decide⟩ ⟨87613, by decide⟩ ⟨87614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148271) = [(87612, 2), (87613, 2), (87614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum195 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum196 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum197 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum195 (mem438 Elkies28.K28Z040.datum195 hm0) ⟨87612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum196 (mem438 Elkies28.K28Z040.datum196 hm1) ⟨87613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum197 (mem438 Elkies28.K28Z040.datum197 hm2) ⟨87614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148271

namespace Row148272
local instance : Fact (Nat.Prime 1127813) := ⟨Elkies28.K28Z040.datum204.prime⟩
noncomputable def split : SplitData 1127813 where
  t0 := Elkies28.K28Z040.datum204.translatedRoot
  t1 := Elkies28.K28Z040.datum205.translatedRoot
  t2 := Elkies28.K28Z040.datum206.translatedRoot
  exponent := Elkies28.K28Z040.datum204.exponent
  root0 := Elkies28.K28Z040.datum204.root
  root1 := Elkies28.K28Z040.datum205.root
  root2 := Elkies28.K28Z040.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87621, by decide⟩ ⟨87622, by decide⟩ ⟨87623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148272) = [(87621, 2), (87622, 2), (87623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum204 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum205 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum206 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum204 (mem438 Elkies28.K28Z040.datum204 hm0) ⟨87621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum205 (mem438 Elkies28.K28Z040.datum205 hm1) ⟨87622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum206 (mem438 Elkies28.K28Z040.datum206 hm2) ⟨87623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148272

namespace Row148273
local instance : Fact (Nat.Prime 1127891) := ⟨Elkies28.K28Z040.datum208.prime⟩
noncomputable def split : SplitData 1127891 where
  t0 := Elkies28.K28Z040.datum208.translatedRoot
  t1 := Elkies28.K28Z040.datum209.translatedRoot
  t2 := Elkies28.K28Z040.datum210.translatedRoot
  exponent := Elkies28.K28Z040.datum208.exponent
  root0 := Elkies28.K28Z040.datum208.root
  root1 := Elkies28.K28Z040.datum209.root
  root2 := Elkies28.K28Z040.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87625, by decide⟩ ⟨87626, by decide⟩ ⟨87627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148273) = [(87625, 2), (87626, 2), (87627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum208 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum209 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum210 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum208 (mem438 Elkies28.K28Z040.datum208 hm0) ⟨87625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum209 (mem438 Elkies28.K28Z040.datum209 hm1) ⟨87626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum210 (mem438 Elkies28.K28Z040.datum210 hm2) ⟨87627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148273

namespace Row148274
local instance : Fact (Nat.Prime 1127969) := ⟨Elkies28.K28Z040.datum213.prime⟩
noncomputable def split : SplitData 1127969 where
  t0 := Elkies28.K28Z040.datum213.translatedRoot
  t1 := Elkies28.K28Z040.datum214.translatedRoot
  t2 := Elkies28.K28Z040.datum215.translatedRoot
  exponent := Elkies28.K28Z040.datum213.exponent
  root0 := Elkies28.K28Z040.datum213.root
  root1 := Elkies28.K28Z040.datum214.root
  root2 := Elkies28.K28Z040.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87630, by decide⟩ ⟨87631, by decide⟩ ⟨87632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148274) = [(87630, 2), (87631, 2), (87632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum213 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum214 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum215 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum213 (mem438 Elkies28.K28Z040.datum213 hm0) ⟨87630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum214 (mem438 Elkies28.K28Z040.datum214 hm1) ⟨87631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum215 (mem438 Elkies28.K28Z040.datum215 hm2) ⟨87632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148274

namespace Row148275
local instance : Fact (Nat.Prime 1127993) := ⟨Elkies28.K28Z040.datum217.prime⟩
noncomputable def split : SplitData 1127993 where
  t0 := Elkies28.K28Z040.datum217.translatedRoot
  t1 := Elkies28.K28Z040.datum218.translatedRoot
  t2 := Elkies28.K28Z040.datum219.translatedRoot
  exponent := Elkies28.K28Z040.datum217.exponent
  root0 := Elkies28.K28Z040.datum217.root
  root1 := Elkies28.K28Z040.datum218.root
  root2 := Elkies28.K28Z040.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87634, by decide⟩ ⟨87635, by decide⟩ ⟨87636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148275) = [(87634, 2), (87635, 2), (87636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum217 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum218 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum219 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum217 (mem438 Elkies28.K28Z040.datum217 hm0) ⟨87634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum218 (mem438 Elkies28.K28Z040.datum218 hm1) ⟨87635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum219 (mem438 Elkies28.K28Z040.datum219 hm2) ⟨87636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148275

namespace Row148276
local instance : Fact (Nat.Prime 1128089) := ⟨Elkies28.K28Z040.datum221.prime⟩
noncomputable def split : SplitData 1128089 where
  t0 := Elkies28.K28Z040.datum221.translatedRoot
  t1 := Elkies28.K28Z040.datum222.translatedRoot
  t2 := Elkies28.K28Z040.datum223.translatedRoot
  exponent := Elkies28.K28Z040.datum221.exponent
  root0 := Elkies28.K28Z040.datum221.root
  root1 := Elkies28.K28Z040.datum222.root
  root2 := Elkies28.K28Z040.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87638, by decide⟩ ⟨87639, by decide⟩ ⟨87640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148276) = [(87638, 2), (87639, 2), (87640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum221 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum222 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum223 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum221 (mem438 Elkies28.K28Z040.datum221 hm0) ⟨87638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum222 (mem438 Elkies28.K28Z040.datum222 hm1) ⟨87639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum223 (mem438 Elkies28.K28Z040.datum223 hm2) ⟨87640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148276

namespace Row148277
local instance : Fact (Nat.Prime 1128091) := ⟨Elkies28.K28Z040.datum224.prime⟩
noncomputable def split : SplitData 1128091 where
  t0 := Elkies28.K28Z040.datum224.translatedRoot
  t1 := Elkies28.K28Z040.datum225.translatedRoot
  t2 := Elkies28.K28Z040.datum226.translatedRoot
  exponent := Elkies28.K28Z040.datum224.exponent
  root0 := Elkies28.K28Z040.datum224.root
  root1 := Elkies28.K28Z040.datum225.root
  root2 := Elkies28.K28Z040.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87641, by decide⟩ ⟨87642, by decide⟩ ⟨87643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148277) = [(87641, 2), (87642, 2), (87643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum224 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum225 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum226 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum224 (mem438 Elkies28.K28Z040.datum224 hm0) ⟨87641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum225 (mem438 Elkies28.K28Z040.datum225 hm1) ⟨87642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum226 (mem438 Elkies28.K28Z040.datum226 hm2) ⟨87643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148277

namespace Row148278
local instance : Fact (Nat.Prime 1128181) := ⟨Elkies28.K28Z040.datum231.prime⟩
noncomputable def split : SplitData 1128181 where
  t0 := Elkies28.K28Z040.datum231.translatedRoot
  t1 := Elkies28.K28Z040.datum232.translatedRoot
  t2 := Elkies28.K28Z040.datum233.translatedRoot
  exponent := Elkies28.K28Z040.datum231.exponent
  root0 := Elkies28.K28Z040.datum231.root
  root1 := Elkies28.K28Z040.datum232.root
  root2 := Elkies28.K28Z040.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87648, by decide⟩ ⟨87649, by decide⟩ ⟨87650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148278) = [(87648, 2), (87649, 2), (87650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum231 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum232 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum233 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum231 (mem438 Elkies28.K28Z040.datum231 hm0) ⟨87648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum232 (mem438 Elkies28.K28Z040.datum232 hm1) ⟨87649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum233 (mem438 Elkies28.K28Z040.datum233 hm2) ⟨87650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148278

namespace Row148279
local instance : Fact (Nat.Prime 1128313) := ⟨Elkies28.K28Z040.datum240.prime⟩
noncomputable def split : SplitData 1128313 where
  t0 := Elkies28.K28Z040.datum240.translatedRoot
  t1 := Elkies28.K28Z040.datum241.translatedRoot
  t2 := Elkies28.K28Z040.datum242.translatedRoot
  exponent := Elkies28.K28Z040.datum240.exponent
  root0 := Elkies28.K28Z040.datum240.root
  root1 := Elkies28.K28Z040.datum241.root
  root2 := Elkies28.K28Z040.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87657, by decide⟩ ⟨87658, by decide⟩ ⟨87659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148279) = [(87657, 2), (87658, 2), (87659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum240 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum241 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum242 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum240 (mem438 Elkies28.K28Z040.datum240 hm0) ⟨87657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum241 (mem438 Elkies28.K28Z040.datum241 hm1) ⟨87658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum242 (mem438 Elkies28.K28Z040.datum242 hm2) ⟨87659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148279

namespace Row148280
local instance : Fact (Nat.Prime 1128383) := ⟨Elkies28.K28Z040.datum245.prime⟩
noncomputable def split : SplitData 1128383 where
  t0 := Elkies28.K28Z040.datum245.translatedRoot
  t1 := Elkies28.K28Z040.datum246.translatedRoot
  t2 := Elkies28.K28Z040.datum247.translatedRoot
  exponent := Elkies28.K28Z040.datum245.exponent
  root0 := Elkies28.K28Z040.datum245.root
  root1 := Elkies28.K28Z040.datum246.root
  root2 := Elkies28.K28Z040.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87662, by decide⟩ ⟨87663, by decide⟩ ⟨87664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148280) = [(87662, 2), (87663, 2), (87664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum245 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum246 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum247 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum245 (mem438 Elkies28.K28Z040.datum245 hm0) ⟨87662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum246 (mem438 Elkies28.K28Z040.datum246 hm1) ⟨87663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum247 (mem438 Elkies28.K28Z040.datum247 hm2) ⟨87664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148280

namespace Row148281
local instance : Fact (Nat.Prime 1128503) := ⟨Elkies28.K28Z040.datum253.prime⟩
noncomputable def split : SplitData 1128503 where
  t0 := Elkies28.K28Z040.datum253.translatedRoot
  t1 := Elkies28.K28Z040.datum254.translatedRoot
  t2 := Elkies28.K28Z040.datum255.translatedRoot
  exponent := Elkies28.K28Z040.datum253.exponent
  root0 := Elkies28.K28Z040.datum253.root
  root1 := Elkies28.K28Z040.datum254.root
  root2 := Elkies28.K28Z040.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87670, by decide⟩ ⟨87671, by decide⟩ ⟨87672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148281) = [(87670, 2), (87671, 2), (87672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum253 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum254 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum255 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum253 (mem438 Elkies28.K28Z040.datum253 hm0) ⟨87670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum254 (mem438 Elkies28.K28Z040.datum254 hm1) ⟨87671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum255 (mem438 Elkies28.K28Z040.datum255 hm2) ⟨87672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148281

namespace Row148282
local instance : Fact (Nat.Prime 1128599) := ⟨Elkies28.K28Z040.datum261.prime⟩
noncomputable def split : SplitData 1128599 where
  t0 := Elkies28.K28Z040.datum261.translatedRoot
  t1 := Elkies28.K28Z040.datum262.translatedRoot
  t2 := Elkies28.K28Z040.datum263.translatedRoot
  exponent := Elkies28.K28Z040.datum261.exponent
  root0 := Elkies28.K28Z040.datum261.root
  root1 := Elkies28.K28Z040.datum262.root
  root2 := Elkies28.K28Z040.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87678, by decide⟩ ⟨87679, by decide⟩ ⟨87680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148282) = [(87678, 2), (87679, 2), (87680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum261 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum262 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum263 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum261 (mem438 Elkies28.K28Z040.datum261 hm0) ⟨87678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum262 (mem438 Elkies28.K28Z040.datum262 hm1) ⟨87679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum263 (mem438 Elkies28.K28Z040.datum263 hm2) ⟨87680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148282

namespace Row148283
local instance : Fact (Nat.Prime 1128623) := ⟨Elkies28.K28Z040.datum265.prime⟩
noncomputable def split : SplitData 1128623 where
  t0 := Elkies28.K28Z040.datum265.translatedRoot
  t1 := Elkies28.K28Z040.datum266.translatedRoot
  t2 := Elkies28.K28Z040.datum267.translatedRoot
  exponent := Elkies28.K28Z040.datum265.exponent
  root0 := Elkies28.K28Z040.datum265.root
  root1 := Elkies28.K28Z040.datum266.root
  root2 := Elkies28.K28Z040.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87682, by decide⟩ ⟨87683, by decide⟩ ⟨87684, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148283) = [(87682, 2), (87683, 2), (87684, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum265 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum266 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum267 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum265 (mem438 Elkies28.K28Z040.datum265 hm0) ⟨87682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum266 (mem438 Elkies28.K28Z040.datum266 hm1) ⟨87683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum267 (mem438 Elkies28.K28Z040.datum267 hm2) ⟨87684, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148283

namespace Row148284
local instance : Fact (Nat.Prime 1128641) := ⟨Elkies28.K28Z040.datum268.prime⟩
noncomputable def split : SplitData 1128641 where
  t0 := Elkies28.K28Z040.datum268.translatedRoot
  t1 := Elkies28.K28Z040.datum269.translatedRoot
  t2 := Elkies28.K28Z040.datum270.translatedRoot
  exponent := Elkies28.K28Z040.datum268.exponent
  root0 := Elkies28.K28Z040.datum268.root
  root1 := Elkies28.K28Z040.datum269.root
  root2 := Elkies28.K28Z040.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87685, by decide⟩ ⟨87686, by decide⟩ ⟨87687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148284) = [(87685, 2), (87686, 2), (87687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum268 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum269 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum270 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum268 (mem438 Elkies28.K28Z040.datum268 hm0) ⟨87685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum269 (mem438 Elkies28.K28Z040.datum269 hm1) ⟨87686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum270 (mem438 Elkies28.K28Z040.datum270 hm2) ⟨87687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148284

namespace Row148285
local instance : Fact (Nat.Prime 1128703) := ⟨Elkies28.K28Z040.datum272.prime⟩
noncomputable def split : SplitData 1128703 where
  t0 := Elkies28.K28Z040.datum272.translatedRoot
  t1 := Elkies28.K28Z040.datum273.translatedRoot
  t2 := Elkies28.K28Z040.datum274.translatedRoot
  exponent := Elkies28.K28Z040.datum272.exponent
  root0 := Elkies28.K28Z040.datum272.root
  root1 := Elkies28.K28Z040.datum273.root
  root2 := Elkies28.K28Z040.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87689, by decide⟩ ⟨87690, by decide⟩ ⟨87691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148285) = [(87689, 2), (87690, 2), (87691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum272 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum273 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum274 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum272 (mem438 Elkies28.K28Z040.datum272 hm0) ⟨87689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum273 (mem438 Elkies28.K28Z040.datum273 hm1) ⟨87690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum274 (mem438 Elkies28.K28Z040.datum274 hm2) ⟨87691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148285

namespace Row148286
local instance : Fact (Nat.Prime 1128727) := ⟨Elkies28.K28Z040.datum275.prime⟩
noncomputable def split : SplitData 1128727 where
  t0 := Elkies28.K28Z040.datum275.translatedRoot
  t1 := Elkies28.K28Z040.datum276.translatedRoot
  t2 := Elkies28.K28Z040.datum277.translatedRoot
  exponent := Elkies28.K28Z040.datum275.exponent
  root0 := Elkies28.K28Z040.datum275.root
  root1 := Elkies28.K28Z040.datum276.root
  root2 := Elkies28.K28Z040.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87692, by decide⟩ ⟨87693, by decide⟩ ⟨87694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148286) = [(87692, 2), (87693, 2), (87694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum275 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum276 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum277 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum275 (mem438 Elkies28.K28Z040.datum275 hm0) ⟨87692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum276 (mem438 Elkies28.K28Z040.datum276 hm1) ⟨87693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum277 (mem438 Elkies28.K28Z040.datum277 hm2) ⟨87694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148286

namespace Row148287
local instance : Fact (Nat.Prime 1128731) := ⟨Elkies28.K28Z040.datum278.prime⟩
noncomputable def split : SplitData 1128731 where
  t0 := Elkies28.K28Z040.datum278.translatedRoot
  t1 := Elkies28.K28Z040.datum279.translatedRoot
  t2 := Elkies28.K28Z040.datum280.translatedRoot
  exponent := Elkies28.K28Z040.datum278.exponent
  root0 := Elkies28.K28Z040.datum278.root
  root1 := Elkies28.K28Z040.datum279.root
  root2 := Elkies28.K28Z040.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87695, by decide⟩ ⟨87696, by decide⟩ ⟨87697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148287) = [(87695, 2), (87696, 2), (87697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum278 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum279 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum280 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum278 (mem438 Elkies28.K28Z040.datum278 hm0) ⟨87695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum279 (mem438 Elkies28.K28Z040.datum279 hm1) ⟨87696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum280 (mem438 Elkies28.K28Z040.datum280 hm2) ⟨87697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148287

namespace Row148288
local instance : Fact (Nat.Prime 1128769) := ⟨Elkies28.K28Z040.datum281.prime⟩
noncomputable def split : SplitData 1128769 where
  t0 := Elkies28.K28Z040.datum281.translatedRoot
  t1 := Elkies28.K28Z040.datum282.translatedRoot
  t2 := Elkies28.K28Z040.datum283.translatedRoot
  exponent := Elkies28.K28Z040.datum281.exponent
  root0 := Elkies28.K28Z040.datum281.root
  root1 := Elkies28.K28Z040.datum282.root
  root2 := Elkies28.K28Z040.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87698, by decide⟩ ⟨87699, by decide⟩ ⟨87700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148288) = [(87698, 2), (87699, 2), (87700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum281 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum282 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum283 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum281 (mem438 Elkies28.K28Z040.datum281 hm0) ⟨87698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum282 (mem438 Elkies28.K28Z040.datum282 hm1) ⟨87699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum283 (mem438 Elkies28.K28Z040.datum283 hm2) ⟨87700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148288

namespace Row148289
local instance : Fact (Nat.Prime 1128931) := ⟨Elkies28.K28Z040.datum291.prime⟩
noncomputable def split : SplitData 1128931 where
  t0 := Elkies28.K28Z040.datum291.translatedRoot
  t1 := Elkies28.K28Z040.datum292.translatedRoot
  t2 := Elkies28.K28Z040.datum293.translatedRoot
  exponent := Elkies28.K28Z040.datum291.exponent
  root0 := Elkies28.K28Z040.datum291.root
  root1 := Elkies28.K28Z040.datum292.root
  root2 := Elkies28.K28Z040.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87708, by decide⟩ ⟨87709, by decide⟩ ⟨87710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148289) = [(87708, 2), (87709, 2), (87710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum291 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum292 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum293 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum291 (mem438 Elkies28.K28Z040.datum291 hm0) ⟨87708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum292 (mem438 Elkies28.K28Z040.datum292 hm1) ⟨87709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum293 (mem438 Elkies28.K28Z040.datum293 hm2) ⟨87710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148289

namespace Row148290
local instance : Fact (Nat.Prime 1128977) := ⟨Elkies28.K28Z040.datum297.prime⟩
noncomputable def split : SplitData 1128977 where
  t0 := Elkies28.K28Z040.datum297.translatedRoot
  t1 := Elkies28.K28Z040.datum298.translatedRoot
  t2 := Elkies28.K28Z040.datum299.translatedRoot
  exponent := Elkies28.K28Z040.datum297.exponent
  root0 := Elkies28.K28Z040.datum297.root
  root1 := Elkies28.K28Z040.datum298.root
  root2 := Elkies28.K28Z040.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87714, by decide⟩ ⟨87715, by decide⟩ ⟨87716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148290) = [(87714, 2), (87715, 2), (87716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum297 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum298 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum299 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum297 (mem438 Elkies28.K28Z040.datum297 hm0) ⟨87714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum298 (mem438 Elkies28.K28Z040.datum298 hm1) ⟨87715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum299 (mem438 Elkies28.K28Z040.datum299 hm2) ⟨87716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148290

namespace Row148291
local instance : Fact (Nat.Prime 1129013) := ⟨Elkies28.K28Z040.datum300.prime⟩
noncomputable def split : SplitData 1129013 where
  t0 := Elkies28.K28Z040.datum300.translatedRoot
  t1 := Elkies28.K28Z040.datum301.translatedRoot
  t2 := Elkies28.K28Z040.datum302.translatedRoot
  exponent := Elkies28.K28Z040.datum300.exponent
  root0 := Elkies28.K28Z040.datum300.root
  root1 := Elkies28.K28Z040.datum301.root
  root2 := Elkies28.K28Z040.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87717, by decide⟩ ⟨87718, by decide⟩ ⟨87719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148291) = [(87717, 2), (87718, 2), (87719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum300 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum301 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum302 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum300 (mem438 Elkies28.K28Z040.datum300 hm0) ⟨87717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum301 (mem438 Elkies28.K28Z040.datum301 hm1) ⟨87718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum302 (mem438 Elkies28.K28Z040.datum302 hm2) ⟨87719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148291

namespace Row148292
local instance : Fact (Nat.Prime 1129033) := ⟨Elkies28.K28Z040.datum304.prime⟩
noncomputable def split : SplitData 1129033 where
  t0 := Elkies28.K28Z040.datum304.translatedRoot
  t1 := Elkies28.K28Z040.datum305.translatedRoot
  t2 := Elkies28.K28Z040.datum306.translatedRoot
  exponent := Elkies28.K28Z040.datum304.exponent
  root0 := Elkies28.K28Z040.datum304.root
  root1 := Elkies28.K28Z040.datum305.root
  root2 := Elkies28.K28Z040.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87721, by decide⟩ ⟨87722, by decide⟩ ⟨87723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148292) = [(87721, 2), (87722, 2), (87723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum304 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum305 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum306 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum304 (mem438 Elkies28.K28Z040.datum304 hm0) ⟨87721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum305 (mem438 Elkies28.K28Z040.datum305 hm1) ⟨87722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum306 (mem438 Elkies28.K28Z040.datum306 hm2) ⟨87723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148292

namespace Row148293
local instance : Fact (Nat.Prime 1129109) := ⟨Elkies28.K28Z040.datum309.prime⟩
noncomputable def split : SplitData 1129109 where
  t0 := Elkies28.K28Z040.datum309.translatedRoot
  t1 := Elkies28.K28Z040.datum310.translatedRoot
  t2 := Elkies28.K28Z040.datum311.translatedRoot
  exponent := Elkies28.K28Z040.datum309.exponent
  root0 := Elkies28.K28Z040.datum309.root
  root1 := Elkies28.K28Z040.datum310.root
  root2 := Elkies28.K28Z040.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87726, by decide⟩ ⟨87727, by decide⟩ ⟨87728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148293) = [(87726, 2), (87727, 2), (87728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum309 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum310 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum311 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum309 (mem438 Elkies28.K28Z040.datum309 hm0) ⟨87726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum310 (mem438 Elkies28.K28Z040.datum310 hm1) ⟨87727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum311 (mem438 Elkies28.K28Z040.datum311 hm2) ⟨87728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148293

namespace Row148294
local instance : Fact (Nat.Prime 1129253) := ⟨Elkies28.K28Z040.datum317.prime⟩
noncomputable def split : SplitData 1129253 where
  t0 := Elkies28.K28Z040.datum317.translatedRoot
  t1 := Elkies28.K28Z040.datum318.translatedRoot
  t2 := Elkies28.K28Z040.datum319.translatedRoot
  exponent := Elkies28.K28Z040.datum317.exponent
  root0 := Elkies28.K28Z040.datum317.root
  root1 := Elkies28.K28Z040.datum318.root
  root2 := Elkies28.K28Z040.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87734, by decide⟩ ⟨87735, by decide⟩ ⟨87736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148294) = [(87734, 2), (87735, 2), (87736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum317 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum318 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum319 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum317 (mem438 Elkies28.K28Z040.datum317 hm0) ⟨87734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum318 (mem438 Elkies28.K28Z040.datum318 hm1) ⟨87735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum319 (mem438 Elkies28.K28Z040.datum319 hm2) ⟨87736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148294

namespace Row148295
local instance : Fact (Nat.Prime 1129283) := ⟨Elkies28.K28Z040.datum320.prime⟩
noncomputable def split : SplitData 1129283 where
  t0 := Elkies28.K28Z040.datum320.translatedRoot
  t1 := Elkies28.K28Z040.datum321.translatedRoot
  t2 := Elkies28.K28Z040.datum322.translatedRoot
  exponent := Elkies28.K28Z040.datum320.exponent
  root0 := Elkies28.K28Z040.datum320.root
  root1 := Elkies28.K28Z040.datum321.root
  root2 := Elkies28.K28Z040.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87737, by decide⟩ ⟨87738, by decide⟩ ⟨87739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148295) = [(87737, 2), (87738, 2), (87739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum320 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum321 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum322 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum320 (mem438 Elkies28.K28Z040.datum320 hm0) ⟨87737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum321 (mem438 Elkies28.K28Z040.datum321 hm1) ⟨87738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum322 (mem438 Elkies28.K28Z040.datum322 hm2) ⟨87739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148295

namespace Row148296
local instance : Fact (Nat.Prime 1129343) := ⟨Elkies28.K28Z040.datum325.prime⟩
noncomputable def split : SplitData 1129343 where
  t0 := Elkies28.K28Z040.datum325.translatedRoot
  t1 := Elkies28.K28Z040.datum326.translatedRoot
  t2 := Elkies28.K28Z040.datum327.translatedRoot
  exponent := Elkies28.K28Z040.datum325.exponent
  root0 := Elkies28.K28Z040.datum325.root
  root1 := Elkies28.K28Z040.datum326.root
  root2 := Elkies28.K28Z040.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87742, by decide⟩ ⟨87743, by decide⟩ ⟨87744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148296) = [(87742, 2), (87743, 2), (87744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum325 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum326 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum327 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum325 (mem438 Elkies28.K28Z040.datum325 hm0) ⟨87742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum326 (mem438 Elkies28.K28Z040.datum326 hm1) ⟨87743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum327 (mem438 Elkies28.K28Z040.datum327 hm2) ⟨87744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148296

namespace Row148297
local instance : Fact (Nat.Prime 1129441) := ⟨Elkies28.K28Z040.datum332.prime⟩
noncomputable def split : SplitData 1129441 where
  t0 := Elkies28.K28Z040.datum332.translatedRoot
  t1 := Elkies28.K28Z040.datum333.translatedRoot
  t2 := Elkies28.K28Z040.datum334.translatedRoot
  exponent := Elkies28.K28Z040.datum332.exponent
  root0 := Elkies28.K28Z040.datum332.root
  root1 := Elkies28.K28Z040.datum333.root
  root2 := Elkies28.K28Z040.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87749, by decide⟩ ⟨87750, by decide⟩ ⟨87751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148297) = [(87749, 2), (87750, 2), (87751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum332 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum333 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum334 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum332 (mem438 Elkies28.K28Z040.datum332 hm0) ⟨87749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum333 (mem438 Elkies28.K28Z040.datum333 hm1) ⟨87750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum334 (mem438 Elkies28.K28Z040.datum334 hm2) ⟨87751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148297

namespace Row148298
local instance : Fact (Nat.Prime 1129571) := ⟨Elkies28.K28Z040.datum341.prime⟩
noncomputable def split : SplitData 1129571 where
  t0 := Elkies28.K28Z040.datum341.translatedRoot
  t1 := Elkies28.K28Z040.datum342.translatedRoot
  t2 := Elkies28.K28Z040.datum343.translatedRoot
  exponent := Elkies28.K28Z040.datum341.exponent
  root0 := Elkies28.K28Z040.datum341.root
  root1 := Elkies28.K28Z040.datum342.root
  root2 := Elkies28.K28Z040.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87758, by decide⟩ ⟨87759, by decide⟩ ⟨87760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148298) = [(87758, 2), (87759, 2), (87760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum341 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum342 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum343 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum341 (mem438 Elkies28.K28Z040.datum341 hm0) ⟨87758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum342 (mem438 Elkies28.K28Z040.datum342 hm1) ⟨87759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum343 (mem438 Elkies28.K28Z040.datum343 hm2) ⟨87760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148298

namespace Row148299
local instance : Fact (Nat.Prime 1129619) := ⟨Elkies28.K28Z040.datum346.prime⟩
noncomputable def split : SplitData 1129619 where
  t0 := Elkies28.K28Z040.datum346.translatedRoot
  t1 := Elkies28.K28Z040.datum347.translatedRoot
  t2 := Elkies28.K28Z040.datum348.translatedRoot
  exponent := Elkies28.K28Z040.datum346.exponent
  root0 := Elkies28.K28Z040.datum346.root
  root1 := Elkies28.K28Z040.datum347.root
  root2 := Elkies28.K28Z040.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87763, by decide⟩ ⟨87764, by decide⟩ ⟨87765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148299) = [(87763, 2), (87764, 2), (87765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum346 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum347 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum348 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum346 (mem438 Elkies28.K28Z040.datum346 hm0) ⟨87763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum347 (mem438 Elkies28.K28Z040.datum347 hm1) ⟨87764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum348 (mem438 Elkies28.K28Z040.datum348 hm2) ⟨87765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148299

namespace Row148300
local instance : Fact (Nat.Prime 1129847) := ⟨Elkies28.K28Z040.datum360.prime⟩
noncomputable def split : SplitData 1129847 where
  t0 := Elkies28.K28Z040.datum360.translatedRoot
  t1 := Elkies28.K28Z040.datum361.translatedRoot
  t2 := Elkies28.K28Z040.datum362.translatedRoot
  exponent := Elkies28.K28Z040.datum360.exponent
  root0 := Elkies28.K28Z040.datum360.root
  root1 := Elkies28.K28Z040.datum361.root
  root2 := Elkies28.K28Z040.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87777, by decide⟩ ⟨87778, by decide⟩ ⟨87779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148300) = [(87777, 2), (87778, 2), (87779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum360 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum361 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum362 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum360 (mem438 Elkies28.K28Z040.datum360 hm0) ⟨87777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum361 (mem438 Elkies28.K28Z040.datum361 hm1) ⟨87778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum362 (mem438 Elkies28.K28Z040.datum362 hm2) ⟨87779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148300

namespace Row148301
local instance : Fact (Nat.Prime 1129859) := ⟨Elkies28.K28Z040.datum364.prime⟩
noncomputable def split : SplitData 1129859 where
  t0 := Elkies28.K28Z040.datum364.translatedRoot
  t1 := Elkies28.K28Z040.datum365.translatedRoot
  t2 := Elkies28.K28Z040.datum366.translatedRoot
  exponent := Elkies28.K28Z040.datum364.exponent
  root0 := Elkies28.K28Z040.datum364.root
  root1 := Elkies28.K28Z040.datum365.root
  root2 := Elkies28.K28Z040.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87781, by decide⟩ ⟨87782, by decide⟩ ⟨87783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148301) = [(87781, 2), (87782, 2), (87783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum364 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum365 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum366 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum364 (mem438 Elkies28.K28Z040.datum364 hm0) ⟨87781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum365 (mem438 Elkies28.K28Z040.datum365 hm1) ⟨87782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum366 (mem438 Elkies28.K28Z040.datum366 hm2) ⟨87783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148301

namespace Row148302
local instance : Fact (Nat.Prime 1129861) := ⟨Elkies28.K28Z040.datum367.prime⟩
noncomputable def split : SplitData 1129861 where
  t0 := Elkies28.K28Z040.datum367.translatedRoot
  t1 := Elkies28.K28Z040.datum368.translatedRoot
  t2 := Elkies28.K28Z040.datum369.translatedRoot
  exponent := Elkies28.K28Z040.datum367.exponent
  root0 := Elkies28.K28Z040.datum367.root
  root1 := Elkies28.K28Z040.datum368.root
  root2 := Elkies28.K28Z040.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87784, by decide⟩ ⟨87785, by decide⟩ ⟨87786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148302) = [(87784, 2), (87785, 2), (87786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum367 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum368 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum369 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum367 (mem438 Elkies28.K28Z040.datum367 hm0) ⟨87784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum368 (mem438 Elkies28.K28Z040.datum368 hm1) ⟨87785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum369 (mem438 Elkies28.K28Z040.datum369 hm2) ⟨87786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148302

namespace Row148303
local instance : Fact (Nat.Prime 1129957) := ⟨Elkies28.K28Z040.datum372.prime⟩
noncomputable def split : SplitData 1129957 where
  t0 := Elkies28.K28Z040.datum372.translatedRoot
  t1 := Elkies28.K28Z040.datum373.translatedRoot
  t2 := Elkies28.K28Z040.datum374.translatedRoot
  exponent := Elkies28.K28Z040.datum372.exponent
  root0 := Elkies28.K28Z040.datum372.root
  root1 := Elkies28.K28Z040.datum373.root
  root2 := Elkies28.K28Z040.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87789, by decide⟩ ⟨87790, by decide⟩ ⟨87791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148303) = [(87789, 2), (87790, 2), (87791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum372 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum373 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum374 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum372 (mem438 Elkies28.K28Z040.datum372 hm0) ⟨87789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum373 (mem438 Elkies28.K28Z040.datum373 hm1) ⟨87790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum374 (mem438 Elkies28.K28Z040.datum374 hm2) ⟨87791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148303

namespace Row148304
local instance : Fact (Nat.Prime 1130099) := ⟨Elkies28.K28Z040.datum382.prime⟩
noncomputable def split : SplitData 1130099 where
  t0 := Elkies28.K28Z040.datum382.translatedRoot
  t1 := Elkies28.K28Z040.datum383.translatedRoot
  t2 := Elkies28.K28Z040.datum384.translatedRoot
  exponent := Elkies28.K28Z040.datum382.exponent
  root0 := Elkies28.K28Z040.datum382.root
  root1 := Elkies28.K28Z040.datum383.root
  root2 := Elkies28.K28Z040.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87799, by decide⟩ ⟨87800, by decide⟩ ⟨87801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148304) = [(87799, 2), (87800, 2), (87801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum382 ∈ Elkies28.K28C438.rawData := by simp [Elkies28.K28C438.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum383 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum384 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum382 (mem438 Elkies28.K28Z040.datum382 hm0) ⟨87799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum383 (mem439 Elkies28.K28Z040.datum383 hm1) ⟨87800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum384 (mem439 Elkies28.K28Z040.datum384 hm2) ⟨87801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148304

namespace Row148305
local instance : Fact (Nat.Prime 1130131) := ⟨Elkies28.K28Z040.datum386.prime⟩
noncomputable def split : SplitData 1130131 where
  t0 := Elkies28.K28Z040.datum386.translatedRoot
  t1 := Elkies28.K28Z040.datum387.translatedRoot
  t2 := Elkies28.K28Z040.datum388.translatedRoot
  exponent := Elkies28.K28Z040.datum386.exponent
  root0 := Elkies28.K28Z040.datum386.root
  root1 := Elkies28.K28Z040.datum387.root
  root2 := Elkies28.K28Z040.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87803, by decide⟩ ⟨87804, by decide⟩ ⟨87805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148305) = [(87803, 2), (87804, 2), (87805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum386 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum387 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum388 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum386 (mem439 Elkies28.K28Z040.datum386 hm0) ⟨87803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum387 (mem439 Elkies28.K28Z040.datum387 hm1) ⟨87804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum388 (mem439 Elkies28.K28Z040.datum388 hm2) ⟨87805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148305

namespace Row148306
local instance : Fact (Nat.Prime 1130251) := ⟨Elkies28.K28Z040.datum389.prime⟩
noncomputable def split : SplitData 1130251 where
  t0 := Elkies28.K28Z040.datum389.translatedRoot
  t1 := Elkies28.K28Z040.datum390.translatedRoot
  t2 := Elkies28.K28Z040.datum391.translatedRoot
  exponent := Elkies28.K28Z040.datum389.exponent
  root0 := Elkies28.K28Z040.datum389.root
  root1 := Elkies28.K28Z040.datum390.root
  root2 := Elkies28.K28Z040.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87806, by decide⟩ ⟨87807, by decide⟩ ⟨87808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148306) = [(87806, 2), (87807, 2), (87808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum389 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum390 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum391 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum389 (mem439 Elkies28.K28Z040.datum389 hm0) ⟨87806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum390 (mem439 Elkies28.K28Z040.datum390 hm1) ⟨87807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum391 (mem439 Elkies28.K28Z040.datum391 hm2) ⟨87808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148306

namespace Row148307
local instance : Fact (Nat.Prime 1130431) := ⟨Elkies28.K28Z040.datum400.prime⟩
noncomputable def split : SplitData 1130431 where
  t0 := Elkies28.K28Z040.datum400.translatedRoot
  t1 := Elkies28.K28Z040.datum401.translatedRoot
  t2 := Elkies28.K28Z040.datum402.translatedRoot
  exponent := Elkies28.K28Z040.datum400.exponent
  root0 := Elkies28.K28Z040.datum400.root
  root1 := Elkies28.K28Z040.datum401.root
  root2 := Elkies28.K28Z040.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87817, by decide⟩ ⟨87818, by decide⟩ ⟨87819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148307) = [(87817, 2), (87818, 2), (87819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum400 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum401 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum402 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum400 (mem439 Elkies28.K28Z040.datum400 hm0) ⟨87817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum401 (mem439 Elkies28.K28Z040.datum401 hm1) ⟨87818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum402 (mem439 Elkies28.K28Z040.datum402 hm2) ⟨87819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148307

namespace Row148308
local instance : Fact (Nat.Prime 1130497) := ⟨Elkies28.K28Z040.datum403.prime⟩
noncomputable def split : SplitData 1130497 where
  t0 := Elkies28.K28Z040.datum403.translatedRoot
  t1 := Elkies28.K28Z040.datum404.translatedRoot
  t2 := Elkies28.K28Z040.datum405.translatedRoot
  exponent := Elkies28.K28Z040.datum403.exponent
  root0 := Elkies28.K28Z040.datum403.root
  root1 := Elkies28.K28Z040.datum404.root
  root2 := Elkies28.K28Z040.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87820, by decide⟩ ⟨87821, by decide⟩ ⟨87822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148308) = [(87820, 2), (87821, 2), (87822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum403 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum404 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum405 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum403 (mem439 Elkies28.K28Z040.datum403 hm0) ⟨87820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum404 (mem439 Elkies28.K28Z040.datum404 hm1) ⟨87821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum405 (mem439 Elkies28.K28Z040.datum405 hm2) ⟨87822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148308

namespace Row148309
local instance : Fact (Nat.Prime 1130621) := ⟨Elkies28.K28Z040.datum410.prime⟩
noncomputable def split : SplitData 1130621 where
  t0 := Elkies28.K28Z040.datum410.translatedRoot
  t1 := Elkies28.K28Z040.datum411.translatedRoot
  t2 := Elkies28.K28Z040.datum412.translatedRoot
  exponent := Elkies28.K28Z040.datum410.exponent
  root0 := Elkies28.K28Z040.datum410.root
  root1 := Elkies28.K28Z040.datum411.root
  root2 := Elkies28.K28Z040.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87827, by decide⟩ ⟨87828, by decide⟩ ⟨87829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148309) = [(87827, 2), (87828, 2), (87829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum410 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum411 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum412 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum410 (mem439 Elkies28.K28Z040.datum410 hm0) ⟨87827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum411 (mem439 Elkies28.K28Z040.datum411 hm1) ⟨87828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum412 (mem439 Elkies28.K28Z040.datum412 hm2) ⟨87829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148309

namespace Row148310
local instance : Fact (Nat.Prime 1130639) := ⟨Elkies28.K28Z040.datum415.prime⟩
noncomputable def split : SplitData 1130639 where
  t0 := Elkies28.K28Z040.datum415.translatedRoot
  t1 := Elkies28.K28Z040.datum416.translatedRoot
  t2 := Elkies28.K28Z040.datum417.translatedRoot
  exponent := Elkies28.K28Z040.datum415.exponent
  root0 := Elkies28.K28Z040.datum415.root
  root1 := Elkies28.K28Z040.datum416.root
  root2 := Elkies28.K28Z040.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87832, by decide⟩ ⟨87833, by decide⟩ ⟨87834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148310) = [(87832, 2), (87833, 2), (87834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum415 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum416 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum417 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum415 (mem439 Elkies28.K28Z040.datum415 hm0) ⟨87832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum416 (mem439 Elkies28.K28Z040.datum416 hm1) ⟨87833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum417 (mem439 Elkies28.K28Z040.datum417 hm2) ⟨87834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148310

namespace Row148311
local instance : Fact (Nat.Prime 1130641) := ⟨Elkies28.K28Z040.datum418.prime⟩
noncomputable def split : SplitData 1130641 where
  t0 := Elkies28.K28Z040.datum418.translatedRoot
  t1 := Elkies28.K28Z040.datum419.translatedRoot
  t2 := Elkies28.K28Z040.datum420.translatedRoot
  exponent := Elkies28.K28Z040.datum418.exponent
  root0 := Elkies28.K28Z040.datum418.root
  root1 := Elkies28.K28Z040.datum419.root
  root2 := Elkies28.K28Z040.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87835, by decide⟩ ⟨87836, by decide⟩ ⟨87837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148311) = [(87835, 2), (87836, 2), (87837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum418 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum419 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum420 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum418 (mem439 Elkies28.K28Z040.datum418 hm0) ⟨87835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum419 (mem439 Elkies28.K28Z040.datum419 hm1) ⟨87836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum420 (mem439 Elkies28.K28Z040.datum420 hm2) ⟨87837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148311

namespace Row148312
local instance : Fact (Nat.Prime 1130693) := ⟨Elkies28.K28Z040.datum422.prime⟩
noncomputable def split : SplitData 1130693 where
  t0 := Elkies28.K28Z040.datum422.translatedRoot
  t1 := Elkies28.K28Z040.datum423.translatedRoot
  t2 := Elkies28.K28Z040.datum424.translatedRoot
  exponent := Elkies28.K28Z040.datum422.exponent
  root0 := Elkies28.K28Z040.datum422.root
  root1 := Elkies28.K28Z040.datum423.root
  root2 := Elkies28.K28Z040.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87839, by decide⟩ ⟨87840, by decide⟩ ⟨87841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148312) = [(87839, 2), (87840, 2), (87841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum422 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum423 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum424 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum422 (mem439 Elkies28.K28Z040.datum422 hm0) ⟨87839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum423 (mem439 Elkies28.K28Z040.datum423 hm1) ⟨87840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum424 (mem439 Elkies28.K28Z040.datum424 hm2) ⟨87841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148312

namespace Row148313
local instance : Fact (Nat.Prime 1130699) := ⟨Elkies28.K28Z040.datum425.prime⟩
noncomputable def split : SplitData 1130699 where
  t0 := Elkies28.K28Z040.datum425.translatedRoot
  t1 := Elkies28.K28Z040.datum426.translatedRoot
  t2 := Elkies28.K28Z040.datum427.translatedRoot
  exponent := Elkies28.K28Z040.datum425.exponent
  root0 := Elkies28.K28Z040.datum425.root
  root1 := Elkies28.K28Z040.datum426.root
  root2 := Elkies28.K28Z040.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87842, by decide⟩ ⟨87843, by decide⟩ ⟨87844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148313) = [(87842, 2), (87843, 2), (87844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum425 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum426 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum427 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum425 (mem439 Elkies28.K28Z040.datum425 hm0) ⟨87842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum426 (mem439 Elkies28.K28Z040.datum426 hm1) ⟨87843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum427 (mem439 Elkies28.K28Z040.datum427 hm2) ⟨87844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148313

namespace Row148314
local instance : Fact (Nat.Prime 1130807) := ⟨Elkies28.K28Z040.datum432.prime⟩
noncomputable def split : SplitData 1130807 where
  t0 := Elkies28.K28Z040.datum432.translatedRoot
  t1 := Elkies28.K28Z040.datum433.translatedRoot
  t2 := Elkies28.K28Z040.datum434.translatedRoot
  exponent := Elkies28.K28Z040.datum432.exponent
  root0 := Elkies28.K28Z040.datum432.root
  root1 := Elkies28.K28Z040.datum433.root
  root2 := Elkies28.K28Z040.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87849, by decide⟩ ⟨87850, by decide⟩ ⟨87851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148314) = [(87849, 2), (87850, 2), (87851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum432 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum433 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum434 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum432 (mem439 Elkies28.K28Z040.datum432 hm0) ⟨87849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum433 (mem439 Elkies28.K28Z040.datum433 hm1) ⟨87850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum434 (mem439 Elkies28.K28Z040.datum434 hm2) ⟨87851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148314

namespace Row148315
local instance : Fact (Nat.Prime 1130809) := ⟨Elkies28.K28Z040.datum435.prime⟩
noncomputable def split : SplitData 1130809 where
  t0 := Elkies28.K28Z040.datum435.translatedRoot
  t1 := Elkies28.K28Z040.datum436.translatedRoot
  t2 := Elkies28.K28Z040.datum437.translatedRoot
  exponent := Elkies28.K28Z040.datum435.exponent
  root0 := Elkies28.K28Z040.datum435.root
  root1 := Elkies28.K28Z040.datum436.root
  root2 := Elkies28.K28Z040.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87852, by decide⟩ ⟨87853, by decide⟩ ⟨87854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148315) = [(87852, 2), (87853, 2), (87854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum435 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum436 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum437 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum435 (mem439 Elkies28.K28Z040.datum435 hm0) ⟨87852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum436 (mem439 Elkies28.K28Z040.datum436 hm1) ⟨87853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum437 (mem439 Elkies28.K28Z040.datum437 hm2) ⟨87854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148315

namespace Row148316
local instance : Fact (Nat.Prime 1130929) := ⟨Elkies28.K28Z040.datum442.prime⟩
noncomputable def split : SplitData 1130929 where
  t0 := Elkies28.K28Z040.datum442.translatedRoot
  t1 := Elkies28.K28Z040.datum443.translatedRoot
  t2 := Elkies28.K28Z040.datum444.translatedRoot
  exponent := Elkies28.K28Z040.datum442.exponent
  root0 := Elkies28.K28Z040.datum442.root
  root1 := Elkies28.K28Z040.datum443.root
  root2 := Elkies28.K28Z040.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87859, by decide⟩ ⟨87860, by decide⟩ ⟨87861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148316) = [(87859, 2), (87860, 2), (87861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum442 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum443 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum444 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum442 (mem439 Elkies28.K28Z040.datum442 hm0) ⟨87859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum443 (mem439 Elkies28.K28Z040.datum443 hm1) ⟨87860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum444 (mem439 Elkies28.K28Z040.datum444 hm2) ⟨87861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148316

namespace Row148317
local instance : Fact (Nat.Prime 1130981) := ⟨Elkies28.K28Z040.datum447.prime⟩
noncomputable def split : SplitData 1130981 where
  t0 := Elkies28.K28Z040.datum447.translatedRoot
  t1 := Elkies28.K28Z040.datum448.translatedRoot
  t2 := Elkies28.K28Z040.datum449.translatedRoot
  exponent := Elkies28.K28Z040.datum447.exponent
  root0 := Elkies28.K28Z040.datum447.root
  root1 := Elkies28.K28Z040.datum448.root
  root2 := Elkies28.K28Z040.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87864, by decide⟩ ⟨87865, by decide⟩ ⟨87866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148317) = [(87864, 2), (87865, 2), (87866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum447 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum448 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum449 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum447 (mem439 Elkies28.K28Z040.datum447 hm0) ⟨87864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum448 (mem439 Elkies28.K28Z040.datum448 hm1) ⟨87865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum449 (mem439 Elkies28.K28Z040.datum449 hm2) ⟨87866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148317

namespace Row148318
local instance : Fact (Nat.Prime 1131181) := ⟨Elkies28.K28Z040.datum456.prime⟩
noncomputable def split : SplitData 1131181 where
  t0 := Elkies28.K28Z040.datum456.translatedRoot
  t1 := Elkies28.K28Z040.datum457.translatedRoot
  t2 := Elkies28.K28Z040.datum458.translatedRoot
  exponent := Elkies28.K28Z040.datum456.exponent
  root0 := Elkies28.K28Z040.datum456.root
  root1 := Elkies28.K28Z040.datum457.root
  root2 := Elkies28.K28Z040.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87873, by decide⟩ ⟨87874, by decide⟩ ⟨87875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148318) = [(87873, 2), (87874, 2), (87875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum456 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum457 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum458 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum456 (mem439 Elkies28.K28Z040.datum456 hm0) ⟨87873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum457 (mem439 Elkies28.K28Z040.datum457 hm1) ⟨87874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum458 (mem439 Elkies28.K28Z040.datum458 hm2) ⟨87875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148318

namespace Row148319
local instance : Fact (Nat.Prime 1131253) := ⟨Elkies28.K28Z040.datum460.prime⟩
noncomputable def split : SplitData 1131253 where
  t0 := Elkies28.K28Z040.datum460.translatedRoot
  t1 := Elkies28.K28Z040.datum461.translatedRoot
  t2 := Elkies28.K28Z040.datum462.translatedRoot
  exponent := Elkies28.K28Z040.datum460.exponent
  root0 := Elkies28.K28Z040.datum460.root
  root1 := Elkies28.K28Z040.datum461.root
  root2 := Elkies28.K28Z040.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87877, by decide⟩ ⟨87878, by decide⟩ ⟨87879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148319) = [(87877, 2), (87878, 2), (87879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum460 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum461 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum462 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum460 (mem439 Elkies28.K28Z040.datum460 hm0) ⟨87877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum461 (mem439 Elkies28.K28Z040.datum461 hm1) ⟨87878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum462 (mem439 Elkies28.K28Z040.datum462 hm2) ⟨87879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148319

namespace Row148320
local instance : Fact (Nat.Prime 1131259) := ⟨Elkies28.K28Z040.datum463.prime⟩
noncomputable def split : SplitData 1131259 where
  t0 := Elkies28.K28Z040.datum463.translatedRoot
  t1 := Elkies28.K28Z040.datum464.translatedRoot
  t2 := Elkies28.K28Z040.datum465.translatedRoot
  exponent := Elkies28.K28Z040.datum463.exponent
  root0 := Elkies28.K28Z040.datum463.root
  root1 := Elkies28.K28Z040.datum464.root
  root2 := Elkies28.K28Z040.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87880, by decide⟩ ⟨87881, by decide⟩ ⟨87882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148320) = [(87880, 2), (87881, 2), (87882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum463 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum464 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum465 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum463 (mem439 Elkies28.K28Z040.datum463 hm0) ⟨87880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum464 (mem439 Elkies28.K28Z040.datum464 hm1) ⟨87881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum465 (mem439 Elkies28.K28Z040.datum465 hm2) ⟨87882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148320

namespace Row148321
local instance : Fact (Nat.Prime 1131307) := ⟨Elkies28.K28Z040.datum467.prime⟩
noncomputable def split : SplitData 1131307 where
  t0 := Elkies28.K28Z040.datum467.translatedRoot
  t1 := Elkies28.K28Z040.datum468.translatedRoot
  t2 := Elkies28.K28Z040.datum469.translatedRoot
  exponent := Elkies28.K28Z040.datum467.exponent
  root0 := Elkies28.K28Z040.datum467.root
  root1 := Elkies28.K28Z040.datum468.root
  root2 := Elkies28.K28Z040.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87884, by decide⟩ ⟨87885, by decide⟩ ⟨87886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148321) = [(87884, 2), (87885, 2), (87886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum467 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum468 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum469 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum467 (mem439 Elkies28.K28Z040.datum467 hm0) ⟨87884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum468 (mem439 Elkies28.K28Z040.datum468 hm1) ⟨87885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum469 (mem439 Elkies28.K28Z040.datum469 hm2) ⟨87886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148321

namespace Row148322
local instance : Fact (Nat.Prime 1131329) := ⟨Elkies28.K28Z040.datum470.prime⟩
noncomputable def split : SplitData 1131329 where
  t0 := Elkies28.K28Z040.datum470.translatedRoot
  t1 := Elkies28.K28Z040.datum471.translatedRoot
  t2 := Elkies28.K28Z040.datum472.translatedRoot
  exponent := Elkies28.K28Z040.datum470.exponent
  root0 := Elkies28.K28Z040.datum470.root
  root1 := Elkies28.K28Z040.datum471.root
  root2 := Elkies28.K28Z040.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87887, by decide⟩ ⟨87888, by decide⟩ ⟨87889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148322) = [(87887, 2), (87888, 2), (87889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum470 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum471 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum472 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum470 (mem439 Elkies28.K28Z040.datum470 hm0) ⟨87887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum471 (mem439 Elkies28.K28Z040.datum471 hm1) ⟨87888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum472 (mem439 Elkies28.K28Z040.datum472 hm2) ⟨87889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148322

namespace Row148323
local instance : Fact (Nat.Prime 1131437) := ⟨Elkies28.K28Z040.datum479.prime⟩
noncomputable def split : SplitData 1131437 where
  t0 := Elkies28.K28Z040.datum479.translatedRoot
  t1 := Elkies28.K28Z040.datum480.translatedRoot
  t2 := Elkies28.K28Z040.datum481.translatedRoot
  exponent := Elkies28.K28Z040.datum479.exponent
  root0 := Elkies28.K28Z040.datum479.root
  root1 := Elkies28.K28Z040.datum480.root
  root2 := Elkies28.K28Z040.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87896, by decide⟩ ⟨87897, by decide⟩ ⟨87898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148323) = [(87896, 2), (87897, 2), (87898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum479 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum480 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum481 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum479 (mem439 Elkies28.K28Z040.datum479 hm0) ⟨87896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum480 (mem439 Elkies28.K28Z040.datum480 hm1) ⟨87897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum481 (mem439 Elkies28.K28Z040.datum481 hm2) ⟨87898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148323

namespace Row148324
local instance : Fact (Nat.Prime 1131881) := ⟨Elkies28.K28Z040.datum501.prime⟩
noncomputable def split : SplitData 1131881 where
  t0 := Elkies28.K28Z040.datum501.translatedRoot
  t1 := Elkies28.K28Z040.datum502.translatedRoot
  t2 := Elkies28.K28Z040.datum503.translatedRoot
  exponent := Elkies28.K28Z040.datum501.exponent
  root0 := Elkies28.K28Z040.datum501.root
  root1 := Elkies28.K28Z040.datum502.root
  root2 := Elkies28.K28Z040.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87918, by decide⟩ ⟨87919, by decide⟩ ⟨87920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148324) = [(87918, 2), (87919, 2), (87920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum501 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum502 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum503 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum501 (mem439 Elkies28.K28Z040.datum501 hm0) ⟨87918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum502 (mem439 Elkies28.K28Z040.datum502 hm1) ⟨87919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum503 (mem439 Elkies28.K28Z040.datum503 hm2) ⟨87920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148324

namespace Row148325
local instance : Fact (Nat.Prime 1131913) := ⟨Elkies28.K28Z040.datum505.prime⟩
noncomputable def split : SplitData 1131913 where
  t0 := Elkies28.K28Z040.datum505.translatedRoot
  t1 := Elkies28.K28Z040.datum506.translatedRoot
  t2 := Elkies28.K28Z040.datum507.translatedRoot
  exponent := Elkies28.K28Z040.datum505.exponent
  root0 := Elkies28.K28Z040.datum505.root
  root1 := Elkies28.K28Z040.datum506.root
  root2 := Elkies28.K28Z040.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87922, by decide⟩ ⟨87923, by decide⟩ ⟨87924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148325) = [(87922, 2), (87923, 2), (87924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum505 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum506 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum507 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum505 (mem439 Elkies28.K28Z040.datum505 hm0) ⟨87922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum506 (mem439 Elkies28.K28Z040.datum506 hm1) ⟨87923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum507 (mem439 Elkies28.K28Z040.datum507 hm2) ⟨87924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148325

namespace Row148326
local instance : Fact (Nat.Prime 1131917) := ⟨Elkies28.K28Z040.datum508.prime⟩
noncomputable def split : SplitData 1131917 where
  t0 := Elkies28.K28Z040.datum508.translatedRoot
  t1 := Elkies28.K28Z040.datum509.translatedRoot
  t2 := Elkies28.K28Z040.datum510.translatedRoot
  exponent := Elkies28.K28Z040.datum508.exponent
  root0 := Elkies28.K28Z040.datum508.root
  root1 := Elkies28.K28Z040.datum509.root
  root2 := Elkies28.K28Z040.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87925, by decide⟩ ⟨87926, by decide⟩ ⟨87927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148326) = [(87925, 2), (87926, 2), (87927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum508 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum509 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum510 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum508 (mem439 Elkies28.K28Z040.datum508 hm0) ⟨87925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum509 (mem439 Elkies28.K28Z040.datum509 hm1) ⟨87926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum510 (mem439 Elkies28.K28Z040.datum510 hm2) ⟨87927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148326

namespace Row148327
local instance : Fact (Nat.Prime 1131959) := ⟨Elkies28.K28Z040.datum512.prime⟩
noncomputable def split : SplitData 1131959 where
  t0 := Elkies28.K28Z040.datum512.translatedRoot
  t1 := Elkies28.K28Z040.datum513.translatedRoot
  t2 := Elkies28.K28Z040.datum514.translatedRoot
  exponent := Elkies28.K28Z040.datum512.exponent
  root0 := Elkies28.K28Z040.datum512.root
  root1 := Elkies28.K28Z040.datum513.root
  root2 := Elkies28.K28Z040.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87929, by decide⟩ ⟨87930, by decide⟩ ⟨87931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148327) = [(87929, 2), (87930, 2), (87931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum512 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum513 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum514 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum512 (mem439 Elkies28.K28Z040.datum512 hm0) ⟨87929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum513 (mem439 Elkies28.K28Z040.datum513 hm1) ⟨87930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum514 (mem439 Elkies28.K28Z040.datum514 hm2) ⟨87931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148327

namespace Row148328
local instance : Fact (Nat.Prime 1132091) := ⟨Elkies28.K28Z040.datum520.prime⟩
noncomputable def split : SplitData 1132091 where
  t0 := Elkies28.K28Z040.datum520.translatedRoot
  t1 := Elkies28.K28Z040.datum521.translatedRoot
  t2 := Elkies28.K28Z040.datum522.translatedRoot
  exponent := Elkies28.K28Z040.datum520.exponent
  root0 := Elkies28.K28Z040.datum520.root
  root1 := Elkies28.K28Z040.datum521.root
  root2 := Elkies28.K28Z040.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87937, by decide⟩ ⟨87938, by decide⟩ ⟨87939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148328) = [(87937, 2), (87938, 2), (87939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum520 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum521 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum522 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum520 (mem439 Elkies28.K28Z040.datum520 hm0) ⟨87937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum521 (mem439 Elkies28.K28Z040.datum521 hm1) ⟨87938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum522 (mem439 Elkies28.K28Z040.datum522 hm2) ⟨87939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148328

namespace Row148329
local instance : Fact (Nat.Prime 1132123) := ⟨Elkies28.K28Z040.datum523.prime⟩
noncomputable def split : SplitData 1132123 where
  t0 := Elkies28.K28Z040.datum523.translatedRoot
  t1 := Elkies28.K28Z040.datum524.translatedRoot
  t2 := Elkies28.K28Z040.datum525.translatedRoot
  exponent := Elkies28.K28Z040.datum523.exponent
  root0 := Elkies28.K28Z040.datum523.root
  root1 := Elkies28.K28Z040.datum524.root
  root2 := Elkies28.K28Z040.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87940, by decide⟩ ⟨87941, by decide⟩ ⟨87942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148329) = [(87940, 2), (87941, 2), (87942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum523 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum524 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum525 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum523 (mem439 Elkies28.K28Z040.datum523 hm0) ⟨87940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum524 (mem439 Elkies28.K28Z040.datum524 hm1) ⟨87941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum525 (mem439 Elkies28.K28Z040.datum525 hm2) ⟨87942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148329

namespace Row148330
local instance : Fact (Nat.Prime 1132259) := ⟨Elkies28.K28Z040.datum528.prime⟩
noncomputable def split : SplitData 1132259 where
  t0 := Elkies28.K28Z040.datum528.translatedRoot
  t1 := Elkies28.K28Z040.datum529.translatedRoot
  t2 := Elkies28.K28Z040.datum530.translatedRoot
  exponent := Elkies28.K28Z040.datum528.exponent
  root0 := Elkies28.K28Z040.datum528.root
  root1 := Elkies28.K28Z040.datum529.root
  root2 := Elkies28.K28Z040.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87945, by decide⟩ ⟨87946, by decide⟩ ⟨87947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148330) = [(87945, 2), (87946, 2), (87947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum528 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum529 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum530 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum528 (mem439 Elkies28.K28Z040.datum528 hm0) ⟨87945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum529 (mem439 Elkies28.K28Z040.datum529 hm1) ⟨87946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum530 (mem439 Elkies28.K28Z040.datum530 hm2) ⟨87947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148330

namespace Row148331
local instance : Fact (Nat.Prime 1132409) := ⟨Elkies28.K28Z040.datum536.prime⟩
noncomputable def split : SplitData 1132409 where
  t0 := Elkies28.K28Z040.datum536.translatedRoot
  t1 := Elkies28.K28Z040.datum537.translatedRoot
  t2 := Elkies28.K28Z040.datum538.translatedRoot
  exponent := Elkies28.K28Z040.datum536.exponent
  root0 := Elkies28.K28Z040.datum536.root
  root1 := Elkies28.K28Z040.datum537.root
  root2 := Elkies28.K28Z040.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87953, by decide⟩ ⟨87954, by decide⟩ ⟨87955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148331) = [(87953, 2), (87954, 2), (87955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum536 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum537 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum538 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum536 (mem439 Elkies28.K28Z040.datum536 hm0) ⟨87953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum537 (mem439 Elkies28.K28Z040.datum537 hm1) ⟨87954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum538 (mem439 Elkies28.K28Z040.datum538 hm2) ⟨87955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148331

namespace Row148332
local instance : Fact (Nat.Prime 1132477) := ⟨Elkies28.K28Z040.datum542.prime⟩
noncomputable def split : SplitData 1132477 where
  t0 := Elkies28.K28Z040.datum542.translatedRoot
  t1 := Elkies28.K28Z040.datum543.translatedRoot
  t2 := Elkies28.K28Z040.datum544.translatedRoot
  exponent := Elkies28.K28Z040.datum542.exponent
  root0 := Elkies28.K28Z040.datum542.root
  root1 := Elkies28.K28Z040.datum543.root
  root2 := Elkies28.K28Z040.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87959, by decide⟩ ⟨87960, by decide⟩ ⟨87961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148332) = [(87959, 2), (87960, 2), (87961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum542 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum543 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum544 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum542 (mem439 Elkies28.K28Z040.datum542 hm0) ⟨87959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum543 (mem439 Elkies28.K28Z040.datum543 hm1) ⟨87960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum544 (mem439 Elkies28.K28Z040.datum544 hm2) ⟨87961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148332

namespace Row148333
local instance : Fact (Nat.Prime 1132519) := ⟨Elkies28.K28Z040.datum547.prime⟩
noncomputable def split : SplitData 1132519 where
  t0 := Elkies28.K28Z040.datum547.translatedRoot
  t1 := Elkies28.K28Z040.datum548.translatedRoot
  t2 := Elkies28.K28Z040.datum549.translatedRoot
  exponent := Elkies28.K28Z040.datum547.exponent
  root0 := Elkies28.K28Z040.datum547.root
  root1 := Elkies28.K28Z040.datum548.root
  root2 := Elkies28.K28Z040.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87964, by decide⟩ ⟨87965, by decide⟩ ⟨87966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148333) = [(87964, 2), (87965, 2), (87966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum547 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum548 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum549 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum547 (mem439 Elkies28.K28Z040.datum547 hm0) ⟨87964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum548 (mem439 Elkies28.K28Z040.datum548 hm1) ⟨87965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum549 (mem439 Elkies28.K28Z040.datum549 hm2) ⟨87966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148333

namespace Row148334
local instance : Fact (Nat.Prime 1132541) := ⟨Elkies28.K28Z040.datum550.prime⟩
noncomputable def split : SplitData 1132541 where
  t0 := Elkies28.K28Z040.datum550.translatedRoot
  t1 := Elkies28.K28Z040.datum551.translatedRoot
  t2 := Elkies28.K28Z040.datum552.translatedRoot
  exponent := Elkies28.K28Z040.datum550.exponent
  root0 := Elkies28.K28Z040.datum550.root
  root1 := Elkies28.K28Z040.datum551.root
  root2 := Elkies28.K28Z040.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87967, by decide⟩ ⟨87968, by decide⟩ ⟨87969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148334) = [(87967, 2), (87968, 2), (87969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum550 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum551 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum552 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum550 (mem439 Elkies28.K28Z040.datum550 hm0) ⟨87967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum551 (mem439 Elkies28.K28Z040.datum551 hm1) ⟨87968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum552 (mem439 Elkies28.K28Z040.datum552 hm2) ⟨87969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148334

namespace Row148335
local instance : Fact (Nat.Prime 1132627) := ⟨Elkies28.K28Z040.datum557.prime⟩
noncomputable def split : SplitData 1132627 where
  t0 := Elkies28.K28Z040.datum557.translatedRoot
  t1 := Elkies28.K28Z040.datum558.translatedRoot
  t2 := Elkies28.K28Z040.datum559.translatedRoot
  exponent := Elkies28.K28Z040.datum557.exponent
  root0 := Elkies28.K28Z040.datum557.root
  root1 := Elkies28.K28Z040.datum558.root
  root2 := Elkies28.K28Z040.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87974, by decide⟩ ⟨87975, by decide⟩ ⟨87976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148335) = [(87974, 2), (87975, 2), (87976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum557 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum558 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum559 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum557 (mem439 Elkies28.K28Z040.datum557 hm0) ⟨87974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum558 (mem439 Elkies28.K28Z040.datum558 hm1) ⟨87975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum559 (mem439 Elkies28.K28Z040.datum559 hm2) ⟨87976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148335

namespace Row148336
local instance : Fact (Nat.Prime 1132673) := ⟨Elkies28.K28Z040.datum562.prime⟩
noncomputable def split : SplitData 1132673 where
  t0 := Elkies28.K28Z040.datum562.translatedRoot
  t1 := Elkies28.K28Z040.datum563.translatedRoot
  t2 := Elkies28.K28Z040.datum564.translatedRoot
  exponent := Elkies28.K28Z040.datum562.exponent
  root0 := Elkies28.K28Z040.datum562.root
  root1 := Elkies28.K28Z040.datum563.root
  root2 := Elkies28.K28Z040.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87979, by decide⟩ ⟨87980, by decide⟩ ⟨87981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148336) = [(87979, 2), (87980, 2), (87981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum562 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum563 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum564 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum562 (mem439 Elkies28.K28Z040.datum562 hm0) ⟨87979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum563 (mem439 Elkies28.K28Z040.datum563 hm1) ⟨87980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum564 (mem439 Elkies28.K28Z040.datum564 hm2) ⟨87981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148336

namespace Row148337
local instance : Fact (Nat.Prime 1132679) := ⟨Elkies28.K28Z040.datum565.prime⟩
noncomputable def split : SplitData 1132679 where
  t0 := Elkies28.K28Z040.datum565.translatedRoot
  t1 := Elkies28.K28Z040.datum566.translatedRoot
  t2 := Elkies28.K28Z040.datum567.translatedRoot
  exponent := Elkies28.K28Z040.datum565.exponent
  root0 := Elkies28.K28Z040.datum565.root
  root1 := Elkies28.K28Z040.datum566.root
  root2 := Elkies28.K28Z040.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87982, by decide⟩ ⟨87983, by decide⟩ ⟨87984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148337) = [(87982, 2), (87983, 2), (87984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum565 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum566 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum567 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum565 (mem439 Elkies28.K28Z040.datum565 hm0) ⟨87982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum566 (mem439 Elkies28.K28Z040.datum566 hm1) ⟨87983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum567 (mem439 Elkies28.K28Z040.datum567 hm2) ⟨87984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148337

namespace Row148338
local instance : Fact (Nat.Prime 1132753) := ⟨Elkies28.K28Z040.datum570.prime⟩
noncomputable def split : SplitData 1132753 where
  t0 := Elkies28.K28Z040.datum570.translatedRoot
  t1 := Elkies28.K28Z040.datum571.translatedRoot
  t2 := Elkies28.K28Z040.datum572.translatedRoot
  exponent := Elkies28.K28Z040.datum570.exponent
  root0 := Elkies28.K28Z040.datum570.root
  root1 := Elkies28.K28Z040.datum571.root
  root2 := Elkies28.K28Z040.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87987, by decide⟩ ⟨87988, by decide⟩ ⟨87989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148338) = [(87987, 2), (87988, 2), (87989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum570 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum571 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum572 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum570 (mem439 Elkies28.K28Z040.datum570 hm0) ⟨87987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum571 (mem439 Elkies28.K28Z040.datum571 hm1) ⟨87988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum572 (mem439 Elkies28.K28Z040.datum572 hm2) ⟨87989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148338

namespace Row148339
local instance : Fact (Nat.Prime 1132787) := ⟨Elkies28.K28Z040.datum573.prime⟩
noncomputable def split : SplitData 1132787 where
  t0 := Elkies28.K28Z040.datum573.translatedRoot
  t1 := Elkies28.K28Z040.datum574.translatedRoot
  t2 := Elkies28.K28Z040.datum575.translatedRoot
  exponent := Elkies28.K28Z040.datum573.exponent
  root0 := Elkies28.K28Z040.datum573.root
  root1 := Elkies28.K28Z040.datum574.root
  root2 := Elkies28.K28Z040.datum575.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87990, by decide⟩ ⟨87991, by decide⟩ ⟨87992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148339) = [(87990, 2), (87991, 2), (87992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum573 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum574 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum575 ∈ Elkies28.K28C439.rawData := by simp [Elkies28.K28C439.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum573 (mem439 Elkies28.K28Z040.datum573 hm0) ⟨87990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum574 (mem439 Elkies28.K28Z040.datum574 hm1) ⟨87991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum575 (mem439 Elkies28.K28Z040.datum575 hm2) ⟨87992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148339

namespace Row148340
local instance : Fact (Nat.Prime 1132991) := ⟨Elkies28.K28Z040.datum583.prime⟩
noncomputable def split : SplitData 1132991 where
  t0 := Elkies28.K28Z040.datum583.translatedRoot
  t1 := Elkies28.K28Z040.datum584.translatedRoot
  t2 := Elkies28.K28Z040.datum585.translatedRoot
  exponent := Elkies28.K28Z040.datum583.exponent
  root0 := Elkies28.K28Z040.datum583.root
  root1 := Elkies28.K28Z040.datum584.root
  root2 := Elkies28.K28Z040.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88000, by decide⟩ ⟨88001, by decide⟩ ⟨88002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148340) = [(88000, 2), (88001, 2), (88002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum583 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum584 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum585 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum583 (mem440 Elkies28.K28Z040.datum583 hm0) ⟨88000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum584 (mem440 Elkies28.K28Z040.datum584 hm1) ⟨88001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum585 (mem440 Elkies28.K28Z040.datum585 hm2) ⟨88002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148340

namespace Row148341
local instance : Fact (Nat.Prime 1132993) := ⟨Elkies28.K28Z040.datum586.prime⟩
noncomputable def split : SplitData 1132993 where
  t0 := Elkies28.K28Z040.datum586.translatedRoot
  t1 := Elkies28.K28Z040.datum587.translatedRoot
  t2 := Elkies28.K28Z040.datum588.translatedRoot
  exponent := Elkies28.K28Z040.datum586.exponent
  root0 := Elkies28.K28Z040.datum586.root
  root1 := Elkies28.K28Z040.datum587.root
  root2 := Elkies28.K28Z040.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88003, by decide⟩ ⟨88004, by decide⟩ ⟨88005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148341) = [(88003, 2), (88004, 2), (88005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum586 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum587 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum588 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum586 (mem440 Elkies28.K28Z040.datum586 hm0) ⟨88003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum587 (mem440 Elkies28.K28Z040.datum587 hm1) ⟨88004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum588 (mem440 Elkies28.K28Z040.datum588 hm2) ⟨88005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148341

namespace Row148342
local instance : Fact (Nat.Prime 1133147) := ⟨Elkies28.K28Z040.datum592.prime⟩
noncomputable def split : SplitData 1133147 where
  t0 := Elkies28.K28Z040.datum592.translatedRoot
  t1 := Elkies28.K28Z040.datum593.translatedRoot
  t2 := Elkies28.K28Z040.datum594.translatedRoot
  exponent := Elkies28.K28Z040.datum592.exponent
  root0 := Elkies28.K28Z040.datum592.root
  root1 := Elkies28.K28Z040.datum593.root
  root2 := Elkies28.K28Z040.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88009, by decide⟩ ⟨88010, by decide⟩ ⟨88011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148342) = [(88009, 2), (88010, 2), (88011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum592 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum593 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum594 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum592 (mem440 Elkies28.K28Z040.datum592 hm0) ⟨88009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum593 (mem440 Elkies28.K28Z040.datum593 hm1) ⟨88010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum594 (mem440 Elkies28.K28Z040.datum594 hm2) ⟨88011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148342

namespace Row148343
local instance : Fact (Nat.Prime 1133227) := ⟨Elkies28.K28Z040.datum600.prime⟩
noncomputable def split : SplitData 1133227 where
  t0 := Elkies28.K28Z040.datum600.translatedRoot
  t1 := Elkies28.K28Z040.datum601.translatedRoot
  t2 := Elkies28.K28Z040.datum602.translatedRoot
  exponent := Elkies28.K28Z040.datum600.exponent
  root0 := Elkies28.K28Z040.datum600.root
  root1 := Elkies28.K28Z040.datum601.root
  root2 := Elkies28.K28Z040.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88017, by decide⟩ ⟨88018, by decide⟩ ⟨88019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148343) = [(88017, 2), (88018, 2), (88019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum600 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum601 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum602 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum600 (mem440 Elkies28.K28Z040.datum600 hm0) ⟨88017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum601 (mem440 Elkies28.K28Z040.datum601 hm1) ⟨88018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum602 (mem440 Elkies28.K28Z040.datum602 hm2) ⟨88019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148343

namespace Row148344
local instance : Fact (Nat.Prime 1133239) := ⟨Elkies28.K28Z040.datum603.prime⟩
noncomputable def split : SplitData 1133239 where
  t0 := Elkies28.K28Z040.datum603.translatedRoot
  t1 := Elkies28.K28Z040.datum604.translatedRoot
  t2 := Elkies28.K28Z040.datum605.translatedRoot
  exponent := Elkies28.K28Z040.datum603.exponent
  root0 := Elkies28.K28Z040.datum603.root
  root1 := Elkies28.K28Z040.datum604.root
  root2 := Elkies28.K28Z040.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88020, by decide⟩ ⟨88021, by decide⟩ ⟨88022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148344) = [(88020, 2), (88021, 2), (88022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum603 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum604 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum605 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum603 (mem440 Elkies28.K28Z040.datum603 hm0) ⟨88020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum604 (mem440 Elkies28.K28Z040.datum604 hm1) ⟨88021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum605 (mem440 Elkies28.K28Z040.datum605 hm2) ⟨88022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148344

namespace Row148345
local instance : Fact (Nat.Prime 1133357) := ⟨Elkies28.K28Z040.datum610.prime⟩
noncomputable def split : SplitData 1133357 where
  t0 := Elkies28.K28Z040.datum610.translatedRoot
  t1 := Elkies28.K28Z040.datum611.translatedRoot
  t2 := Elkies28.K28Z040.datum612.translatedRoot
  exponent := Elkies28.K28Z040.datum610.exponent
  root0 := Elkies28.K28Z040.datum610.root
  root1 := Elkies28.K28Z040.datum611.root
  root2 := Elkies28.K28Z040.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88027, by decide⟩ ⟨88028, by decide⟩ ⟨88029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148345) = [(88027, 2), (88028, 2), (88029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum610 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum611 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum612 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum610 (mem440 Elkies28.K28Z040.datum610 hm0) ⟨88027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum611 (mem440 Elkies28.K28Z040.datum611 hm1) ⟨88028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum612 (mem440 Elkies28.K28Z040.datum612 hm2) ⟨88029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148345

namespace Row148346
local instance : Fact (Nat.Prime 1133359) := ⟨Elkies28.K28Z040.datum613.prime⟩
noncomputable def split : SplitData 1133359 where
  t0 := Elkies28.K28Z040.datum613.translatedRoot
  t1 := Elkies28.K28Z040.datum614.translatedRoot
  t2 := Elkies28.K28Z040.datum615.translatedRoot
  exponent := Elkies28.K28Z040.datum613.exponent
  root0 := Elkies28.K28Z040.datum613.root
  root1 := Elkies28.K28Z040.datum614.root
  root2 := Elkies28.K28Z040.datum615.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88030, by decide⟩ ⟨88031, by decide⟩ ⟨88032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148346) = [(88030, 2), (88031, 2), (88032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum613 (mem440 Elkies28.K28Z040.datum613 hm0) ⟨88030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum614 (mem440 Elkies28.K28Z040.datum614 hm1) ⟨88031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum615 (mem440 Elkies28.K28Z040.datum615 hm2) ⟨88032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148346

namespace Row148347
local instance : Fact (Nat.Prime 1133477) := ⟨Elkies28.K28Z040.datum620.prime⟩
noncomputable def split : SplitData 1133477 where
  t0 := Elkies28.K28Z040.datum620.translatedRoot
  t1 := Elkies28.K28Z040.datum621.translatedRoot
  t2 := Elkies28.K28Z040.datum622.translatedRoot
  exponent := Elkies28.K28Z040.datum620.exponent
  root0 := Elkies28.K28Z040.datum620.root
  root1 := Elkies28.K28Z040.datum621.root
  root2 := Elkies28.K28Z040.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88037, by decide⟩ ⟨88038, by decide⟩ ⟨88039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148347) = [(88037, 2), (88038, 2), (88039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum620 (mem440 Elkies28.K28Z040.datum620 hm0) ⟨88037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum621 (mem440 Elkies28.K28Z040.datum621 hm1) ⟨88038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum622 (mem440 Elkies28.K28Z040.datum622 hm2) ⟨88039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148347

def part000 : List (Fin 149155) := [rowFin 148248, rowFin 148249, rowFin 148250, rowFin 148251, rowFin 148252, rowFin 148253, rowFin 148254, rowFin 148255, rowFin 148256, rowFin 148257]

def part001 : List (Fin 149155) := [rowFin 148258, rowFin 148259, rowFin 148260, rowFin 148261, rowFin 148262, rowFin 148263, rowFin 148264, rowFin 148265, rowFin 148266, rowFin 148267]

def part002 : List (Fin 149155) := [rowFin 148268, rowFin 148269, rowFin 148270, rowFin 148271, rowFin 148272, rowFin 148273, rowFin 148274, rowFin 148275, rowFin 148276, rowFin 148277]

def part003 : List (Fin 149155) := [rowFin 148278, rowFin 148279, rowFin 148280, rowFin 148281, rowFin 148282, rowFin 148283, rowFin 148284, rowFin 148285, rowFin 148286, rowFin 148287]

def part004 : List (Fin 149155) := [rowFin 148288, rowFin 148289, rowFin 148290, rowFin 148291, rowFin 148292, rowFin 148293, rowFin 148294, rowFin 148295, rowFin 148296, rowFin 148297]

def part005 : List (Fin 149155) := [rowFin 148298, rowFin 148299, rowFin 148300, rowFin 148301, rowFin 148302, rowFin 148303, rowFin 148304, rowFin 148305, rowFin 148306, rowFin 148307]

def part006 : List (Fin 149155) := [rowFin 148308, rowFin 148309, rowFin 148310, rowFin 148311, rowFin 148312, rowFin 148313, rowFin 148314, rowFin 148315, rowFin 148316, rowFin 148317]

def part007 : List (Fin 149155) := [rowFin 148318, rowFin 148319, rowFin 148320, rowFin 148321, rowFin 148322, rowFin 148323, rowFin 148324, rowFin 148325, rowFin 148326, rowFin 148327]

def part008 : List (Fin 149155) := [rowFin 148328, rowFin 148329, rowFin 148330, rowFin 148331, rowFin 148332, rowFin 148333, rowFin 148334, rowFin 148335, rowFin 148336, rowFin 148337]

def part009 : List (Fin 149155) := [rowFin 148338, rowFin 148339, rowFin 148340, rowFin 148341, rowFin 148342, rowFin 148343, rowFin 148344, rowFin 148345, rowFin 148346, rowFin 148347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148248.done (And.intro Row148249.done (And.intro Row148250.done (And.intro Row148251.done (And.intro Row148252.done (And.intro Row148253.done (And.intro Row148254.done (And.intro Row148255.done (And.intro Row148256.done (Row148257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148258.done (And.intro Row148259.done (And.intro Row148260.done (And.intro Row148261.done (And.intro Row148262.done (And.intro Row148263.done (And.intro Row148264.done (And.intro Row148265.done (And.intro Row148266.done (Row148267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148268.done (And.intro Row148269.done (And.intro Row148270.done (And.intro Row148271.done (And.intro Row148272.done (And.intro Row148273.done (And.intro Row148274.done (And.intro Row148275.done (And.intro Row148276.done (Row148277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148278.done (And.intro Row148279.done (And.intro Row148280.done (And.intro Row148281.done (And.intro Row148282.done (And.intro Row148283.done (And.intro Row148284.done (And.intro Row148285.done (And.intro Row148286.done (Row148287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148288.done (And.intro Row148289.done (And.intro Row148290.done (And.intro Row148291.done (And.intro Row148292.done (And.intro Row148293.done (And.intro Row148294.done (And.intro Row148295.done (And.intro Row148296.done (Row148297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148298.done (And.intro Row148299.done (And.intro Row148300.done (And.intro Row148301.done (And.intro Row148302.done (And.intro Row148303.done (And.intro Row148304.done (And.intro Row148305.done (And.intro Row148306.done (Row148307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148308.done (And.intro Row148309.done (And.intro Row148310.done (And.intro Row148311.done (And.intro Row148312.done (And.intro Row148313.done (And.intro Row148314.done (And.intro Row148315.done (And.intro Row148316.done (Row148317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148318.done (And.intro Row148319.done (And.intro Row148320.done (And.intro Row148321.done (And.intro Row148322.done (And.intro Row148323.done (And.intro Row148324.done (And.intro Row148325.done (And.intro Row148326.done (Row148327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148328.done (And.intro Row148329.done (And.intro Row148330.done (And.intro Row148331.done (And.intro Row148332.done (And.intro Row148333.done (And.intro Row148334.done (And.intro Row148335.done (And.intro Row148336.done (Row148337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148338.done (And.intro Row148339.done (And.intro Row148340.done (And.intro Row148341.done (And.intro Row148342.done (And.intro Row148343.done (And.intro Row148344.done (And.intro Row148345.done (And.intro Row148346.done (Row148347.done)))))))))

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
end Elkies28.ScalarShards.G147
