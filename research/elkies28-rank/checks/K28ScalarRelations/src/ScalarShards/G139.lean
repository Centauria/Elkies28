import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z035

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G139
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem412 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C412.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem413 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C413.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem414 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C414.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem415 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C415.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

namespace Row147448
local instance : Fact (Nat.Prime 1056281) := ⟨Elkies28.K28Z035.datum116.prime⟩
noncomputable def split : SplitData 1056281 where
  t0 := Elkies28.K28Z035.datum116.translatedRoot
  t1 := Elkies28.K28Z035.datum117.translatedRoot
  t2 := Elkies28.K28Z035.datum118.translatedRoot
  exponent := Elkies28.K28Z035.datum116.exponent
  root0 := Elkies28.K28Z035.datum116.root
  root1 := Elkies28.K28Z035.datum117.root
  root2 := Elkies28.K28Z035.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82533, by decide⟩ ⟨82534, by decide⟩ ⟨82535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147448) = [(82533, 2), (82534, 2), (82535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum116 (mem412 Elkies28.K28Z035.datum116 hm0) ⟨82533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum117 (mem412 Elkies28.K28Z035.datum117 hm1) ⟨82534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum118 (mem412 Elkies28.K28Z035.datum118 hm2) ⟨82535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147448

namespace Row147449
local instance : Fact (Nat.Prime 1056443) := ⟨Elkies28.K28Z035.datum126.prime⟩
noncomputable def split : SplitData 1056443 where
  t0 := Elkies28.K28Z035.datum126.translatedRoot
  t1 := Elkies28.K28Z035.datum127.translatedRoot
  t2 := Elkies28.K28Z035.datum128.translatedRoot
  exponent := Elkies28.K28Z035.datum126.exponent
  root0 := Elkies28.K28Z035.datum126.root
  root1 := Elkies28.K28Z035.datum127.root
  root2 := Elkies28.K28Z035.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82543, by decide⟩ ⟨82544, by decide⟩ ⟨82545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147449) = [(82543, 2), (82544, 2), (82545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum126 (mem412 Elkies28.K28Z035.datum126 hm0) ⟨82543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum127 (mem412 Elkies28.K28Z035.datum127 hm1) ⟨82544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum128 (mem412 Elkies28.K28Z035.datum128 hm2) ⟨82545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147449

namespace Row147450
local instance : Fact (Nat.Prime 1056569) := ⟨Elkies28.K28Z035.datum136.prime⟩
noncomputable def split : SplitData 1056569 where
  t0 := Elkies28.K28Z035.datum136.translatedRoot
  t1 := Elkies28.K28Z035.datum137.translatedRoot
  t2 := Elkies28.K28Z035.datum138.translatedRoot
  exponent := Elkies28.K28Z035.datum136.exponent
  root0 := Elkies28.K28Z035.datum136.root
  root1 := Elkies28.K28Z035.datum137.root
  root2 := Elkies28.K28Z035.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82553, by decide⟩ ⟨82554, by decide⟩ ⟨82555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147450) = [(82553, 2), (82554, 2), (82555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum136 (mem412 Elkies28.K28Z035.datum136 hm0) ⟨82553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum137 (mem412 Elkies28.K28Z035.datum137 hm1) ⟨82554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum138 (mem412 Elkies28.K28Z035.datum138 hm2) ⟨82555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147450

namespace Row147451
local instance : Fact (Nat.Prime 1056577) := ⟨Elkies28.K28Z035.datum139.prime⟩
noncomputable def split : SplitData 1056577 where
  t0 := Elkies28.K28Z035.datum139.translatedRoot
  t1 := Elkies28.K28Z035.datum140.translatedRoot
  t2 := Elkies28.K28Z035.datum141.translatedRoot
  exponent := Elkies28.K28Z035.datum139.exponent
  root0 := Elkies28.K28Z035.datum139.root
  root1 := Elkies28.K28Z035.datum140.root
  root2 := Elkies28.K28Z035.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82556, by decide⟩ ⟨82557, by decide⟩ ⟨82558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147451) = [(82556, 2), (82557, 2), (82558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum139 (mem412 Elkies28.K28Z035.datum139 hm0) ⟨82556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum140 (mem412 Elkies28.K28Z035.datum140 hm1) ⟨82557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum141 (mem412 Elkies28.K28Z035.datum141 hm2) ⟨82558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147451

namespace Row147452
local instance : Fact (Nat.Prime 1056613) := ⟨Elkies28.K28Z035.datum142.prime⟩
noncomputable def split : SplitData 1056613 where
  t0 := Elkies28.K28Z035.datum142.translatedRoot
  t1 := Elkies28.K28Z035.datum143.translatedRoot
  t2 := Elkies28.K28Z035.datum144.translatedRoot
  exponent := Elkies28.K28Z035.datum142.exponent
  root0 := Elkies28.K28Z035.datum142.root
  root1 := Elkies28.K28Z035.datum143.root
  root2 := Elkies28.K28Z035.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82559, by decide⟩ ⟨82560, by decide⟩ ⟨82561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147452) = [(82559, 2), (82560, 2), (82561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum142 (mem412 Elkies28.K28Z035.datum142 hm0) ⟨82559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum143 (mem412 Elkies28.K28Z035.datum143 hm1) ⟨82560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum144 (mem412 Elkies28.K28Z035.datum144 hm2) ⟨82561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147452

namespace Row147453
local instance : Fact (Nat.Prime 1056617) := ⟨Elkies28.K28Z035.datum145.prime⟩
noncomputable def split : SplitData 1056617 where
  t0 := Elkies28.K28Z035.datum145.translatedRoot
  t1 := Elkies28.K28Z035.datum146.translatedRoot
  t2 := Elkies28.K28Z035.datum147.translatedRoot
  exponent := Elkies28.K28Z035.datum145.exponent
  root0 := Elkies28.K28Z035.datum145.root
  root1 := Elkies28.K28Z035.datum146.root
  root2 := Elkies28.K28Z035.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82562, by decide⟩ ⟨82563, by decide⟩ ⟨82564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147453) = [(82562, 2), (82563, 2), (82564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum145 (mem412 Elkies28.K28Z035.datum145 hm0) ⟨82562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum146 (mem412 Elkies28.K28Z035.datum146 hm1) ⟨82563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum147 (mem412 Elkies28.K28Z035.datum147 hm2) ⟨82564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147453

namespace Row147454
local instance : Fact (Nat.Prime 1056623) := ⟨Elkies28.K28Z035.datum148.prime⟩
noncomputable def split : SplitData 1056623 where
  t0 := Elkies28.K28Z035.datum148.translatedRoot
  t1 := Elkies28.K28Z035.datum149.translatedRoot
  t2 := Elkies28.K28Z035.datum150.translatedRoot
  exponent := Elkies28.K28Z035.datum148.exponent
  root0 := Elkies28.K28Z035.datum148.root
  root1 := Elkies28.K28Z035.datum149.root
  root2 := Elkies28.K28Z035.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82565, by decide⟩ ⟨82566, by decide⟩ ⟨82567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147454) = [(82565, 2), (82566, 2), (82567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum148 (mem412 Elkies28.K28Z035.datum148 hm0) ⟨82565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum149 (mem412 Elkies28.K28Z035.datum149 hm1) ⟨82566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum150 (mem412 Elkies28.K28Z035.datum150 hm2) ⟨82567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147454

namespace Row147455
local instance : Fact (Nat.Prime 1056659) := ⟨Elkies28.K28Z035.datum151.prime⟩
noncomputable def split : SplitData 1056659 where
  t0 := Elkies28.K28Z035.datum151.translatedRoot
  t1 := Elkies28.K28Z035.datum152.translatedRoot
  t2 := Elkies28.K28Z035.datum153.translatedRoot
  exponent := Elkies28.K28Z035.datum151.exponent
  root0 := Elkies28.K28Z035.datum151.root
  root1 := Elkies28.K28Z035.datum152.root
  root2 := Elkies28.K28Z035.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82568, by decide⟩ ⟨82569, by decide⟩ ⟨82570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147455) = [(82568, 2), (82569, 2), (82570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum151 (mem412 Elkies28.K28Z035.datum151 hm0) ⟨82568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum152 (mem412 Elkies28.K28Z035.datum152 hm1) ⟨82569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum153 (mem412 Elkies28.K28Z035.datum153 hm2) ⟨82570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147455

namespace Row147456
local instance : Fact (Nat.Prime 1056667) := ⟨Elkies28.K28Z035.datum154.prime⟩
noncomputable def split : SplitData 1056667 where
  t0 := Elkies28.K28Z035.datum154.translatedRoot
  t1 := Elkies28.K28Z035.datum155.translatedRoot
  t2 := Elkies28.K28Z035.datum156.translatedRoot
  exponent := Elkies28.K28Z035.datum154.exponent
  root0 := Elkies28.K28Z035.datum154.root
  root1 := Elkies28.K28Z035.datum155.root
  root2 := Elkies28.K28Z035.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82571, by decide⟩ ⟨82572, by decide⟩ ⟨82573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147456) = [(82571, 2), (82572, 2), (82573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum154 (mem412 Elkies28.K28Z035.datum154 hm0) ⟨82571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum155 (mem412 Elkies28.K28Z035.datum155 hm1) ⟨82572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum156 (mem412 Elkies28.K28Z035.datum156 hm2) ⟨82573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147456

namespace Row147457
local instance : Fact (Nat.Prime 1056707) := ⟨Elkies28.K28Z035.datum157.prime⟩
noncomputable def split : SplitData 1056707 where
  t0 := Elkies28.K28Z035.datum157.translatedRoot
  t1 := Elkies28.K28Z035.datum158.translatedRoot
  t2 := Elkies28.K28Z035.datum159.translatedRoot
  exponent := Elkies28.K28Z035.datum157.exponent
  root0 := Elkies28.K28Z035.datum157.root
  root1 := Elkies28.K28Z035.datum158.root
  root2 := Elkies28.K28Z035.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82574, by decide⟩ ⟨82575, by decide⟩ ⟨82576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147457) = [(82574, 2), (82575, 2), (82576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum157 (mem412 Elkies28.K28Z035.datum157 hm0) ⟨82574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum158 (mem412 Elkies28.K28Z035.datum158 hm1) ⟨82575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum159 (mem412 Elkies28.K28Z035.datum159 hm2) ⟨82576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147457

namespace Row147458
local instance : Fact (Nat.Prime 1056719) := ⟨Elkies28.K28Z035.datum160.prime⟩
noncomputable def split : SplitData 1056719 where
  t0 := Elkies28.K28Z035.datum160.translatedRoot
  t1 := Elkies28.K28Z035.datum161.translatedRoot
  t2 := Elkies28.K28Z035.datum162.translatedRoot
  exponent := Elkies28.K28Z035.datum160.exponent
  root0 := Elkies28.K28Z035.datum160.root
  root1 := Elkies28.K28Z035.datum161.root
  root2 := Elkies28.K28Z035.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82577, by decide⟩ ⟨82578, by decide⟩ ⟨82579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147458) = [(82577, 2), (82578, 2), (82579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum160 (mem412 Elkies28.K28Z035.datum160 hm0) ⟨82577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum161 (mem412 Elkies28.K28Z035.datum161 hm1) ⟨82578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum162 (mem412 Elkies28.K28Z035.datum162 hm2) ⟨82579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147458

namespace Row147459
local instance : Fact (Nat.Prime 1056949) := ⟨Elkies28.K28Z035.datum168.prime⟩
noncomputable def split : SplitData 1056949 where
  t0 := Elkies28.K28Z035.datum168.translatedRoot
  t1 := Elkies28.K28Z035.datum169.translatedRoot
  t2 := Elkies28.K28Z035.datum170.translatedRoot
  exponent := Elkies28.K28Z035.datum168.exponent
  root0 := Elkies28.K28Z035.datum168.root
  root1 := Elkies28.K28Z035.datum169.root
  root2 := Elkies28.K28Z035.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82585, by decide⟩ ⟨82586, by decide⟩ ⟨82587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147459) = [(82585, 2), (82586, 2), (82587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum168 (mem412 Elkies28.K28Z035.datum168 hm0) ⟨82585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum169 (mem412 Elkies28.K28Z035.datum169 hm1) ⟨82586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum170 (mem412 Elkies28.K28Z035.datum170 hm2) ⟨82587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147459

namespace Row147460
local instance : Fact (Nat.Prime 1057391) := ⟨Elkies28.K28Z035.datum188.prime⟩
noncomputable def split : SplitData 1057391 where
  t0 := Elkies28.K28Z035.datum188.translatedRoot
  t1 := Elkies28.K28Z035.datum189.translatedRoot
  t2 := Elkies28.K28Z035.datum190.translatedRoot
  exponent := Elkies28.K28Z035.datum188.exponent
  root0 := Elkies28.K28Z035.datum188.root
  root1 := Elkies28.K28Z035.datum189.root
  root2 := Elkies28.K28Z035.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82605, by decide⟩ ⟨82606, by decide⟩ ⟨82607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147460) = [(82605, 2), (82606, 2), (82607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum188 (mem413 Elkies28.K28Z035.datum188 hm0) ⟨82605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum189 (mem413 Elkies28.K28Z035.datum189 hm1) ⟨82606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum190 (mem413 Elkies28.K28Z035.datum190 hm2) ⟨82607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147460

namespace Row147461
local instance : Fact (Nat.Prime 1057393) := ⟨Elkies28.K28Z035.datum191.prime⟩
noncomputable def split : SplitData 1057393 where
  t0 := Elkies28.K28Z035.datum191.translatedRoot
  t1 := Elkies28.K28Z035.datum192.translatedRoot
  t2 := Elkies28.K28Z035.datum193.translatedRoot
  exponent := Elkies28.K28Z035.datum191.exponent
  root0 := Elkies28.K28Z035.datum191.root
  root1 := Elkies28.K28Z035.datum192.root
  root2 := Elkies28.K28Z035.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82608, by decide⟩ ⟨82609, by decide⟩ ⟨82610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147461) = [(82608, 2), (82609, 2), (82610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum191 (mem413 Elkies28.K28Z035.datum191 hm0) ⟨82608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum192 (mem413 Elkies28.K28Z035.datum192 hm1) ⟨82609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum193 (mem413 Elkies28.K28Z035.datum193 hm2) ⟨82610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147461

namespace Row147462
local instance : Fact (Nat.Prime 1057541) := ⟨Elkies28.K28Z035.datum197.prime⟩
noncomputable def split : SplitData 1057541 where
  t0 := Elkies28.K28Z035.datum197.translatedRoot
  t1 := Elkies28.K28Z035.datum198.translatedRoot
  t2 := Elkies28.K28Z035.datum199.translatedRoot
  exponent := Elkies28.K28Z035.datum197.exponent
  root0 := Elkies28.K28Z035.datum197.root
  root1 := Elkies28.K28Z035.datum198.root
  root2 := Elkies28.K28Z035.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82614, by decide⟩ ⟨82615, by decide⟩ ⟨82616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147462) = [(82614, 2), (82615, 2), (82616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum197 (mem413 Elkies28.K28Z035.datum197 hm0) ⟨82614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum198 (mem413 Elkies28.K28Z035.datum198 hm1) ⟨82615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum199 (mem413 Elkies28.K28Z035.datum199 hm2) ⟨82616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147462

namespace Row147463
local instance : Fact (Nat.Prime 1057607) := ⟨Elkies28.K28Z035.datum203.prime⟩
noncomputable def split : SplitData 1057607 where
  t0 := Elkies28.K28Z035.datum203.translatedRoot
  t1 := Elkies28.K28Z035.datum204.translatedRoot
  t2 := Elkies28.K28Z035.datum205.translatedRoot
  exponent := Elkies28.K28Z035.datum203.exponent
  root0 := Elkies28.K28Z035.datum203.root
  root1 := Elkies28.K28Z035.datum204.root
  root2 := Elkies28.K28Z035.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82620, by decide⟩ ⟨82621, by decide⟩ ⟨82622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147463) = [(82620, 2), (82621, 2), (82622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum203 (mem413 Elkies28.K28Z035.datum203 hm0) ⟨82620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum204 (mem413 Elkies28.K28Z035.datum204 hm1) ⟨82621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum205 (mem413 Elkies28.K28Z035.datum205 hm2) ⟨82622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147463

namespace Row147464
local instance : Fact (Nat.Prime 1057643) := ⟨Elkies28.K28Z035.datum207.prime⟩
noncomputable def split : SplitData 1057643 where
  t0 := Elkies28.K28Z035.datum207.translatedRoot
  t1 := Elkies28.K28Z035.datum208.translatedRoot
  t2 := Elkies28.K28Z035.datum209.translatedRoot
  exponent := Elkies28.K28Z035.datum207.exponent
  root0 := Elkies28.K28Z035.datum207.root
  root1 := Elkies28.K28Z035.datum208.root
  root2 := Elkies28.K28Z035.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82624, by decide⟩ ⟨82625, by decide⟩ ⟨82626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147464) = [(82624, 2), (82625, 2), (82626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum207 (mem413 Elkies28.K28Z035.datum207 hm0) ⟨82624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum208 (mem413 Elkies28.K28Z035.datum208 hm1) ⟨82625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum209 (mem413 Elkies28.K28Z035.datum209 hm2) ⟨82626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147464

namespace Row147465
local instance : Fact (Nat.Prime 1057657) := ⟨Elkies28.K28Z035.datum210.prime⟩
noncomputable def split : SplitData 1057657 where
  t0 := Elkies28.K28Z035.datum210.translatedRoot
  t1 := Elkies28.K28Z035.datum211.translatedRoot
  t2 := Elkies28.K28Z035.datum212.translatedRoot
  exponent := Elkies28.K28Z035.datum210.exponent
  root0 := Elkies28.K28Z035.datum210.root
  root1 := Elkies28.K28Z035.datum211.root
  root2 := Elkies28.K28Z035.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82627, by decide⟩ ⟨82628, by decide⟩ ⟨82629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147465) = [(82627, 2), (82628, 2), (82629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum210 (mem413 Elkies28.K28Z035.datum210 hm0) ⟨82627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum211 (mem413 Elkies28.K28Z035.datum211 hm1) ⟨82628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum212 (mem413 Elkies28.K28Z035.datum212 hm2) ⟨82629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147465

namespace Row147466
local instance : Fact (Nat.Prime 1057663) := ⟨Elkies28.K28Z035.datum213.prime⟩
noncomputable def split : SplitData 1057663 where
  t0 := Elkies28.K28Z035.datum213.translatedRoot
  t1 := Elkies28.K28Z035.datum214.translatedRoot
  t2 := Elkies28.K28Z035.datum215.translatedRoot
  exponent := Elkies28.K28Z035.datum213.exponent
  root0 := Elkies28.K28Z035.datum213.root
  root1 := Elkies28.K28Z035.datum214.root
  root2 := Elkies28.K28Z035.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82630, by decide⟩ ⟨82631, by decide⟩ ⟨82632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147466) = [(82630, 2), (82631, 2), (82632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum213 (mem413 Elkies28.K28Z035.datum213 hm0) ⟨82630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum214 (mem413 Elkies28.K28Z035.datum214 hm1) ⟨82631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum215 (mem413 Elkies28.K28Z035.datum215 hm2) ⟨82632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147466

namespace Row147467
local instance : Fact (Nat.Prime 1057681) := ⟨Elkies28.K28Z035.datum216.prime⟩
noncomputable def split : SplitData 1057681 where
  t0 := Elkies28.K28Z035.datum216.translatedRoot
  t1 := Elkies28.K28Z035.datum217.translatedRoot
  t2 := Elkies28.K28Z035.datum218.translatedRoot
  exponent := Elkies28.K28Z035.datum216.exponent
  root0 := Elkies28.K28Z035.datum216.root
  root1 := Elkies28.K28Z035.datum217.root
  root2 := Elkies28.K28Z035.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82633, by decide⟩ ⟨82634, by decide⟩ ⟨82635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147467) = [(82633, 2), (82634, 2), (82635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum216 (mem413 Elkies28.K28Z035.datum216 hm0) ⟨82633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum217 (mem413 Elkies28.K28Z035.datum217 hm1) ⟨82634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum218 (mem413 Elkies28.K28Z035.datum218 hm2) ⟨82635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147467

namespace Row147468
local instance : Fact (Nat.Prime 1057739) := ⟨Elkies28.K28Z035.datum221.prime⟩
noncomputable def split : SplitData 1057739 where
  t0 := Elkies28.K28Z035.datum221.translatedRoot
  t1 := Elkies28.K28Z035.datum222.translatedRoot
  t2 := Elkies28.K28Z035.datum223.translatedRoot
  exponent := Elkies28.K28Z035.datum221.exponent
  root0 := Elkies28.K28Z035.datum221.root
  root1 := Elkies28.K28Z035.datum222.root
  root2 := Elkies28.K28Z035.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82638, by decide⟩ ⟨82639, by decide⟩ ⟨82640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147468) = [(82638, 2), (82639, 2), (82640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum221 (mem413 Elkies28.K28Z035.datum221 hm0) ⟨82638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum222 (mem413 Elkies28.K28Z035.datum222 hm1) ⟨82639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum223 (mem413 Elkies28.K28Z035.datum223 hm2) ⟨82640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147468

namespace Row147469
local instance : Fact (Nat.Prime 1057897) := ⟨Elkies28.K28Z035.datum229.prime⟩
noncomputable def split : SplitData 1057897 where
  t0 := Elkies28.K28Z035.datum229.translatedRoot
  t1 := Elkies28.K28Z035.datum230.translatedRoot
  t2 := Elkies28.K28Z035.datum231.translatedRoot
  exponent := Elkies28.K28Z035.datum229.exponent
  root0 := Elkies28.K28Z035.datum229.root
  root1 := Elkies28.K28Z035.datum230.root
  root2 := Elkies28.K28Z035.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82646, by decide⟩ ⟨82647, by decide⟩ ⟨82648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147469) = [(82646, 2), (82647, 2), (82648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum229 (mem413 Elkies28.K28Z035.datum229 hm0) ⟨82646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum230 (mem413 Elkies28.K28Z035.datum230 hm1) ⟨82647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum231 (mem413 Elkies28.K28Z035.datum231 hm2) ⟨82648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147469

namespace Row147470
local instance : Fact (Nat.Prime 1057907) := ⟨Elkies28.K28Z035.datum232.prime⟩
noncomputable def split : SplitData 1057907 where
  t0 := Elkies28.K28Z035.datum232.translatedRoot
  t1 := Elkies28.K28Z035.datum233.translatedRoot
  t2 := Elkies28.K28Z035.datum234.translatedRoot
  exponent := Elkies28.K28Z035.datum232.exponent
  root0 := Elkies28.K28Z035.datum232.root
  root1 := Elkies28.K28Z035.datum233.root
  root2 := Elkies28.K28Z035.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82649, by decide⟩ ⟨82650, by decide⟩ ⟨82651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147470) = [(82649, 2), (82650, 2), (82651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum232 (mem413 Elkies28.K28Z035.datum232 hm0) ⟨82649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum233 (mem413 Elkies28.K28Z035.datum233 hm1) ⟨82650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum234 (mem413 Elkies28.K28Z035.datum234 hm2) ⟨82651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147470

namespace Row147471
local instance : Fact (Nat.Prime 1057981) := ⟨Elkies28.K28Z035.datum237.prime⟩
noncomputable def split : SplitData 1057981 where
  t0 := Elkies28.K28Z035.datum237.translatedRoot
  t1 := Elkies28.K28Z035.datum238.translatedRoot
  t2 := Elkies28.K28Z035.datum239.translatedRoot
  exponent := Elkies28.K28Z035.datum237.exponent
  root0 := Elkies28.K28Z035.datum237.root
  root1 := Elkies28.K28Z035.datum238.root
  root2 := Elkies28.K28Z035.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82654, by decide⟩ ⟨82655, by decide⟩ ⟨82656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147471) = [(82654, 2), (82655, 2), (82656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum237 (mem413 Elkies28.K28Z035.datum237 hm0) ⟨82654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum238 (mem413 Elkies28.K28Z035.datum238 hm1) ⟨82655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum239 (mem413 Elkies28.K28Z035.datum239 hm2) ⟨82656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147471

namespace Row147472
local instance : Fact (Nat.Prime 1058077) := ⟨Elkies28.K28Z035.datum244.prime⟩
noncomputable def split : SplitData 1058077 where
  t0 := Elkies28.K28Z035.datum244.translatedRoot
  t1 := Elkies28.K28Z035.datum245.translatedRoot
  t2 := Elkies28.K28Z035.datum246.translatedRoot
  exponent := Elkies28.K28Z035.datum244.exponent
  root0 := Elkies28.K28Z035.datum244.root
  root1 := Elkies28.K28Z035.datum245.root
  root2 := Elkies28.K28Z035.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82661, by decide⟩ ⟨82662, by decide⟩ ⟨82663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147472) = [(82661, 2), (82662, 2), (82663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum244 (mem413 Elkies28.K28Z035.datum244 hm0) ⟨82661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum245 (mem413 Elkies28.K28Z035.datum245 hm1) ⟨82662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum246 (mem413 Elkies28.K28Z035.datum246 hm2) ⟨82663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147472

namespace Row147473
local instance : Fact (Nat.Prime 1058117) := ⟨Elkies28.K28Z035.datum248.prime⟩
noncomputable def split : SplitData 1058117 where
  t0 := Elkies28.K28Z035.datum248.translatedRoot
  t1 := Elkies28.K28Z035.datum249.translatedRoot
  t2 := Elkies28.K28Z035.datum250.translatedRoot
  exponent := Elkies28.K28Z035.datum248.exponent
  root0 := Elkies28.K28Z035.datum248.root
  root1 := Elkies28.K28Z035.datum249.root
  root2 := Elkies28.K28Z035.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82665, by decide⟩ ⟨82666, by decide⟩ ⟨82667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147473) = [(82665, 2), (82666, 2), (82667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum248 (mem413 Elkies28.K28Z035.datum248 hm0) ⟨82665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum249 (mem413 Elkies28.K28Z035.datum249 hm1) ⟨82666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum250 (mem413 Elkies28.K28Z035.datum250 hm2) ⟨82667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147473

namespace Row147474
local instance : Fact (Nat.Prime 1058147) := ⟨Elkies28.K28Z035.datum251.prime⟩
noncomputable def split : SplitData 1058147 where
  t0 := Elkies28.K28Z035.datum251.translatedRoot
  t1 := Elkies28.K28Z035.datum252.translatedRoot
  t2 := Elkies28.K28Z035.datum253.translatedRoot
  exponent := Elkies28.K28Z035.datum251.exponent
  root0 := Elkies28.K28Z035.datum251.root
  root1 := Elkies28.K28Z035.datum252.root
  root2 := Elkies28.K28Z035.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82668, by decide⟩ ⟨82669, by decide⟩ ⟨82670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147474) = [(82668, 2), (82669, 2), (82670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum251 (mem413 Elkies28.K28Z035.datum251 hm0) ⟨82668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum252 (mem413 Elkies28.K28Z035.datum252 hm1) ⟨82669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum253 (mem413 Elkies28.K28Z035.datum253 hm2) ⟨82670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147474

namespace Row147475
local instance : Fact (Nat.Prime 1058149) := ⟨Elkies28.K28Z035.datum254.prime⟩
noncomputable def split : SplitData 1058149 where
  t0 := Elkies28.K28Z035.datum254.translatedRoot
  t1 := Elkies28.K28Z035.datum255.translatedRoot
  t2 := Elkies28.K28Z035.datum256.translatedRoot
  exponent := Elkies28.K28Z035.datum254.exponent
  root0 := Elkies28.K28Z035.datum254.root
  root1 := Elkies28.K28Z035.datum255.root
  root2 := Elkies28.K28Z035.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82671, by decide⟩ ⟨82672, by decide⟩ ⟨82673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147475) = [(82671, 2), (82672, 2), (82673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum254 (mem413 Elkies28.K28Z035.datum254 hm0) ⟨82671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum255 (mem413 Elkies28.K28Z035.datum255 hm1) ⟨82672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum256 (mem413 Elkies28.K28Z035.datum256 hm2) ⟨82673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147475

namespace Row147476
local instance : Fact (Nat.Prime 1058171) := ⟨Elkies28.K28Z035.datum258.prime⟩
noncomputable def split : SplitData 1058171 where
  t0 := Elkies28.K28Z035.datum258.translatedRoot
  t1 := Elkies28.K28Z035.datum259.translatedRoot
  t2 := Elkies28.K28Z035.datum260.translatedRoot
  exponent := Elkies28.K28Z035.datum258.exponent
  root0 := Elkies28.K28Z035.datum258.root
  root1 := Elkies28.K28Z035.datum259.root
  root2 := Elkies28.K28Z035.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82675, by decide⟩ ⟨82676, by decide⟩ ⟨82677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147476) = [(82675, 2), (82676, 2), (82677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum258 (mem413 Elkies28.K28Z035.datum258 hm0) ⟨82675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum259 (mem413 Elkies28.K28Z035.datum259 hm1) ⟨82676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum260 (mem413 Elkies28.K28Z035.datum260 hm2) ⟨82677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147476

namespace Row147477
local instance : Fact (Nat.Prime 1058263) := ⟨Elkies28.K28Z035.datum266.prime⟩
noncomputable def split : SplitData 1058263 where
  t0 := Elkies28.K28Z035.datum266.translatedRoot
  t1 := Elkies28.K28Z035.datum267.translatedRoot
  t2 := Elkies28.K28Z035.datum268.translatedRoot
  exponent := Elkies28.K28Z035.datum266.exponent
  root0 := Elkies28.K28Z035.datum266.root
  root1 := Elkies28.K28Z035.datum267.root
  root2 := Elkies28.K28Z035.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82683, by decide⟩ ⟨82684, by decide⟩ ⟨82685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147477) = [(82683, 2), (82684, 2), (82685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum266 (mem413 Elkies28.K28Z035.datum266 hm0) ⟨82683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum267 (mem413 Elkies28.K28Z035.datum267 hm1) ⟨82684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum268 (mem413 Elkies28.K28Z035.datum268 hm2) ⟨82685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147477

namespace Row147478
local instance : Fact (Nat.Prime 1058341) := ⟨Elkies28.K28Z035.datum272.prime⟩
noncomputable def split : SplitData 1058341 where
  t0 := Elkies28.K28Z035.datum272.translatedRoot
  t1 := Elkies28.K28Z035.datum273.translatedRoot
  t2 := Elkies28.K28Z035.datum274.translatedRoot
  exponent := Elkies28.K28Z035.datum272.exponent
  root0 := Elkies28.K28Z035.datum272.root
  root1 := Elkies28.K28Z035.datum273.root
  root2 := Elkies28.K28Z035.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82689, by decide⟩ ⟨82690, by decide⟩ ⟨82691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147478) = [(82689, 2), (82690, 2), (82691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum272 (mem413 Elkies28.K28Z035.datum272 hm0) ⟨82689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum273 (mem413 Elkies28.K28Z035.datum273 hm1) ⟨82690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum274 (mem413 Elkies28.K28Z035.datum274 hm2) ⟨82691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147478

namespace Row147479
local instance : Fact (Nat.Prime 1058383) := ⟨Elkies28.K28Z035.datum278.prime⟩
noncomputable def split : SplitData 1058383 where
  t0 := Elkies28.K28Z035.datum278.translatedRoot
  t1 := Elkies28.K28Z035.datum279.translatedRoot
  t2 := Elkies28.K28Z035.datum280.translatedRoot
  exponent := Elkies28.K28Z035.datum278.exponent
  root0 := Elkies28.K28Z035.datum278.root
  root1 := Elkies28.K28Z035.datum279.root
  root2 := Elkies28.K28Z035.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82695, by decide⟩ ⟨82696, by decide⟩ ⟨82697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147479) = [(82695, 2), (82696, 2), (82697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum278 (mem413 Elkies28.K28Z035.datum278 hm0) ⟨82695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum279 (mem413 Elkies28.K28Z035.datum279 hm1) ⟨82696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum280 (mem413 Elkies28.K28Z035.datum280 hm2) ⟨82697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147479

namespace Row147480
local instance : Fact (Nat.Prime 1058443) := ⟨Elkies28.K28Z035.datum284.prime⟩
noncomputable def split : SplitData 1058443 where
  t0 := Elkies28.K28Z035.datum284.translatedRoot
  t1 := Elkies28.K28Z035.datum285.translatedRoot
  t2 := Elkies28.K28Z035.datum286.translatedRoot
  exponent := Elkies28.K28Z035.datum284.exponent
  root0 := Elkies28.K28Z035.datum284.root
  root1 := Elkies28.K28Z035.datum285.root
  root2 := Elkies28.K28Z035.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82701, by decide⟩ ⟨82702, by decide⟩ ⟨82703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147480) = [(82701, 2), (82702, 2), (82703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum284 (mem413 Elkies28.K28Z035.datum284 hm0) ⟨82701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum285 (mem413 Elkies28.K28Z035.datum285 hm1) ⟨82702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum286 (mem413 Elkies28.K28Z035.datum286 hm2) ⟨82703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147480

namespace Row147481
local instance : Fact (Nat.Prime 1058479) := ⟨Elkies28.K28Z035.datum287.prime⟩
noncomputable def split : SplitData 1058479 where
  t0 := Elkies28.K28Z035.datum287.translatedRoot
  t1 := Elkies28.K28Z035.datum288.translatedRoot
  t2 := Elkies28.K28Z035.datum289.translatedRoot
  exponent := Elkies28.K28Z035.datum287.exponent
  root0 := Elkies28.K28Z035.datum287.root
  root1 := Elkies28.K28Z035.datum288.root
  root2 := Elkies28.K28Z035.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82704, by decide⟩ ⟨82705, by decide⟩ ⟨82706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147481) = [(82704, 2), (82705, 2), (82706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum287 (mem413 Elkies28.K28Z035.datum287 hm0) ⟨82704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum288 (mem413 Elkies28.K28Z035.datum288 hm1) ⟨82705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum289 (mem413 Elkies28.K28Z035.datum289 hm2) ⟨82706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147481

namespace Row147482
local instance : Fact (Nat.Prime 1058597) := ⟨Elkies28.K28Z035.datum294.prime⟩
noncomputable def split : SplitData 1058597 where
  t0 := Elkies28.K28Z035.datum294.translatedRoot
  t1 := Elkies28.K28Z035.datum295.translatedRoot
  t2 := Elkies28.K28Z035.datum296.translatedRoot
  exponent := Elkies28.K28Z035.datum294.exponent
  root0 := Elkies28.K28Z035.datum294.root
  root1 := Elkies28.K28Z035.datum295.root
  root2 := Elkies28.K28Z035.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82711, by decide⟩ ⟨82712, by decide⟩ ⟨82713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147482) = [(82711, 2), (82712, 2), (82713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum294 (mem413 Elkies28.K28Z035.datum294 hm0) ⟨82711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum295 (mem413 Elkies28.K28Z035.datum295 hm1) ⟨82712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum296 (mem413 Elkies28.K28Z035.datum296 hm2) ⟨82713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147482

namespace Row147483
local instance : Fact (Nat.Prime 1058639) := ⟨Elkies28.K28Z035.datum298.prime⟩
noncomputable def split : SplitData 1058639 where
  t0 := Elkies28.K28Z035.datum298.translatedRoot
  t1 := Elkies28.K28Z035.datum299.translatedRoot
  t2 := Elkies28.K28Z035.datum300.translatedRoot
  exponent := Elkies28.K28Z035.datum298.exponent
  root0 := Elkies28.K28Z035.datum298.root
  root1 := Elkies28.K28Z035.datum299.root
  root2 := Elkies28.K28Z035.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82715, by decide⟩ ⟨82716, by decide⟩ ⟨82717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147483) = [(82715, 2), (82716, 2), (82717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum298 (mem413 Elkies28.K28Z035.datum298 hm0) ⟨82715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum299 (mem413 Elkies28.K28Z035.datum299 hm1) ⟨82716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum300 (mem413 Elkies28.K28Z035.datum300 hm2) ⟨82717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147483

namespace Row147484
local instance : Fact (Nat.Prime 1058749) := ⟨Elkies28.K28Z035.datum306.prime⟩
noncomputable def split : SplitData 1058749 where
  t0 := Elkies28.K28Z035.datum306.translatedRoot
  t1 := Elkies28.K28Z035.datum307.translatedRoot
  t2 := Elkies28.K28Z035.datum308.translatedRoot
  exponent := Elkies28.K28Z035.datum306.exponent
  root0 := Elkies28.K28Z035.datum306.root
  root1 := Elkies28.K28Z035.datum307.root
  root2 := Elkies28.K28Z035.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82723, by decide⟩ ⟨82724, by decide⟩ ⟨82725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147484) = [(82723, 2), (82724, 2), (82725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum306 (mem413 Elkies28.K28Z035.datum306 hm0) ⟨82723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum307 (mem413 Elkies28.K28Z035.datum307 hm1) ⟨82724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum308 (mem413 Elkies28.K28Z035.datum308 hm2) ⟨82725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147484

namespace Row147485
local instance : Fact (Nat.Prime 1058753) := ⟨Elkies28.K28Z035.datum309.prime⟩
noncomputable def split : SplitData 1058753 where
  t0 := Elkies28.K28Z035.datum309.translatedRoot
  t1 := Elkies28.K28Z035.datum310.translatedRoot
  t2 := Elkies28.K28Z035.datum311.translatedRoot
  exponent := Elkies28.K28Z035.datum309.exponent
  root0 := Elkies28.K28Z035.datum309.root
  root1 := Elkies28.K28Z035.datum310.root
  root2 := Elkies28.K28Z035.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82726, by decide⟩ ⟨82727, by decide⟩ ⟨82728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147485) = [(82726, 2), (82727, 2), (82728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum309 (mem413 Elkies28.K28Z035.datum309 hm0) ⟨82726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum310 (mem413 Elkies28.K28Z035.datum310 hm1) ⟨82727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum311 (mem413 Elkies28.K28Z035.datum311 hm2) ⟨82728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147485

namespace Row147486
local instance : Fact (Nat.Prime 1058773) := ⟨Elkies28.K28Z035.datum313.prime⟩
noncomputable def split : SplitData 1058773 where
  t0 := Elkies28.K28Z035.datum313.translatedRoot
  t1 := Elkies28.K28Z035.datum314.translatedRoot
  t2 := Elkies28.K28Z035.datum315.translatedRoot
  exponent := Elkies28.K28Z035.datum313.exponent
  root0 := Elkies28.K28Z035.datum313.root
  root1 := Elkies28.K28Z035.datum314.root
  root2 := Elkies28.K28Z035.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82730, by decide⟩ ⟨82731, by decide⟩ ⟨82732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147486) = [(82730, 2), (82731, 2), (82732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum313 (mem413 Elkies28.K28Z035.datum313 hm0) ⟨82730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum314 (mem413 Elkies28.K28Z035.datum314 hm1) ⟨82731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum315 (mem413 Elkies28.K28Z035.datum315 hm2) ⟨82732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147486

namespace Row147487
local instance : Fact (Nat.Prime 1058803) := ⟨Elkies28.K28Z035.datum317.prime⟩
noncomputable def split : SplitData 1058803 where
  t0 := Elkies28.K28Z035.datum317.translatedRoot
  t1 := Elkies28.K28Z035.datum318.translatedRoot
  t2 := Elkies28.K28Z035.datum319.translatedRoot
  exponent := Elkies28.K28Z035.datum317.exponent
  root0 := Elkies28.K28Z035.datum317.root
  root1 := Elkies28.K28Z035.datum318.root
  root2 := Elkies28.K28Z035.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82734, by decide⟩ ⟨82735, by decide⟩ ⟨82736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147487) = [(82734, 2), (82735, 2), (82736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum317 (mem413 Elkies28.K28Z035.datum317 hm0) ⟨82734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum318 (mem413 Elkies28.K28Z035.datum318 hm1) ⟨82735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum319 (mem413 Elkies28.K28Z035.datum319 hm2) ⟨82736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147487

namespace Row147488
local instance : Fact (Nat.Prime 1058983) := ⟨Elkies28.K28Z035.datum323.prime⟩
noncomputable def split : SplitData 1058983 where
  t0 := Elkies28.K28Z035.datum323.translatedRoot
  t1 := Elkies28.K28Z035.datum324.translatedRoot
  t2 := Elkies28.K28Z035.datum325.translatedRoot
  exponent := Elkies28.K28Z035.datum323.exponent
  root0 := Elkies28.K28Z035.datum323.root
  root1 := Elkies28.K28Z035.datum324.root
  root2 := Elkies28.K28Z035.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82740, by decide⟩ ⟨82741, by decide⟩ ⟨82742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147488) = [(82740, 2), (82741, 2), (82742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum323 (mem413 Elkies28.K28Z035.datum323 hm0) ⟨82740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum324 (mem413 Elkies28.K28Z035.datum324 hm1) ⟨82741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum325 (mem413 Elkies28.K28Z035.datum325 hm2) ⟨82742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147488

namespace Row147489
local instance : Fact (Nat.Prime 1059073) := ⟨Elkies28.K28Z035.datum332.prime⟩
noncomputable def split : SplitData 1059073 where
  t0 := Elkies28.K28Z035.datum332.translatedRoot
  t1 := Elkies28.K28Z035.datum333.translatedRoot
  t2 := Elkies28.K28Z035.datum334.translatedRoot
  exponent := Elkies28.K28Z035.datum332.exponent
  root0 := Elkies28.K28Z035.datum332.root
  root1 := Elkies28.K28Z035.datum333.root
  root2 := Elkies28.K28Z035.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82749, by decide⟩ ⟨82750, by decide⟩ ⟨82751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147489) = [(82749, 2), (82750, 2), (82751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum332 (mem413 Elkies28.K28Z035.datum332 hm0) ⟨82749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum333 (mem413 Elkies28.K28Z035.datum333 hm1) ⟨82750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum334 (mem413 Elkies28.K28Z035.datum334 hm2) ⟨82751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147489

namespace Row147490
local instance : Fact (Nat.Prime 1059217) := ⟨Elkies28.K28Z035.datum338.prime⟩
noncomputable def split : SplitData 1059217 where
  t0 := Elkies28.K28Z035.datum338.translatedRoot
  t1 := Elkies28.K28Z035.datum339.translatedRoot
  t2 := Elkies28.K28Z035.datum340.translatedRoot
  exponent := Elkies28.K28Z035.datum338.exponent
  root0 := Elkies28.K28Z035.datum338.root
  root1 := Elkies28.K28Z035.datum339.root
  root2 := Elkies28.K28Z035.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82755, by decide⟩ ⟨82756, by decide⟩ ⟨82757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147490) = [(82755, 2), (82756, 2), (82757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum338 (mem413 Elkies28.K28Z035.datum338 hm0) ⟨82755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum339 (mem413 Elkies28.K28Z035.datum339 hm1) ⟨82756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum340 (mem413 Elkies28.K28Z035.datum340 hm2) ⟨82757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147490

namespace Row147491
local instance : Fact (Nat.Prime 1059221) := ⟨Elkies28.K28Z035.datum341.prime⟩
noncomputable def split : SplitData 1059221 where
  t0 := Elkies28.K28Z035.datum341.translatedRoot
  t1 := Elkies28.K28Z035.datum342.translatedRoot
  t2 := Elkies28.K28Z035.datum343.translatedRoot
  exponent := Elkies28.K28Z035.datum341.exponent
  root0 := Elkies28.K28Z035.datum341.root
  root1 := Elkies28.K28Z035.datum342.root
  root2 := Elkies28.K28Z035.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82758, by decide⟩ ⟨82759, by decide⟩ ⟨82760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147491) = [(82758, 2), (82759, 2), (82760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum341 (mem413 Elkies28.K28Z035.datum341 hm0) ⟨82758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum342 (mem413 Elkies28.K28Z035.datum342 hm1) ⟨82759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum343 (mem413 Elkies28.K28Z035.datum343 hm2) ⟨82760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147491

namespace Row147492
local instance : Fact (Nat.Prime 1059251) := ⟨Elkies28.K28Z035.datum344.prime⟩
noncomputable def split : SplitData 1059251 where
  t0 := Elkies28.K28Z035.datum344.translatedRoot
  t1 := Elkies28.K28Z035.datum345.translatedRoot
  t2 := Elkies28.K28Z035.datum346.translatedRoot
  exponent := Elkies28.K28Z035.datum344.exponent
  root0 := Elkies28.K28Z035.datum344.root
  root1 := Elkies28.K28Z035.datum345.root
  root2 := Elkies28.K28Z035.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82761, by decide⟩ ⟨82762, by decide⟩ ⟨82763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147492) = [(82761, 2), (82762, 2), (82763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum344 (mem413 Elkies28.K28Z035.datum344 hm0) ⟨82761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum345 (mem413 Elkies28.K28Z035.datum345 hm1) ⟨82762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum346 (mem413 Elkies28.K28Z035.datum346 hm2) ⟨82763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147492

namespace Row147493
local instance : Fact (Nat.Prime 1059257) := ⟨Elkies28.K28Z035.datum347.prime⟩
noncomputable def split : SplitData 1059257 where
  t0 := Elkies28.K28Z035.datum347.translatedRoot
  t1 := Elkies28.K28Z035.datum348.translatedRoot
  t2 := Elkies28.K28Z035.datum349.translatedRoot
  exponent := Elkies28.K28Z035.datum347.exponent
  root0 := Elkies28.K28Z035.datum347.root
  root1 := Elkies28.K28Z035.datum348.root
  root2 := Elkies28.K28Z035.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82764, by decide⟩ ⟨82765, by decide⟩ ⟨82766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147493) = [(82764, 2), (82765, 2), (82766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum347 (mem413 Elkies28.K28Z035.datum347 hm0) ⟨82764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum348 (mem413 Elkies28.K28Z035.datum348 hm1) ⟨82765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum349 (mem413 Elkies28.K28Z035.datum349 hm2) ⟨82766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147493

namespace Row147494
local instance : Fact (Nat.Prime 1059263) := ⟨Elkies28.K28Z035.datum351.prime⟩
noncomputable def split : SplitData 1059263 where
  t0 := Elkies28.K28Z035.datum351.translatedRoot
  t1 := Elkies28.K28Z035.datum352.translatedRoot
  t2 := Elkies28.K28Z035.datum353.translatedRoot
  exponent := Elkies28.K28Z035.datum351.exponent
  root0 := Elkies28.K28Z035.datum351.root
  root1 := Elkies28.K28Z035.datum352.root
  root2 := Elkies28.K28Z035.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82768, by decide⟩ ⟨82769, by decide⟩ ⟨82770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147494) = [(82768, 2), (82769, 2), (82770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum351 (mem413 Elkies28.K28Z035.datum351 hm0) ⟨82768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum352 (mem413 Elkies28.K28Z035.datum352 hm1) ⟨82769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum353 (mem413 Elkies28.K28Z035.datum353 hm2) ⟨82770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147494

namespace Row147495
local instance : Fact (Nat.Prime 1059323) := ⟨Elkies28.K28Z035.datum357.prime⟩
noncomputable def split : SplitData 1059323 where
  t0 := Elkies28.K28Z035.datum357.translatedRoot
  t1 := Elkies28.K28Z035.datum358.translatedRoot
  t2 := Elkies28.K28Z035.datum359.translatedRoot
  exponent := Elkies28.K28Z035.datum357.exponent
  root0 := Elkies28.K28Z035.datum357.root
  root1 := Elkies28.K28Z035.datum358.root
  root2 := Elkies28.K28Z035.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82774, by decide⟩ ⟨82775, by decide⟩ ⟨82776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147495) = [(82774, 2), (82775, 2), (82776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum357 (mem413 Elkies28.K28Z035.datum357 hm0) ⟨82774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum358 (mem413 Elkies28.K28Z035.datum358 hm1) ⟨82775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum359 (mem413 Elkies28.K28Z035.datum359 hm2) ⟨82776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147495

namespace Row147496
local instance : Fact (Nat.Prime 1059349) := ⟨Elkies28.K28Z035.datum361.prime⟩
noncomputable def split : SplitData 1059349 where
  t0 := Elkies28.K28Z035.datum361.translatedRoot
  t1 := Elkies28.K28Z035.datum362.translatedRoot
  t2 := Elkies28.K28Z035.datum363.translatedRoot
  exponent := Elkies28.K28Z035.datum361.exponent
  root0 := Elkies28.K28Z035.datum361.root
  root1 := Elkies28.K28Z035.datum362.root
  root2 := Elkies28.K28Z035.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82778, by decide⟩ ⟨82779, by decide⟩ ⟨82780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147496) = [(82778, 2), (82779, 2), (82780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum361 (mem413 Elkies28.K28Z035.datum361 hm0) ⟨82778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum362 (mem413 Elkies28.K28Z035.datum362 hm1) ⟨82779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum363 (mem413 Elkies28.K28Z035.datum363 hm2) ⟨82780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147496

namespace Row147497
local instance : Fact (Nat.Prime 1059547) := ⟨Elkies28.K28Z035.datum369.prime⟩
noncomputable def split : SplitData 1059547 where
  t0 := Elkies28.K28Z035.datum369.translatedRoot
  t1 := Elkies28.K28Z035.datum370.translatedRoot
  t2 := Elkies28.K28Z035.datum371.translatedRoot
  exponent := Elkies28.K28Z035.datum369.exponent
  root0 := Elkies28.K28Z035.datum369.root
  root1 := Elkies28.K28Z035.datum370.root
  root2 := Elkies28.K28Z035.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82786, by decide⟩ ⟨82787, by decide⟩ ⟨82788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147497) = [(82786, 2), (82787, 2), (82788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum369 (mem413 Elkies28.K28Z035.datum369 hm0) ⟨82786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum370 (mem413 Elkies28.K28Z035.datum370 hm1) ⟨82787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum371 (mem413 Elkies28.K28Z035.datum371 hm2) ⟨82788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147497

namespace Row147498
local instance : Fact (Nat.Prime 1059671) := ⟨Elkies28.K28Z035.datum374.prime⟩
noncomputable def split : SplitData 1059671 where
  t0 := Elkies28.K28Z035.datum374.translatedRoot
  t1 := Elkies28.K28Z035.datum375.translatedRoot
  t2 := Elkies28.K28Z035.datum376.translatedRoot
  exponent := Elkies28.K28Z035.datum374.exponent
  root0 := Elkies28.K28Z035.datum374.root
  root1 := Elkies28.K28Z035.datum375.root
  root2 := Elkies28.K28Z035.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82791, by decide⟩ ⟨82792, by decide⟩ ⟨82793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147498) = [(82791, 2), (82792, 2), (82793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum374 (mem413 Elkies28.K28Z035.datum374 hm0) ⟨82791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum375 (mem413 Elkies28.K28Z035.datum375 hm1) ⟨82792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum376 (mem413 Elkies28.K28Z035.datum376 hm2) ⟨82793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147498

namespace Row147499
local instance : Fact (Nat.Prime 1059713) := ⟨Elkies28.K28Z035.datum380.prime⟩
noncomputable def split : SplitData 1059713 where
  t0 := Elkies28.K28Z035.datum380.translatedRoot
  t1 := Elkies28.K28Z035.datum381.translatedRoot
  t2 := Elkies28.K28Z035.datum382.translatedRoot
  exponent := Elkies28.K28Z035.datum380.exponent
  root0 := Elkies28.K28Z035.datum380.root
  root1 := Elkies28.K28Z035.datum381.root
  root2 := Elkies28.K28Z035.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82797, by decide⟩ ⟨82798, by decide⟩ ⟨82799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147499) = [(82797, 2), (82798, 2), (82799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ Elkies28.K28C413.rawData := by simp [Elkies28.K28C413.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum380 (mem413 Elkies28.K28Z035.datum380 hm0) ⟨82797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum381 (mem413 Elkies28.K28Z035.datum381 hm1) ⟨82798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum382 (mem413 Elkies28.K28Z035.datum382 hm2) ⟨82799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147499

namespace Row147500
local instance : Fact (Nat.Prime 1059893) := ⟨Elkies28.K28Z035.datum391.prime⟩
noncomputable def split : SplitData 1059893 where
  t0 := Elkies28.K28Z035.datum391.translatedRoot
  t1 := Elkies28.K28Z035.datum392.translatedRoot
  t2 := Elkies28.K28Z035.datum393.translatedRoot
  exponent := Elkies28.K28Z035.datum391.exponent
  root0 := Elkies28.K28Z035.datum391.root
  root1 := Elkies28.K28Z035.datum392.root
  root2 := Elkies28.K28Z035.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82808, by decide⟩ ⟨82809, by decide⟩ ⟨82810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147500) = [(82808, 2), (82809, 2), (82810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum391 (mem414 Elkies28.K28Z035.datum391 hm0) ⟨82808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum392 (mem414 Elkies28.K28Z035.datum392 hm1) ⟨82809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum393 (mem414 Elkies28.K28Z035.datum393 hm2) ⟨82810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147500

namespace Row147501
local instance : Fact (Nat.Prime 1060043) := ⟨Elkies28.K28Z035.datum401.prime⟩
noncomputable def split : SplitData 1060043 where
  t0 := Elkies28.K28Z035.datum401.translatedRoot
  t1 := Elkies28.K28Z035.datum402.translatedRoot
  t2 := Elkies28.K28Z035.datum403.translatedRoot
  exponent := Elkies28.K28Z035.datum401.exponent
  root0 := Elkies28.K28Z035.datum401.root
  root1 := Elkies28.K28Z035.datum402.root
  root2 := Elkies28.K28Z035.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82818, by decide⟩ ⟨82819, by decide⟩ ⟨82820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147501) = [(82818, 2), (82819, 2), (82820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum401 (mem414 Elkies28.K28Z035.datum401 hm0) ⟨82818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum402 (mem414 Elkies28.K28Z035.datum402 hm1) ⟨82819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum403 (mem414 Elkies28.K28Z035.datum403 hm2) ⟨82820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147501

namespace Row147502
local instance : Fact (Nat.Prime 1060237) := ⟨Elkies28.K28Z035.datum411.prime⟩
noncomputable def split : SplitData 1060237 where
  t0 := Elkies28.K28Z035.datum411.translatedRoot
  t1 := Elkies28.K28Z035.datum412.translatedRoot
  t2 := Elkies28.K28Z035.datum413.translatedRoot
  exponent := Elkies28.K28Z035.datum411.exponent
  root0 := Elkies28.K28Z035.datum411.root
  root1 := Elkies28.K28Z035.datum412.root
  root2 := Elkies28.K28Z035.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82828, by decide⟩ ⟨82829, by decide⟩ ⟨82830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147502) = [(82828, 2), (82829, 2), (82830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum411 (mem414 Elkies28.K28Z035.datum411 hm0) ⟨82828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum412 (mem414 Elkies28.K28Z035.datum412 hm1) ⟨82829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum413 (mem414 Elkies28.K28Z035.datum413 hm2) ⟨82830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147502

namespace Row147503
local instance : Fact (Nat.Prime 1060361) := ⟨Elkies28.K28Z035.datum421.prime⟩
noncomputable def split : SplitData 1060361 where
  t0 := Elkies28.K28Z035.datum421.translatedRoot
  t1 := Elkies28.K28Z035.datum422.translatedRoot
  t2 := Elkies28.K28Z035.datum423.translatedRoot
  exponent := Elkies28.K28Z035.datum421.exponent
  root0 := Elkies28.K28Z035.datum421.root
  root1 := Elkies28.K28Z035.datum422.root
  root2 := Elkies28.K28Z035.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82838, by decide⟩ ⟨82839, by decide⟩ ⟨82840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147503) = [(82838, 2), (82839, 2), (82840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum421 (mem414 Elkies28.K28Z035.datum421 hm0) ⟨82838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum422 (mem414 Elkies28.K28Z035.datum422 hm1) ⟨82839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum423 (mem414 Elkies28.K28Z035.datum423 hm2) ⟨82840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147503

namespace Row147504
local instance : Fact (Nat.Prime 1060391) := ⟨Elkies28.K28Z035.datum425.prime⟩
noncomputable def split : SplitData 1060391 where
  t0 := Elkies28.K28Z035.datum425.translatedRoot
  t1 := Elkies28.K28Z035.datum426.translatedRoot
  t2 := Elkies28.K28Z035.datum427.translatedRoot
  exponent := Elkies28.K28Z035.datum425.exponent
  root0 := Elkies28.K28Z035.datum425.root
  root1 := Elkies28.K28Z035.datum426.root
  root2 := Elkies28.K28Z035.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82842, by decide⟩ ⟨82843, by decide⟩ ⟨82844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147504) = [(82842, 2), (82843, 2), (82844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum425 (mem414 Elkies28.K28Z035.datum425 hm0) ⟨82842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum426 (mem414 Elkies28.K28Z035.datum426 hm1) ⟨82843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum427 (mem414 Elkies28.K28Z035.datum427 hm2) ⟨82844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147504

namespace Row147505
local instance : Fact (Nat.Prime 1060427) := ⟨Elkies28.K28Z035.datum430.prime⟩
noncomputable def split : SplitData 1060427 where
  t0 := Elkies28.K28Z035.datum430.translatedRoot
  t1 := Elkies28.K28Z035.datum431.translatedRoot
  t2 := Elkies28.K28Z035.datum432.translatedRoot
  exponent := Elkies28.K28Z035.datum430.exponent
  root0 := Elkies28.K28Z035.datum430.root
  root1 := Elkies28.K28Z035.datum431.root
  root2 := Elkies28.K28Z035.datum432.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82847, by decide⟩ ⟨82848, by decide⟩ ⟨82849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147505) = [(82847, 2), (82848, 2), (82849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum430 (mem414 Elkies28.K28Z035.datum430 hm0) ⟨82847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum431 (mem414 Elkies28.K28Z035.datum431 hm1) ⟨82848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum432 (mem414 Elkies28.K28Z035.datum432 hm2) ⟨82849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147505

namespace Row147506
local instance : Fact (Nat.Prime 1060441) := ⟨Elkies28.K28Z035.datum433.prime⟩
noncomputable def split : SplitData 1060441 where
  t0 := Elkies28.K28Z035.datum433.translatedRoot
  t1 := Elkies28.K28Z035.datum434.translatedRoot
  t2 := Elkies28.K28Z035.datum435.translatedRoot
  exponent := Elkies28.K28Z035.datum433.exponent
  root0 := Elkies28.K28Z035.datum433.root
  root1 := Elkies28.K28Z035.datum434.root
  root2 := Elkies28.K28Z035.datum435.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82850, by decide⟩ ⟨82851, by decide⟩ ⟨82852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147506) = [(82850, 2), (82851, 2), (82852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum433 (mem414 Elkies28.K28Z035.datum433 hm0) ⟨82850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum434 (mem414 Elkies28.K28Z035.datum434 hm1) ⟨82851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum435 (mem414 Elkies28.K28Z035.datum435 hm2) ⟨82852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147506

namespace Row147507
local instance : Fact (Nat.Prime 1060721) := ⟨Elkies28.K28Z035.datum446.prime⟩
noncomputable def split : SplitData 1060721 where
  t0 := Elkies28.K28Z035.datum446.translatedRoot
  t1 := Elkies28.K28Z035.datum447.translatedRoot
  t2 := Elkies28.K28Z035.datum448.translatedRoot
  exponent := Elkies28.K28Z035.datum446.exponent
  root0 := Elkies28.K28Z035.datum446.root
  root1 := Elkies28.K28Z035.datum447.root
  root2 := Elkies28.K28Z035.datum448.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82863, by decide⟩ ⟨82864, by decide⟩ ⟨82865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147507) = [(82863, 2), (82864, 2), (82865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum446 (mem414 Elkies28.K28Z035.datum446 hm0) ⟨82863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum447 (mem414 Elkies28.K28Z035.datum447 hm1) ⟨82864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum448 (mem414 Elkies28.K28Z035.datum448 hm2) ⟨82865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147507

namespace Row147508
local instance : Fact (Nat.Prime 1060747) := ⟨Elkies28.K28Z035.datum450.prime⟩
noncomputable def split : SplitData 1060747 where
  t0 := Elkies28.K28Z035.datum450.translatedRoot
  t1 := Elkies28.K28Z035.datum451.translatedRoot
  t2 := Elkies28.K28Z035.datum452.translatedRoot
  exponent := Elkies28.K28Z035.datum450.exponent
  root0 := Elkies28.K28Z035.datum450.root
  root1 := Elkies28.K28Z035.datum451.root
  root2 := Elkies28.K28Z035.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82867, by decide⟩ ⟨82868, by decide⟩ ⟨82869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147508) = [(82867, 2), (82868, 2), (82869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum450 (mem414 Elkies28.K28Z035.datum450 hm0) ⟨82867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum451 (mem414 Elkies28.K28Z035.datum451 hm1) ⟨82868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum452 (mem414 Elkies28.K28Z035.datum452 hm2) ⟨82869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147508

namespace Row147509
local instance : Fact (Nat.Prime 1060949) := ⟨Elkies28.K28Z035.datum457.prime⟩
noncomputable def split : SplitData 1060949 where
  t0 := Elkies28.K28Z035.datum457.translatedRoot
  t1 := Elkies28.K28Z035.datum458.translatedRoot
  t2 := Elkies28.K28Z035.datum459.translatedRoot
  exponent := Elkies28.K28Z035.datum457.exponent
  root0 := Elkies28.K28Z035.datum457.root
  root1 := Elkies28.K28Z035.datum458.root
  root2 := Elkies28.K28Z035.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82874, by decide⟩ ⟨82875, by decide⟩ ⟨82876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147509) = [(82874, 2), (82875, 2), (82876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum457 (mem414 Elkies28.K28Z035.datum457 hm0) ⟨82874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum458 (mem414 Elkies28.K28Z035.datum458 hm1) ⟨82875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum459 (mem414 Elkies28.K28Z035.datum459 hm2) ⟨82876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147509

namespace Row147510
local instance : Fact (Nat.Prime 1060963) := ⟨Elkies28.K28Z035.datum460.prime⟩
noncomputable def split : SplitData 1060963 where
  t0 := Elkies28.K28Z035.datum460.translatedRoot
  t1 := Elkies28.K28Z035.datum461.translatedRoot
  t2 := Elkies28.K28Z035.datum462.translatedRoot
  exponent := Elkies28.K28Z035.datum460.exponent
  root0 := Elkies28.K28Z035.datum460.root
  root1 := Elkies28.K28Z035.datum461.root
  root2 := Elkies28.K28Z035.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82877, by decide⟩ ⟨82878, by decide⟩ ⟨82879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147510) = [(82877, 2), (82878, 2), (82879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum460 (mem414 Elkies28.K28Z035.datum460 hm0) ⟨82877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum461 (mem414 Elkies28.K28Z035.datum461 hm1) ⟨82878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum462 (mem414 Elkies28.K28Z035.datum462 hm2) ⟨82879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147510

namespace Row147511
local instance : Fact (Nat.Prime 1060981) := ⟨Elkies28.K28Z035.datum463.prime⟩
noncomputable def split : SplitData 1060981 where
  t0 := Elkies28.K28Z035.datum463.translatedRoot
  t1 := Elkies28.K28Z035.datum464.translatedRoot
  t2 := Elkies28.K28Z035.datum465.translatedRoot
  exponent := Elkies28.K28Z035.datum463.exponent
  root0 := Elkies28.K28Z035.datum463.root
  root1 := Elkies28.K28Z035.datum464.root
  root2 := Elkies28.K28Z035.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82880, by decide⟩ ⟨82881, by decide⟩ ⟨82882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147511) = [(82880, 2), (82881, 2), (82882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum463 (mem414 Elkies28.K28Z035.datum463 hm0) ⟨82880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum464 (mem414 Elkies28.K28Z035.datum464 hm1) ⟨82881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum465 (mem414 Elkies28.K28Z035.datum465 hm2) ⟨82882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147511

namespace Row147512
local instance : Fact (Nat.Prime 1061149) := ⟨Elkies28.K28Z035.datum478.prime⟩
noncomputable def split : SplitData 1061149 where
  t0 := Elkies28.K28Z035.datum478.translatedRoot
  t1 := Elkies28.K28Z035.datum479.translatedRoot
  t2 := Elkies28.K28Z035.datum480.translatedRoot
  exponent := Elkies28.K28Z035.datum478.exponent
  root0 := Elkies28.K28Z035.datum478.root
  root1 := Elkies28.K28Z035.datum479.root
  root2 := Elkies28.K28Z035.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82895, by decide⟩ ⟨82896, by decide⟩ ⟨82897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147512) = [(82895, 2), (82896, 2), (82897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum478 (mem414 Elkies28.K28Z035.datum478 hm0) ⟨82895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum479 (mem414 Elkies28.K28Z035.datum479 hm1) ⟨82896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum480 (mem414 Elkies28.K28Z035.datum480 hm2) ⟨82897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147512

namespace Row147513
local instance : Fact (Nat.Prime 1061189) := ⟨Elkies28.K28Z035.datum482.prime⟩
noncomputable def split : SplitData 1061189 where
  t0 := Elkies28.K28Z035.datum482.translatedRoot
  t1 := Elkies28.K28Z035.datum483.translatedRoot
  t2 := Elkies28.K28Z035.datum484.translatedRoot
  exponent := Elkies28.K28Z035.datum482.exponent
  root0 := Elkies28.K28Z035.datum482.root
  root1 := Elkies28.K28Z035.datum483.root
  root2 := Elkies28.K28Z035.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82899, by decide⟩ ⟨82900, by decide⟩ ⟨82901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147513) = [(82899, 2), (82900, 2), (82901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum482 (mem414 Elkies28.K28Z035.datum482 hm0) ⟨82899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum483 (mem414 Elkies28.K28Z035.datum483 hm1) ⟨82900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum484 (mem414 Elkies28.K28Z035.datum484 hm2) ⟨82901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147513

namespace Row147514
local instance : Fact (Nat.Prime 1061287) := ⟨Elkies28.K28Z035.datum488.prime⟩
noncomputable def split : SplitData 1061287 where
  t0 := Elkies28.K28Z035.datum488.translatedRoot
  t1 := Elkies28.K28Z035.datum489.translatedRoot
  t2 := Elkies28.K28Z035.datum490.translatedRoot
  exponent := Elkies28.K28Z035.datum488.exponent
  root0 := Elkies28.K28Z035.datum488.root
  root1 := Elkies28.K28Z035.datum489.root
  root2 := Elkies28.K28Z035.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82905, by decide⟩ ⟨82906, by decide⟩ ⟨82907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147514) = [(82905, 2), (82906, 2), (82907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum488 (mem414 Elkies28.K28Z035.datum488 hm0) ⟨82905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum489 (mem414 Elkies28.K28Z035.datum489 hm1) ⟨82906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum490 (mem414 Elkies28.K28Z035.datum490 hm2) ⟨82907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147514

namespace Row147515
local instance : Fact (Nat.Prime 1061317) := ⟨Elkies28.K28Z035.datum492.prime⟩
noncomputable def split : SplitData 1061317 where
  t0 := Elkies28.K28Z035.datum492.translatedRoot
  t1 := Elkies28.K28Z035.datum493.translatedRoot
  t2 := Elkies28.K28Z035.datum494.translatedRoot
  exponent := Elkies28.K28Z035.datum492.exponent
  root0 := Elkies28.K28Z035.datum492.root
  root1 := Elkies28.K28Z035.datum493.root
  root2 := Elkies28.K28Z035.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82909, by decide⟩ ⟨82910, by decide⟩ ⟨82911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147515) = [(82909, 2), (82910, 2), (82911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum492 (mem414 Elkies28.K28Z035.datum492 hm0) ⟨82909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum493 (mem414 Elkies28.K28Z035.datum493 hm1) ⟨82910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum494 (mem414 Elkies28.K28Z035.datum494 hm2) ⟨82911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147515

namespace Row147516
local instance : Fact (Nat.Prime 1061377) := ⟨Elkies28.K28Z035.datum497.prime⟩
noncomputable def split : SplitData 1061377 where
  t0 := Elkies28.K28Z035.datum497.translatedRoot
  t1 := Elkies28.K28Z035.datum498.translatedRoot
  t2 := Elkies28.K28Z035.datum499.translatedRoot
  exponent := Elkies28.K28Z035.datum497.exponent
  root0 := Elkies28.K28Z035.datum497.root
  root1 := Elkies28.K28Z035.datum498.root
  root2 := Elkies28.K28Z035.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82914, by decide⟩ ⟨82915, by decide⟩ ⟨82916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147516) = [(82914, 2), (82915, 2), (82916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum497 (mem414 Elkies28.K28Z035.datum497 hm0) ⟨82914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum498 (mem414 Elkies28.K28Z035.datum498 hm1) ⟨82915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum499 (mem414 Elkies28.K28Z035.datum499 hm2) ⟨82916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147516

namespace Row147517
local instance : Fact (Nat.Prime 1061393) := ⟨Elkies28.K28Z035.datum500.prime⟩
noncomputable def split : SplitData 1061393 where
  t0 := Elkies28.K28Z035.datum500.translatedRoot
  t1 := Elkies28.K28Z035.datum501.translatedRoot
  t2 := Elkies28.K28Z035.datum502.translatedRoot
  exponent := Elkies28.K28Z035.datum500.exponent
  root0 := Elkies28.K28Z035.datum500.root
  root1 := Elkies28.K28Z035.datum501.root
  root2 := Elkies28.K28Z035.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82917, by decide⟩ ⟨82918, by decide⟩ ⟨82919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147517) = [(82917, 2), (82918, 2), (82919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum500 (mem414 Elkies28.K28Z035.datum500 hm0) ⟨82917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum501 (mem414 Elkies28.K28Z035.datum501 hm1) ⟨82918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum502 (mem414 Elkies28.K28Z035.datum502 hm2) ⟨82919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147517

namespace Row147518
local instance : Fact (Nat.Prime 1061407) := ⟨Elkies28.K28Z035.datum503.prime⟩
noncomputable def split : SplitData 1061407 where
  t0 := Elkies28.K28Z035.datum503.translatedRoot
  t1 := Elkies28.K28Z035.datum504.translatedRoot
  t2 := Elkies28.K28Z035.datum505.translatedRoot
  exponent := Elkies28.K28Z035.datum503.exponent
  root0 := Elkies28.K28Z035.datum503.root
  root1 := Elkies28.K28Z035.datum504.root
  root2 := Elkies28.K28Z035.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82920, by decide⟩ ⟨82921, by decide⟩ ⟨82922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147518) = [(82920, 2), (82921, 2), (82922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum503 (mem414 Elkies28.K28Z035.datum503 hm0) ⟨82920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum504 (mem414 Elkies28.K28Z035.datum504 hm1) ⟨82921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum505 (mem414 Elkies28.K28Z035.datum505 hm2) ⟨82922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147518

namespace Row147519
local instance : Fact (Nat.Prime 1061623) := ⟨Elkies28.K28Z035.datum516.prime⟩
noncomputable def split : SplitData 1061623 where
  t0 := Elkies28.K28Z035.datum516.translatedRoot
  t1 := Elkies28.K28Z035.datum517.translatedRoot
  t2 := Elkies28.K28Z035.datum518.translatedRoot
  exponent := Elkies28.K28Z035.datum516.exponent
  root0 := Elkies28.K28Z035.datum516.root
  root1 := Elkies28.K28Z035.datum517.root
  root2 := Elkies28.K28Z035.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82933, by decide⟩ ⟨82934, by decide⟩ ⟨82935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147519) = [(82933, 2), (82934, 2), (82935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum516 (mem414 Elkies28.K28Z035.datum516 hm0) ⟨82933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum517 (mem414 Elkies28.K28Z035.datum517 hm1) ⟨82934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum518 (mem414 Elkies28.K28Z035.datum518 hm2) ⟨82935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147519

namespace Row147520
local instance : Fact (Nat.Prime 1061629) := ⟨Elkies28.K28Z035.datum519.prime⟩
noncomputable def split : SplitData 1061629 where
  t0 := Elkies28.K28Z035.datum519.translatedRoot
  t1 := Elkies28.K28Z035.datum520.translatedRoot
  t2 := Elkies28.K28Z035.datum521.translatedRoot
  exponent := Elkies28.K28Z035.datum519.exponent
  root0 := Elkies28.K28Z035.datum519.root
  root1 := Elkies28.K28Z035.datum520.root
  root2 := Elkies28.K28Z035.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82936, by decide⟩ ⟨82937, by decide⟩ ⟨82938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147520) = [(82936, 2), (82937, 2), (82938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum519 (mem414 Elkies28.K28Z035.datum519 hm0) ⟨82936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum520 (mem414 Elkies28.K28Z035.datum520 hm1) ⟨82937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum521 (mem414 Elkies28.K28Z035.datum521 hm2) ⟨82938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147520

namespace Row147521
local instance : Fact (Nat.Prime 1061759) := ⟨Elkies28.K28Z035.datum527.prime⟩
noncomputable def split : SplitData 1061759 where
  t0 := Elkies28.K28Z035.datum527.translatedRoot
  t1 := Elkies28.K28Z035.datum528.translatedRoot
  t2 := Elkies28.K28Z035.datum529.translatedRoot
  exponent := Elkies28.K28Z035.datum527.exponent
  root0 := Elkies28.K28Z035.datum527.root
  root1 := Elkies28.K28Z035.datum528.root
  root2 := Elkies28.K28Z035.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82944, by decide⟩ ⟨82945, by decide⟩ ⟨82946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147521) = [(82944, 2), (82945, 2), (82946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum527 (mem414 Elkies28.K28Z035.datum527 hm0) ⟨82944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum528 (mem414 Elkies28.K28Z035.datum528 hm1) ⟨82945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum529 (mem414 Elkies28.K28Z035.datum529 hm2) ⟨82946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147521

namespace Row147522
local instance : Fact (Nat.Prime 1061911) := ⟨Elkies28.K28Z035.datum537.prime⟩
noncomputable def split : SplitData 1061911 where
  t0 := Elkies28.K28Z035.datum537.translatedRoot
  t1 := Elkies28.K28Z035.datum538.translatedRoot
  t2 := Elkies28.K28Z035.datum539.translatedRoot
  exponent := Elkies28.K28Z035.datum537.exponent
  root0 := Elkies28.K28Z035.datum537.root
  root1 := Elkies28.K28Z035.datum538.root
  root2 := Elkies28.K28Z035.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82954, by decide⟩ ⟨82955, by decide⟩ ⟨82956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147522) = [(82954, 2), (82955, 2), (82956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum537 (mem414 Elkies28.K28Z035.datum537 hm0) ⟨82954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum538 (mem414 Elkies28.K28Z035.datum538 hm1) ⟨82955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum539 (mem414 Elkies28.K28Z035.datum539 hm2) ⟨82956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147522

namespace Row147523
local instance : Fact (Nat.Prime 1061959) := ⟨Elkies28.K28Z035.datum540.prime⟩
noncomputable def split : SplitData 1061959 where
  t0 := Elkies28.K28Z035.datum540.translatedRoot
  t1 := Elkies28.K28Z035.datum541.translatedRoot
  t2 := Elkies28.K28Z035.datum542.translatedRoot
  exponent := Elkies28.K28Z035.datum540.exponent
  root0 := Elkies28.K28Z035.datum540.root
  root1 := Elkies28.K28Z035.datum541.root
  root2 := Elkies28.K28Z035.datum542.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82957, by decide⟩ ⟨82958, by decide⟩ ⟨82959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147523) = [(82957, 2), (82958, 2), (82959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum540 (mem414 Elkies28.K28Z035.datum540 hm0) ⟨82957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum541 (mem414 Elkies28.K28Z035.datum541 hm1) ⟨82958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum542 (mem414 Elkies28.K28Z035.datum542 hm2) ⟨82959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147523

namespace Row147524
local instance : Fact (Nat.Prime 1062001) := ⟨Elkies28.K28Z035.datum544.prime⟩
noncomputable def split : SplitData 1062001 where
  t0 := Elkies28.K28Z035.datum544.translatedRoot
  t1 := Elkies28.K28Z035.datum545.translatedRoot
  t2 := Elkies28.K28Z035.datum546.translatedRoot
  exponent := Elkies28.K28Z035.datum544.exponent
  root0 := Elkies28.K28Z035.datum544.root
  root1 := Elkies28.K28Z035.datum545.root
  root2 := Elkies28.K28Z035.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82961, by decide⟩ ⟨82962, by decide⟩ ⟨82963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147524) = [(82961, 2), (82962, 2), (82963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum544 (mem414 Elkies28.K28Z035.datum544 hm0) ⟨82961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum545 (mem414 Elkies28.K28Z035.datum545 hm1) ⟨82962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum546 (mem414 Elkies28.K28Z035.datum546 hm2) ⟨82963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147524

namespace Row147525
local instance : Fact (Nat.Prime 1062073) := ⟨Elkies28.K28Z035.datum548.prime⟩
noncomputable def split : SplitData 1062073 where
  t0 := Elkies28.K28Z035.datum548.translatedRoot
  t1 := Elkies28.K28Z035.datum549.translatedRoot
  t2 := Elkies28.K28Z035.datum550.translatedRoot
  exponent := Elkies28.K28Z035.datum548.exponent
  root0 := Elkies28.K28Z035.datum548.root
  root1 := Elkies28.K28Z035.datum549.root
  root2 := Elkies28.K28Z035.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82965, by decide⟩ ⟨82966, by decide⟩ ⟨82967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147525) = [(82965, 2), (82966, 2), (82967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum548 (mem414 Elkies28.K28Z035.datum548 hm0) ⟨82965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum549 (mem414 Elkies28.K28Z035.datum549 hm1) ⟨82966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum550 (mem414 Elkies28.K28Z035.datum550 hm2) ⟨82967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147525

namespace Row147526
local instance : Fact (Nat.Prime 1062197) := ⟨Elkies28.K28Z035.datum553.prime⟩
noncomputable def split : SplitData 1062197 where
  t0 := Elkies28.K28Z035.datum553.translatedRoot
  t1 := Elkies28.K28Z035.datum554.translatedRoot
  t2 := Elkies28.K28Z035.datum555.translatedRoot
  exponent := Elkies28.K28Z035.datum553.exponent
  root0 := Elkies28.K28Z035.datum553.root
  root1 := Elkies28.K28Z035.datum554.root
  root2 := Elkies28.K28Z035.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82970, by decide⟩ ⟨82971, by decide⟩ ⟨82972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147526) = [(82970, 2), (82971, 2), (82972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum553 (mem414 Elkies28.K28Z035.datum553 hm0) ⟨82970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum554 (mem414 Elkies28.K28Z035.datum554 hm1) ⟨82971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum555 (mem414 Elkies28.K28Z035.datum555 hm2) ⟨82972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147526

namespace Row147527
local instance : Fact (Nat.Prime 1062251) := ⟨Elkies28.K28Z035.datum556.prime⟩
noncomputable def split : SplitData 1062251 where
  t0 := Elkies28.K28Z035.datum556.translatedRoot
  t1 := Elkies28.K28Z035.datum557.translatedRoot
  t2 := Elkies28.K28Z035.datum558.translatedRoot
  exponent := Elkies28.K28Z035.datum556.exponent
  root0 := Elkies28.K28Z035.datum556.root
  root1 := Elkies28.K28Z035.datum557.root
  root2 := Elkies28.K28Z035.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82973, by decide⟩ ⟨82974, by decide⟩ ⟨82975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147527) = [(82973, 2), (82974, 2), (82975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum556 (mem414 Elkies28.K28Z035.datum556 hm0) ⟨82973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum557 (mem414 Elkies28.K28Z035.datum557 hm1) ⟨82974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum558 (mem414 Elkies28.K28Z035.datum558 hm2) ⟨82975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147527

namespace Row147528
local instance : Fact (Nat.Prime 1062379) := ⟨Elkies28.K28Z035.datum564.prime⟩
noncomputable def split : SplitData 1062379 where
  t0 := Elkies28.K28Z035.datum564.translatedRoot
  t1 := Elkies28.K28Z035.datum565.translatedRoot
  t2 := Elkies28.K28Z035.datum566.translatedRoot
  exponent := Elkies28.K28Z035.datum564.exponent
  root0 := Elkies28.K28Z035.datum564.root
  root1 := Elkies28.K28Z035.datum565.root
  root2 := Elkies28.K28Z035.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82981, by decide⟩ ⟨82982, by decide⟩ ⟨82983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147528) = [(82981, 2), (82982, 2), (82983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum564 (mem414 Elkies28.K28Z035.datum564 hm0) ⟨82981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum565 (mem414 Elkies28.K28Z035.datum565 hm1) ⟨82982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum566 (mem414 Elkies28.K28Z035.datum566 hm2) ⟨82983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147528

namespace Row147529
local instance : Fact (Nat.Prime 1062599) := ⟨Elkies28.K28Z035.datum574.prime⟩
noncomputable def split : SplitData 1062599 where
  t0 := Elkies28.K28Z035.datum574.translatedRoot
  t1 := Elkies28.K28Z035.datum575.translatedRoot
  t2 := Elkies28.K28Z035.datum576.translatedRoot
  exponent := Elkies28.K28Z035.datum574.exponent
  root0 := Elkies28.K28Z035.datum574.root
  root1 := Elkies28.K28Z035.datum575.root
  root2 := Elkies28.K28Z035.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82991, by decide⟩ ⟨82992, by decide⟩ ⟨82993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147529) = [(82991, 2), (82992, 2), (82993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum574 (mem414 Elkies28.K28Z035.datum574 hm0) ⟨82991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum575 (mem414 Elkies28.K28Z035.datum575 hm1) ⟨82992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum576 (mem414 Elkies28.K28Z035.datum576 hm2) ⟨82993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147529

namespace Row147530
local instance : Fact (Nat.Prime 1062697) := ⟨Elkies28.K28Z035.datum581.prime⟩
noncomputable def split : SplitData 1062697 where
  t0 := Elkies28.K28Z035.datum581.translatedRoot
  t1 := Elkies28.K28Z035.datum582.translatedRoot
  t2 := Elkies28.K28Z035.datum583.translatedRoot
  exponent := Elkies28.K28Z035.datum581.exponent
  root0 := Elkies28.K28Z035.datum581.root
  root1 := Elkies28.K28Z035.datum582.root
  root2 := Elkies28.K28Z035.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82998, by decide⟩ ⟨82999, by decide⟩ ⟨83000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147530) = [(82998, 2), (82999, 2), (83000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ Elkies28.K28C414.rawData := by simp [Elkies28.K28C414.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum581 (mem414 Elkies28.K28Z035.datum581 hm0) ⟨82998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum582 (mem414 Elkies28.K28Z035.datum582 hm1) ⟨82999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum583 (mem415 Elkies28.K28Z035.datum583 hm2) ⟨83000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147530

namespace Row147531
local instance : Fact (Nat.Prime 1062701) := ⟨Elkies28.K28Z035.datum584.prime⟩
noncomputable def split : SplitData 1062701 where
  t0 := Elkies28.K28Z035.datum584.translatedRoot
  t1 := Elkies28.K28Z035.datum585.translatedRoot
  t2 := Elkies28.K28Z035.datum586.translatedRoot
  exponent := Elkies28.K28Z035.datum584.exponent
  root0 := Elkies28.K28Z035.datum584.root
  root1 := Elkies28.K28Z035.datum585.root
  root2 := Elkies28.K28Z035.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83001, by decide⟩ ⟨83002, by decide⟩ ⟨83003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147531) = [(83001, 2), (83002, 2), (83003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum584 (mem415 Elkies28.K28Z035.datum584 hm0) ⟨83001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum585 (mem415 Elkies28.K28Z035.datum585 hm1) ⟨83002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum586 (mem415 Elkies28.K28Z035.datum586 hm2) ⟨83003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147531

namespace Row147532
local instance : Fact (Nat.Prime 1062731) := ⟨Elkies28.K28Z035.datum587.prime⟩
noncomputable def split : SplitData 1062731 where
  t0 := Elkies28.K28Z035.datum587.translatedRoot
  t1 := Elkies28.K28Z035.datum588.translatedRoot
  t2 := Elkies28.K28Z035.datum589.translatedRoot
  exponent := Elkies28.K28Z035.datum587.exponent
  root0 := Elkies28.K28Z035.datum587.root
  root1 := Elkies28.K28Z035.datum588.root
  root2 := Elkies28.K28Z035.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83004, by decide⟩ ⟨83005, by decide⟩ ⟨83006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147532) = [(83004, 2), (83005, 2), (83006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum587 (mem415 Elkies28.K28Z035.datum587 hm0) ⟨83004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum588 (mem415 Elkies28.K28Z035.datum588 hm1) ⟨83005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum589 (mem415 Elkies28.K28Z035.datum589 hm2) ⟨83006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147532

namespace Row147533
local instance : Fact (Nat.Prime 1062779) := ⟨Elkies28.K28Z035.datum590.prime⟩
noncomputable def split : SplitData 1062779 where
  t0 := Elkies28.K28Z035.datum590.translatedRoot
  t1 := Elkies28.K28Z035.datum591.translatedRoot
  t2 := Elkies28.K28Z035.datum592.translatedRoot
  exponent := Elkies28.K28Z035.datum590.exponent
  root0 := Elkies28.K28Z035.datum590.root
  root1 := Elkies28.K28Z035.datum591.root
  root2 := Elkies28.K28Z035.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83007, by decide⟩ ⟨83008, by decide⟩ ⟨83009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147533) = [(83007, 2), (83008, 2), (83009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum590 (mem415 Elkies28.K28Z035.datum590 hm0) ⟨83007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum591 (mem415 Elkies28.K28Z035.datum591 hm1) ⟨83008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum592 (mem415 Elkies28.K28Z035.datum592 hm2) ⟨83009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147533

namespace Row147534
local instance : Fact (Nat.Prime 1062793) := ⟨Elkies28.K28Z035.datum594.prime⟩
noncomputable def split : SplitData 1062793 where
  t0 := Elkies28.K28Z035.datum594.translatedRoot
  t1 := Elkies28.K28Z035.datum595.translatedRoot
  t2 := Elkies28.K28Z035.datum596.translatedRoot
  exponent := Elkies28.K28Z035.datum594.exponent
  root0 := Elkies28.K28Z035.datum594.root
  root1 := Elkies28.K28Z035.datum595.root
  root2 := Elkies28.K28Z035.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83011, by decide⟩ ⟨83012, by decide⟩ ⟨83013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147534) = [(83011, 2), (83012, 2), (83013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum594 (mem415 Elkies28.K28Z035.datum594 hm0) ⟨83011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum595 (mem415 Elkies28.K28Z035.datum595 hm1) ⟨83012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum596 (mem415 Elkies28.K28Z035.datum596 hm2) ⟨83013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147534

namespace Row147535
local instance : Fact (Nat.Prime 1062871) := ⟨Elkies28.K28Z035.datum599.prime⟩
noncomputable def split : SplitData 1062871 where
  t0 := Elkies28.K28Z035.datum599.translatedRoot
  t1 := Elkies28.K28Z035.datum600.translatedRoot
  t2 := Elkies28.K28Z035.datum601.translatedRoot
  exponent := Elkies28.K28Z035.datum599.exponent
  root0 := Elkies28.K28Z035.datum599.root
  root1 := Elkies28.K28Z035.datum600.root
  root2 := Elkies28.K28Z035.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83016, by decide⟩ ⟨83017, by decide⟩ ⟨83018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147535) = [(83016, 2), (83017, 2), (83018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum599 (mem415 Elkies28.K28Z035.datum599 hm0) ⟨83016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum600 (mem415 Elkies28.K28Z035.datum600 hm1) ⟨83017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum601 (mem415 Elkies28.K28Z035.datum601 hm2) ⟨83018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147535

namespace Row147536
local instance : Fact (Nat.Prime 1063033) := ⟨Elkies28.K28Z035.datum610.prime⟩
noncomputable def split : SplitData 1063033 where
  t0 := Elkies28.K28Z035.datum610.translatedRoot
  t1 := Elkies28.K28Z035.datum611.translatedRoot
  t2 := Elkies28.K28Z035.datum612.translatedRoot
  exponent := Elkies28.K28Z035.datum610.exponent
  root0 := Elkies28.K28Z035.datum610.root
  root1 := Elkies28.K28Z035.datum611.root
  root2 := Elkies28.K28Z035.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83027, by decide⟩ ⟨83028, by decide⟩ ⟨83029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147536) = [(83027, 2), (83028, 2), (83029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum610 (mem415 Elkies28.K28Z035.datum610 hm0) ⟨83027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum611 (mem415 Elkies28.K28Z035.datum611 hm1) ⟨83028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum612 (mem415 Elkies28.K28Z035.datum612 hm2) ⟨83029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147536

namespace Row147537
local instance : Fact (Nat.Prime 1063157) := ⟨Elkies28.K28Z035.datum618.prime⟩
noncomputable def split : SplitData 1063157 where
  t0 := Elkies28.K28Z035.datum618.translatedRoot
  t1 := Elkies28.K28Z035.datum619.translatedRoot
  t2 := Elkies28.K28Z035.datum620.translatedRoot
  exponent := Elkies28.K28Z035.datum618.exponent
  root0 := Elkies28.K28Z035.datum618.root
  root1 := Elkies28.K28Z035.datum619.root
  root2 := Elkies28.K28Z035.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83035, by decide⟩ ⟨83036, by decide⟩ ⟨83037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147537) = [(83035, 2), (83036, 2), (83037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum618 (mem415 Elkies28.K28Z035.datum618 hm0) ⟨83035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum619 (mem415 Elkies28.K28Z035.datum619 hm1) ⟨83036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum620 (mem415 Elkies28.K28Z035.datum620 hm2) ⟨83037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147537

namespace Row147538
local instance : Fact (Nat.Prime 1063219) := ⟨Elkies28.K28Z035.datum624.prime⟩
noncomputable def split : SplitData 1063219 where
  t0 := Elkies28.K28Z035.datum624.translatedRoot
  t1 := Elkies28.K28Z035.datum625.translatedRoot
  t2 := Elkies28.K28Z035.datum626.translatedRoot
  exponent := Elkies28.K28Z035.datum624.exponent
  root0 := Elkies28.K28Z035.datum624.root
  root1 := Elkies28.K28Z035.datum625.root
  root2 := Elkies28.K28Z035.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83041, by decide⟩ ⟨83042, by decide⟩ ⟨83043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147538) = [(83041, 2), (83042, 2), (83043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum624 (mem415 Elkies28.K28Z035.datum624 hm0) ⟨83041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum625 (mem415 Elkies28.K28Z035.datum625 hm1) ⟨83042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum626 (mem415 Elkies28.K28Z035.datum626 hm2) ⟨83043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147538

namespace Row147539
local instance : Fact (Nat.Prime 1063409) := ⟨Elkies28.K28Z035.datum630.prime⟩
noncomputable def split : SplitData 1063409 where
  t0 := Elkies28.K28Z035.datum630.translatedRoot
  t1 := Elkies28.K28Z035.datum631.translatedRoot
  t2 := Elkies28.K28Z035.datum632.translatedRoot
  exponent := Elkies28.K28Z035.datum630.exponent
  root0 := Elkies28.K28Z035.datum630.root
  root1 := Elkies28.K28Z035.datum631.root
  root2 := Elkies28.K28Z035.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83047, by decide⟩ ⟨83048, by decide⟩ ⟨83049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147539) = [(83047, 2), (83048, 2), (83049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum630 (mem415 Elkies28.K28Z035.datum630 hm0) ⟨83047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum631 (mem415 Elkies28.K28Z035.datum631 hm1) ⟨83048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum632 (mem415 Elkies28.K28Z035.datum632 hm2) ⟨83049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147539

namespace Row147540
local instance : Fact (Nat.Prime 1063523) := ⟨Elkies28.K28Z035.datum637.prime⟩
noncomputable def split : SplitData 1063523 where
  t0 := Elkies28.K28Z035.datum637.translatedRoot
  t1 := Elkies28.K28Z035.datum638.translatedRoot
  t2 := Elkies28.K28Z035.datum639.translatedRoot
  exponent := Elkies28.K28Z035.datum637.exponent
  root0 := Elkies28.K28Z035.datum637.root
  root1 := Elkies28.K28Z035.datum638.root
  root2 := Elkies28.K28Z035.datum639.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83054, by decide⟩ ⟨83055, by decide⟩ ⟨83056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147540) = [(83054, 2), (83055, 2), (83056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum637 (mem415 Elkies28.K28Z035.datum637 hm0) ⟨83054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum638 (mem415 Elkies28.K28Z035.datum638 hm1) ⟨83055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum639 (mem415 Elkies28.K28Z035.datum639 hm2) ⟨83056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147540

namespace Row147541
local instance : Fact (Nat.Prime 1063553) := ⟨Elkies28.K28Z035.datum642.prime⟩
noncomputable def split : SplitData 1063553 where
  t0 := Elkies28.K28Z035.datum642.translatedRoot
  t1 := Elkies28.K28Z035.datum643.translatedRoot
  t2 := Elkies28.K28Z035.datum644.translatedRoot
  exponent := Elkies28.K28Z035.datum642.exponent
  root0 := Elkies28.K28Z035.datum642.root
  root1 := Elkies28.K28Z035.datum643.root
  root2 := Elkies28.K28Z035.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83059, by decide⟩ ⟨83060, by decide⟩ ⟨83061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147541) = [(83059, 2), (83060, 2), (83061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum642 (mem415 Elkies28.K28Z035.datum642 hm0) ⟨83059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum643 (mem415 Elkies28.K28Z035.datum643 hm1) ⟨83060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum644 (mem415 Elkies28.K28Z035.datum644 hm2) ⟨83061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147541

namespace Row147542
local instance : Fact (Nat.Prime 1063729) := ⟨Elkies28.K28Z035.datum651.prime⟩
noncomputable def split : SplitData 1063729 where
  t0 := Elkies28.K28Z035.datum651.translatedRoot
  t1 := Elkies28.K28Z035.datum652.translatedRoot
  t2 := Elkies28.K28Z035.datum653.translatedRoot
  exponent := Elkies28.K28Z035.datum651.exponent
  root0 := Elkies28.K28Z035.datum651.root
  root1 := Elkies28.K28Z035.datum652.root
  root2 := Elkies28.K28Z035.datum653.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83068, by decide⟩ ⟨83069, by decide⟩ ⟨83070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147542) = [(83068, 2), (83069, 2), (83070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum651 (mem415 Elkies28.K28Z035.datum651 hm0) ⟨83068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum652 (mem415 Elkies28.K28Z035.datum652 hm1) ⟨83069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum653 (mem415 Elkies28.K28Z035.datum653 hm2) ⟨83070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147542

namespace Row147543
local instance : Fact (Nat.Prime 1063747) := ⟨Elkies28.K28Z035.datum655.prime⟩
noncomputable def split : SplitData 1063747 where
  t0 := Elkies28.K28Z035.datum655.translatedRoot
  t1 := Elkies28.K28Z035.datum656.translatedRoot
  t2 := Elkies28.K28Z035.datum657.translatedRoot
  exponent := Elkies28.K28Z035.datum655.exponent
  root0 := Elkies28.K28Z035.datum655.root
  root1 := Elkies28.K28Z035.datum656.root
  root2 := Elkies28.K28Z035.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83072, by decide⟩ ⟨83073, by decide⟩ ⟨83074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147543) = [(83072, 2), (83073, 2), (83074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum655 (mem415 Elkies28.K28Z035.datum655 hm0) ⟨83072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum656 (mem415 Elkies28.K28Z035.datum656 hm1) ⟨83073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum657 (mem415 Elkies28.K28Z035.datum657 hm2) ⟨83074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147543

namespace Row147544
local instance : Fact (Nat.Prime 1063813) := ⟨Elkies28.K28Z035.datum660.prime⟩
noncomputable def split : SplitData 1063813 where
  t0 := Elkies28.K28Z035.datum660.translatedRoot
  t1 := Elkies28.K28Z035.datum661.translatedRoot
  t2 := Elkies28.K28Z035.datum662.translatedRoot
  exponent := Elkies28.K28Z035.datum660.exponent
  root0 := Elkies28.K28Z035.datum660.root
  root1 := Elkies28.K28Z035.datum661.root
  root2 := Elkies28.K28Z035.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83077, by decide⟩ ⟨83078, by decide⟩ ⟨83079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147544) = [(83077, 2), (83078, 2), (83079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum660 (mem415 Elkies28.K28Z035.datum660 hm0) ⟨83077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum661 (mem415 Elkies28.K28Z035.datum661 hm1) ⟨83078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum662 (mem415 Elkies28.K28Z035.datum662 hm2) ⟨83079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147544

namespace Row147545
local instance : Fact (Nat.Prime 1063831) := ⟨Elkies28.K28Z035.datum664.prime⟩
noncomputable def split : SplitData 1063831 where
  t0 := Elkies28.K28Z035.datum664.translatedRoot
  t1 := Elkies28.K28Z035.datum665.translatedRoot
  t2 := Elkies28.K28Z035.datum666.translatedRoot
  exponent := Elkies28.K28Z035.datum664.exponent
  root0 := Elkies28.K28Z035.datum664.root
  root1 := Elkies28.K28Z035.datum665.root
  root2 := Elkies28.K28Z035.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83081, by decide⟩ ⟨83082, by decide⟩ ⟨83083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147545) = [(83081, 2), (83082, 2), (83083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum664 (mem415 Elkies28.K28Z035.datum664 hm0) ⟨83081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum665 (mem415 Elkies28.K28Z035.datum665 hm1) ⟨83082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum666 (mem415 Elkies28.K28Z035.datum666 hm2) ⟨83083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147545

namespace Row147546
local instance : Fact (Nat.Prime 1063849) := ⟨Elkies28.K28Z035.datum668.prime⟩
noncomputable def split : SplitData 1063849 where
  t0 := Elkies28.K28Z035.datum668.translatedRoot
  t1 := Elkies28.K28Z035.datum669.translatedRoot
  t2 := Elkies28.K28Z035.datum670.translatedRoot
  exponent := Elkies28.K28Z035.datum668.exponent
  root0 := Elkies28.K28Z035.datum668.root
  root1 := Elkies28.K28Z035.datum669.root
  root2 := Elkies28.K28Z035.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83085, by decide⟩ ⟨83086, by decide⟩ ⟨83087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147546) = [(83085, 2), (83086, 2), (83087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum668 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum669 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum670 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum668 (mem415 Elkies28.K28Z035.datum668 hm0) ⟨83085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum669 (mem415 Elkies28.K28Z035.datum669 hm1) ⟨83086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum670 (mem415 Elkies28.K28Z035.datum670 hm2) ⟨83087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147546

namespace Row147547
local instance : Fact (Nat.Prime 1063891) := ⟨Elkies28.K28Z035.datum673.prime⟩
noncomputable def split : SplitData 1063891 where
  t0 := Elkies28.K28Z035.datum673.translatedRoot
  t1 := Elkies28.K28Z035.datum674.translatedRoot
  t2 := Elkies28.K28Z035.datum675.translatedRoot
  exponent := Elkies28.K28Z035.datum673.exponent
  root0 := Elkies28.K28Z035.datum673.root
  root1 := Elkies28.K28Z035.datum674.root
  root2 := Elkies28.K28Z035.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83090, by decide⟩ ⟨83091, by decide⟩ ⟨83092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147547) = [(83090, 2), (83091, 2), (83092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum673 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum674 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum675 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum673 (mem415 Elkies28.K28Z035.datum673 hm0) ⟨83090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum674 (mem415 Elkies28.K28Z035.datum674 hm1) ⟨83091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum675 (mem415 Elkies28.K28Z035.datum675 hm2) ⟨83092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147547

def part000 : List (Fin 149155) := [rowFin 147448, rowFin 147449, rowFin 147450, rowFin 147451, rowFin 147452, rowFin 147453, rowFin 147454, rowFin 147455, rowFin 147456, rowFin 147457]

def part001 : List (Fin 149155) := [rowFin 147458, rowFin 147459, rowFin 147460, rowFin 147461, rowFin 147462, rowFin 147463, rowFin 147464, rowFin 147465, rowFin 147466, rowFin 147467]

def part002 : List (Fin 149155) := [rowFin 147468, rowFin 147469, rowFin 147470, rowFin 147471, rowFin 147472, rowFin 147473, rowFin 147474, rowFin 147475, rowFin 147476, rowFin 147477]

def part003 : List (Fin 149155) := [rowFin 147478, rowFin 147479, rowFin 147480, rowFin 147481, rowFin 147482, rowFin 147483, rowFin 147484, rowFin 147485, rowFin 147486, rowFin 147487]

def part004 : List (Fin 149155) := [rowFin 147488, rowFin 147489, rowFin 147490, rowFin 147491, rowFin 147492, rowFin 147493, rowFin 147494, rowFin 147495, rowFin 147496, rowFin 147497]

def part005 : List (Fin 149155) := [rowFin 147498, rowFin 147499, rowFin 147500, rowFin 147501, rowFin 147502, rowFin 147503, rowFin 147504, rowFin 147505, rowFin 147506, rowFin 147507]

def part006 : List (Fin 149155) := [rowFin 147508, rowFin 147509, rowFin 147510, rowFin 147511, rowFin 147512, rowFin 147513, rowFin 147514, rowFin 147515, rowFin 147516, rowFin 147517]

def part007 : List (Fin 149155) := [rowFin 147518, rowFin 147519, rowFin 147520, rowFin 147521, rowFin 147522, rowFin 147523, rowFin 147524, rowFin 147525, rowFin 147526, rowFin 147527]

def part008 : List (Fin 149155) := [rowFin 147528, rowFin 147529, rowFin 147530, rowFin 147531, rowFin 147532, rowFin 147533, rowFin 147534, rowFin 147535, rowFin 147536, rowFin 147537]

def part009 : List (Fin 149155) := [rowFin 147538, rowFin 147539, rowFin 147540, rowFin 147541, rowFin 147542, rowFin 147543, rowFin 147544, rowFin 147545, rowFin 147546, rowFin 147547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147448.done (And.intro Row147449.done (And.intro Row147450.done (And.intro Row147451.done (And.intro Row147452.done (And.intro Row147453.done (And.intro Row147454.done (And.intro Row147455.done (And.intro Row147456.done (Row147457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147458.done (And.intro Row147459.done (And.intro Row147460.done (And.intro Row147461.done (And.intro Row147462.done (And.intro Row147463.done (And.intro Row147464.done (And.intro Row147465.done (And.intro Row147466.done (Row147467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147468.done (And.intro Row147469.done (And.intro Row147470.done (And.intro Row147471.done (And.intro Row147472.done (And.intro Row147473.done (And.intro Row147474.done (And.intro Row147475.done (And.intro Row147476.done (Row147477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147478.done (And.intro Row147479.done (And.intro Row147480.done (And.intro Row147481.done (And.intro Row147482.done (And.intro Row147483.done (And.intro Row147484.done (And.intro Row147485.done (And.intro Row147486.done (Row147487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147488.done (And.intro Row147489.done (And.intro Row147490.done (And.intro Row147491.done (And.intro Row147492.done (And.intro Row147493.done (And.intro Row147494.done (And.intro Row147495.done (And.intro Row147496.done (Row147497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147498.done (And.intro Row147499.done (And.intro Row147500.done (And.intro Row147501.done (And.intro Row147502.done (And.intro Row147503.done (And.intro Row147504.done (And.intro Row147505.done (And.intro Row147506.done (Row147507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147508.done (And.intro Row147509.done (And.intro Row147510.done (And.intro Row147511.done (And.intro Row147512.done (And.intro Row147513.done (And.intro Row147514.done (And.intro Row147515.done (And.intro Row147516.done (Row147517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147518.done (And.intro Row147519.done (And.intro Row147520.done (And.intro Row147521.done (And.intro Row147522.done (And.intro Row147523.done (And.intro Row147524.done (And.intro Row147525.done (And.intro Row147526.done (Row147527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147528.done (And.intro Row147529.done (And.intro Row147530.done (And.intro Row147531.done (And.intro Row147532.done (And.intro Row147533.done (And.intro Row147534.done (And.intro Row147535.done (And.intro Row147536.done (Row147537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147538.done (And.intro Row147539.done (And.intro Row147540.done (And.intro Row147541.done (And.intro Row147542.done (And.intro Row147543.done (And.intro Row147544.done (And.intro Row147545.done (And.intro Row147546.done (Row147547.done)))))))))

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
end Elkies28.ScalarShards.G139
