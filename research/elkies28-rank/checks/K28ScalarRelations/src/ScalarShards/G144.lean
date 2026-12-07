import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z038

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G144
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem427 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C427.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem428 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C428.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem429 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C429.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem430 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C430.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem431 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C431.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))

namespace Row147948
local instance : Fact (Nat.Prime 1097627) := ⟨Elkies28.K28Z038.datum114.prime⟩
noncomputable def split : SplitData 1097627 where
  t0 := Elkies28.K28Z038.datum114.translatedRoot
  t1 := Elkies28.K28Z038.datum115.translatedRoot
  t2 := Elkies28.K28Z038.datum116.translatedRoot
  exponent := Elkies28.K28Z038.datum114.exponent
  root0 := Elkies28.K28Z038.datum114.root
  root1 := Elkies28.K28Z038.datum115.root
  root2 := Elkies28.K28Z038.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85531, by decide⟩ ⟨85532, by decide⟩ ⟨85533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147948) = [(85531, 2), (85532, 2), (85533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum114 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum115 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum116 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum114 (mem427 Elkies28.K28Z038.datum114 hm0) ⟨85531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum115 (mem427 Elkies28.K28Z038.datum115 hm1) ⟨85532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum116 (mem427 Elkies28.K28Z038.datum116 hm2) ⟨85533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147948

namespace Row147949
local instance : Fact (Nat.Prime 1097699) := ⟨Elkies28.K28Z038.datum119.prime⟩
noncomputable def split : SplitData 1097699 where
  t0 := Elkies28.K28Z038.datum119.translatedRoot
  t1 := Elkies28.K28Z038.datum120.translatedRoot
  t2 := Elkies28.K28Z038.datum121.translatedRoot
  exponent := Elkies28.K28Z038.datum119.exponent
  root0 := Elkies28.K28Z038.datum119.root
  root1 := Elkies28.K28Z038.datum120.root
  root2 := Elkies28.K28Z038.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85536, by decide⟩ ⟨85537, by decide⟩ ⟨85538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147949) = [(85536, 2), (85537, 2), (85538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum119 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum120 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum121 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum119 (mem427 Elkies28.K28Z038.datum119 hm0) ⟨85536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum120 (mem427 Elkies28.K28Z038.datum120 hm1) ⟨85537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum121 (mem427 Elkies28.K28Z038.datum121 hm2) ⟨85538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147949

namespace Row147950
local instance : Fact (Nat.Prime 1097729) := ⟨Elkies28.K28Z038.datum123.prime⟩
noncomputable def split : SplitData 1097729 where
  t0 := Elkies28.K28Z038.datum123.translatedRoot
  t1 := Elkies28.K28Z038.datum124.translatedRoot
  t2 := Elkies28.K28Z038.datum125.translatedRoot
  exponent := Elkies28.K28Z038.datum123.exponent
  root0 := Elkies28.K28Z038.datum123.root
  root1 := Elkies28.K28Z038.datum124.root
  root2 := Elkies28.K28Z038.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85540, by decide⟩ ⟨85541, by decide⟩ ⟨85542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147950) = [(85540, 2), (85541, 2), (85542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum123 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum124 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum125 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum123 (mem427 Elkies28.K28Z038.datum123 hm0) ⟨85540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum124 (mem427 Elkies28.K28Z038.datum124 hm1) ⟨85541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum125 (mem427 Elkies28.K28Z038.datum125 hm2) ⟨85542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147950

namespace Row147951
local instance : Fact (Nat.Prime 1097849) := ⟨Elkies28.K28Z038.datum127.prime⟩
noncomputable def split : SplitData 1097849 where
  t0 := Elkies28.K28Z038.datum127.translatedRoot
  t1 := Elkies28.K28Z038.datum128.translatedRoot
  t2 := Elkies28.K28Z038.datum129.translatedRoot
  exponent := Elkies28.K28Z038.datum127.exponent
  root0 := Elkies28.K28Z038.datum127.root
  root1 := Elkies28.K28Z038.datum128.root
  root2 := Elkies28.K28Z038.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85544, by decide⟩ ⟨85545, by decide⟩ ⟨85546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147951) = [(85544, 2), (85545, 2), (85546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum127 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum128 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum129 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum127 (mem427 Elkies28.K28Z038.datum127 hm0) ⟨85544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum128 (mem427 Elkies28.K28Z038.datum128 hm1) ⟨85545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum129 (mem427 Elkies28.K28Z038.datum129 hm2) ⟨85546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147951

namespace Row147952
local instance : Fact (Nat.Prime 1098121) := ⟨Elkies28.K28Z038.datum145.prime⟩
noncomputable def split : SplitData 1098121 where
  t0 := Elkies28.K28Z038.datum145.translatedRoot
  t1 := Elkies28.K28Z038.datum146.translatedRoot
  t2 := Elkies28.K28Z038.datum147.translatedRoot
  exponent := Elkies28.K28Z038.datum145.exponent
  root0 := Elkies28.K28Z038.datum145.root
  root1 := Elkies28.K28Z038.datum146.root
  root2 := Elkies28.K28Z038.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85562, by decide⟩ ⟨85563, by decide⟩ ⟨85564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147952) = [(85562, 2), (85563, 2), (85564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum145 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum146 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum147 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum145 (mem427 Elkies28.K28Z038.datum145 hm0) ⟨85562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum146 (mem427 Elkies28.K28Z038.datum146 hm1) ⟨85563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum147 (mem427 Elkies28.K28Z038.datum147 hm2) ⟨85564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147952

namespace Row147953
local instance : Fact (Nat.Prime 1098187) := ⟨Elkies28.K28Z038.datum150.prime⟩
noncomputable def split : SplitData 1098187 where
  t0 := Elkies28.K28Z038.datum150.translatedRoot
  t1 := Elkies28.K28Z038.datum151.translatedRoot
  t2 := Elkies28.K28Z038.datum152.translatedRoot
  exponent := Elkies28.K28Z038.datum150.exponent
  root0 := Elkies28.K28Z038.datum150.root
  root1 := Elkies28.K28Z038.datum151.root
  root2 := Elkies28.K28Z038.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85567, by decide⟩ ⟨85568, by decide⟩ ⟨85569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147953) = [(85567, 2), (85568, 2), (85569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum150 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum151 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum152 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum150 (mem427 Elkies28.K28Z038.datum150 hm0) ⟨85567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum151 (mem427 Elkies28.K28Z038.datum151 hm1) ⟨85568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum152 (mem427 Elkies28.K28Z038.datum152 hm2) ⟨85569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147953

namespace Row147954
local instance : Fact (Nat.Prime 1098191) := ⟨Elkies28.K28Z038.datum153.prime⟩
noncomputable def split : SplitData 1098191 where
  t0 := Elkies28.K28Z038.datum153.translatedRoot
  t1 := Elkies28.K28Z038.datum154.translatedRoot
  t2 := Elkies28.K28Z038.datum155.translatedRoot
  exponent := Elkies28.K28Z038.datum153.exponent
  root0 := Elkies28.K28Z038.datum153.root
  root1 := Elkies28.K28Z038.datum154.root
  root2 := Elkies28.K28Z038.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85570, by decide⟩ ⟨85571, by decide⟩ ⟨85572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147954) = [(85570, 2), (85571, 2), (85572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum153 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum154 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum155 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum153 (mem427 Elkies28.K28Z038.datum153 hm0) ⟨85570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum154 (mem427 Elkies28.K28Z038.datum154 hm1) ⟨85571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum155 (mem427 Elkies28.K28Z038.datum155 hm2) ⟨85572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147954

namespace Row147955
local instance : Fact (Nat.Prime 1098269) := ⟨Elkies28.K28Z038.datum160.prime⟩
noncomputable def split : SplitData 1098269 where
  t0 := Elkies28.K28Z038.datum160.translatedRoot
  t1 := Elkies28.K28Z038.datum161.translatedRoot
  t2 := Elkies28.K28Z038.datum162.translatedRoot
  exponent := Elkies28.K28Z038.datum160.exponent
  root0 := Elkies28.K28Z038.datum160.root
  root1 := Elkies28.K28Z038.datum161.root
  root2 := Elkies28.K28Z038.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85577, by decide⟩ ⟨85578, by decide⟩ ⟨85579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147955) = [(85577, 2), (85578, 2), (85579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum160 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum161 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum162 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum160 (mem427 Elkies28.K28Z038.datum160 hm0) ⟨85577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum161 (mem427 Elkies28.K28Z038.datum161 hm1) ⟨85578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum162 (mem427 Elkies28.K28Z038.datum162 hm2) ⟨85579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147955

namespace Row147956
local instance : Fact (Nat.Prime 1098287) := ⟨Elkies28.K28Z038.datum163.prime⟩
noncomputable def split : SplitData 1098287 where
  t0 := Elkies28.K28Z038.datum163.translatedRoot
  t1 := Elkies28.K28Z038.datum164.translatedRoot
  t2 := Elkies28.K28Z038.datum165.translatedRoot
  exponent := Elkies28.K28Z038.datum163.exponent
  root0 := Elkies28.K28Z038.datum163.root
  root1 := Elkies28.K28Z038.datum164.root
  root2 := Elkies28.K28Z038.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85580, by decide⟩ ⟨85581, by decide⟩ ⟨85582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147956) = [(85580, 2), (85581, 2), (85582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum163 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum164 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum165 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum163 (mem427 Elkies28.K28Z038.datum163 hm0) ⟨85580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum164 (mem427 Elkies28.K28Z038.datum164 hm1) ⟨85581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum165 (mem427 Elkies28.K28Z038.datum165 hm2) ⟨85582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147956

namespace Row147957
local instance : Fact (Nat.Prime 1098311) := ⟨Elkies28.K28Z038.datum166.prime⟩
noncomputable def split : SplitData 1098311 where
  t0 := Elkies28.K28Z038.datum166.translatedRoot
  t1 := Elkies28.K28Z038.datum167.translatedRoot
  t2 := Elkies28.K28Z038.datum168.translatedRoot
  exponent := Elkies28.K28Z038.datum166.exponent
  root0 := Elkies28.K28Z038.datum166.root
  root1 := Elkies28.K28Z038.datum167.root
  root2 := Elkies28.K28Z038.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85583, by decide⟩ ⟨85584, by decide⟩ ⟨85585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147957) = [(85583, 2), (85584, 2), (85585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum166 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum167 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum168 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum166 (mem427 Elkies28.K28Z038.datum166 hm0) ⟨85583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum167 (mem427 Elkies28.K28Z038.datum167 hm1) ⟨85584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum168 (mem427 Elkies28.K28Z038.datum168 hm2) ⟨85585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147957

namespace Row147958
local instance : Fact (Nat.Prime 1098313) := ⟨Elkies28.K28Z038.datum169.prime⟩
noncomputable def split : SplitData 1098313 where
  t0 := Elkies28.K28Z038.datum169.translatedRoot
  t1 := Elkies28.K28Z038.datum170.translatedRoot
  t2 := Elkies28.K28Z038.datum171.translatedRoot
  exponent := Elkies28.K28Z038.datum169.exponent
  root0 := Elkies28.K28Z038.datum169.root
  root1 := Elkies28.K28Z038.datum170.root
  root2 := Elkies28.K28Z038.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85586, by decide⟩ ⟨85587, by decide⟩ ⟨85588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147958) = [(85586, 2), (85587, 2), (85588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum169 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum170 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum171 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum169 (mem427 Elkies28.K28Z038.datum169 hm0) ⟨85586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum170 (mem427 Elkies28.K28Z038.datum170 hm1) ⟨85587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum171 (mem427 Elkies28.K28Z038.datum171 hm2) ⟨85588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147958

namespace Row147959
local instance : Fact (Nat.Prime 1098379) := ⟨Elkies28.K28Z038.datum173.prime⟩
noncomputable def split : SplitData 1098379 where
  t0 := Elkies28.K28Z038.datum173.translatedRoot
  t1 := Elkies28.K28Z038.datum174.translatedRoot
  t2 := Elkies28.K28Z038.datum175.translatedRoot
  exponent := Elkies28.K28Z038.datum173.exponent
  root0 := Elkies28.K28Z038.datum173.root
  root1 := Elkies28.K28Z038.datum174.root
  root2 := Elkies28.K28Z038.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85590, by decide⟩ ⟨85591, by decide⟩ ⟨85592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147959) = [(85590, 2), (85591, 2), (85592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum173 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum174 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum175 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum173 (mem427 Elkies28.K28Z038.datum173 hm0) ⟨85590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum174 (mem427 Elkies28.K28Z038.datum174 hm1) ⟨85591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum175 (mem427 Elkies28.K28Z038.datum175 hm2) ⟨85592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147959

namespace Row147960
local instance : Fact (Nat.Prime 1098479) := ⟨Elkies28.K28Z038.datum181.prime⟩
noncomputable def split : SplitData 1098479 where
  t0 := Elkies28.K28Z038.datum181.translatedRoot
  t1 := Elkies28.K28Z038.datum182.translatedRoot
  t2 := Elkies28.K28Z038.datum183.translatedRoot
  exponent := Elkies28.K28Z038.datum181.exponent
  root0 := Elkies28.K28Z038.datum181.root
  root1 := Elkies28.K28Z038.datum182.root
  root2 := Elkies28.K28Z038.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85598, by decide⟩ ⟨85599, by decide⟩ ⟨85600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147960) = [(85598, 2), (85599, 2), (85600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum181 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum182 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum183 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum181 (mem427 Elkies28.K28Z038.datum181 hm0) ⟨85598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum182 (mem427 Elkies28.K28Z038.datum182 hm1) ⟨85599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum183 (mem428 Elkies28.K28Z038.datum183 hm2) ⟨85600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147960

namespace Row147961
local instance : Fact (Nat.Prime 1098533) := ⟨Elkies28.K28Z038.datum187.prime⟩
noncomputable def split : SplitData 1098533 where
  t0 := Elkies28.K28Z038.datum187.translatedRoot
  t1 := Elkies28.K28Z038.datum188.translatedRoot
  t2 := Elkies28.K28Z038.datum189.translatedRoot
  exponent := Elkies28.K28Z038.datum187.exponent
  root0 := Elkies28.K28Z038.datum187.root
  root1 := Elkies28.K28Z038.datum188.root
  root2 := Elkies28.K28Z038.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85604, by decide⟩ ⟨85605, by decide⟩ ⟨85606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147961) = [(85604, 2), (85605, 2), (85606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum187 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum188 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum189 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum187 (mem428 Elkies28.K28Z038.datum187 hm0) ⟨85604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum188 (mem428 Elkies28.K28Z038.datum188 hm1) ⟨85605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum189 (mem428 Elkies28.K28Z038.datum189 hm2) ⟨85606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147961

namespace Row147962
local instance : Fact (Nat.Prime 1098673) := ⟨Elkies28.K28Z038.datum194.prime⟩
noncomputable def split : SplitData 1098673 where
  t0 := Elkies28.K28Z038.datum194.translatedRoot
  t1 := Elkies28.K28Z038.datum195.translatedRoot
  t2 := Elkies28.K28Z038.datum196.translatedRoot
  exponent := Elkies28.K28Z038.datum194.exponent
  root0 := Elkies28.K28Z038.datum194.root
  root1 := Elkies28.K28Z038.datum195.root
  root2 := Elkies28.K28Z038.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85611, by decide⟩ ⟨85612, by decide⟩ ⟨85613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147962) = [(85611, 2), (85612, 2), (85613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum194 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum195 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum196 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum194 (mem428 Elkies28.K28Z038.datum194 hm0) ⟨85611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum195 (mem428 Elkies28.K28Z038.datum195 hm1) ⟨85612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum196 (mem428 Elkies28.K28Z038.datum196 hm2) ⟨85613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147962

namespace Row147963
local instance : Fact (Nat.Prime 1099223) := ⟨Elkies28.K28Z038.datum218.prime⟩
noncomputable def split : SplitData 1099223 where
  t0 := Elkies28.K28Z038.datum218.translatedRoot
  t1 := Elkies28.K28Z038.datum219.translatedRoot
  t2 := Elkies28.K28Z038.datum220.translatedRoot
  exponent := Elkies28.K28Z038.datum218.exponent
  root0 := Elkies28.K28Z038.datum218.root
  root1 := Elkies28.K28Z038.datum219.root
  root2 := Elkies28.K28Z038.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85635, by decide⟩ ⟨85636, by decide⟩ ⟨85637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147963) = [(85635, 2), (85636, 2), (85637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum218 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum219 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum220 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum218 (mem428 Elkies28.K28Z038.datum218 hm0) ⟨85635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum219 (mem428 Elkies28.K28Z038.datum219 hm1) ⟨85636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum220 (mem428 Elkies28.K28Z038.datum220 hm2) ⟨85637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147963

namespace Row147964
local instance : Fact (Nat.Prime 1099261) := ⟨Elkies28.K28Z038.datum223.prime⟩
noncomputable def split : SplitData 1099261 where
  t0 := Elkies28.K28Z038.datum223.translatedRoot
  t1 := Elkies28.K28Z038.datum224.translatedRoot
  t2 := Elkies28.K28Z038.datum225.translatedRoot
  exponent := Elkies28.K28Z038.datum223.exponent
  root0 := Elkies28.K28Z038.datum223.root
  root1 := Elkies28.K28Z038.datum224.root
  root2 := Elkies28.K28Z038.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85640, by decide⟩ ⟨85641, by decide⟩ ⟨85642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147964) = [(85640, 2), (85641, 2), (85642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum223 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum224 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum225 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum223 (mem428 Elkies28.K28Z038.datum223 hm0) ⟨85640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum224 (mem428 Elkies28.K28Z038.datum224 hm1) ⟨85641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum225 (mem428 Elkies28.K28Z038.datum225 hm2) ⟨85642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147964

namespace Row147965
local instance : Fact (Nat.Prime 1099279) := ⟨Elkies28.K28Z038.datum226.prime⟩
noncomputable def split : SplitData 1099279 where
  t0 := Elkies28.K28Z038.datum226.translatedRoot
  t1 := Elkies28.K28Z038.datum227.translatedRoot
  t2 := Elkies28.K28Z038.datum228.translatedRoot
  exponent := Elkies28.K28Z038.datum226.exponent
  root0 := Elkies28.K28Z038.datum226.root
  root1 := Elkies28.K28Z038.datum227.root
  root2 := Elkies28.K28Z038.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85643, by decide⟩ ⟨85644, by decide⟩ ⟨85645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147965) = [(85643, 2), (85644, 2), (85645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum226 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum227 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum228 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum226 (mem428 Elkies28.K28Z038.datum226 hm0) ⟨85643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum227 (mem428 Elkies28.K28Z038.datum227 hm1) ⟨85644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum228 (mem428 Elkies28.K28Z038.datum228 hm2) ⟨85645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147965

namespace Row147966
local instance : Fact (Nat.Prime 1099313) := ⟨Elkies28.K28Z038.datum231.prime⟩
noncomputable def split : SplitData 1099313 where
  t0 := Elkies28.K28Z038.datum231.translatedRoot
  t1 := Elkies28.K28Z038.datum232.translatedRoot
  t2 := Elkies28.K28Z038.datum233.translatedRoot
  exponent := Elkies28.K28Z038.datum231.exponent
  root0 := Elkies28.K28Z038.datum231.root
  root1 := Elkies28.K28Z038.datum232.root
  root2 := Elkies28.K28Z038.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85648, by decide⟩ ⟨85649, by decide⟩ ⟨85650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147966) = [(85648, 2), (85649, 2), (85650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum231 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum232 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum233 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum231 (mem428 Elkies28.K28Z038.datum231 hm0) ⟨85648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum232 (mem428 Elkies28.K28Z038.datum232 hm1) ⟨85649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum233 (mem428 Elkies28.K28Z038.datum233 hm2) ⟨85650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147966

namespace Row147967
local instance : Fact (Nat.Prime 1099369) := ⟨Elkies28.K28Z038.datum237.prime⟩
noncomputable def split : SplitData 1099369 where
  t0 := Elkies28.K28Z038.datum237.translatedRoot
  t1 := Elkies28.K28Z038.datum238.translatedRoot
  t2 := Elkies28.K28Z038.datum239.translatedRoot
  exponent := Elkies28.K28Z038.datum237.exponent
  root0 := Elkies28.K28Z038.datum237.root
  root1 := Elkies28.K28Z038.datum238.root
  root2 := Elkies28.K28Z038.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85654, by decide⟩ ⟨85655, by decide⟩ ⟨85656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147967) = [(85654, 2), (85655, 2), (85656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum237 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum238 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum239 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum237 (mem428 Elkies28.K28Z038.datum237 hm0) ⟨85654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum238 (mem428 Elkies28.K28Z038.datum238 hm1) ⟨85655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum239 (mem428 Elkies28.K28Z038.datum239 hm2) ⟨85656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147967

namespace Row147968
local instance : Fact (Nat.Prime 1099391) := ⟨Elkies28.K28Z038.datum240.prime⟩
noncomputable def split : SplitData 1099391 where
  t0 := Elkies28.K28Z038.datum240.translatedRoot
  t1 := Elkies28.K28Z038.datum241.translatedRoot
  t2 := Elkies28.K28Z038.datum242.translatedRoot
  exponent := Elkies28.K28Z038.datum240.exponent
  root0 := Elkies28.K28Z038.datum240.root
  root1 := Elkies28.K28Z038.datum241.root
  root2 := Elkies28.K28Z038.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85657, by decide⟩ ⟨85658, by decide⟩ ⟨85659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147968) = [(85657, 2), (85658, 2), (85659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum240 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum241 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum242 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum240 (mem428 Elkies28.K28Z038.datum240 hm0) ⟨85657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum241 (mem428 Elkies28.K28Z038.datum241 hm1) ⟨85658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum242 (mem428 Elkies28.K28Z038.datum242 hm2) ⟨85659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147968

namespace Row147969
local instance : Fact (Nat.Prime 1099541) := ⟨Elkies28.K28Z038.datum248.prime⟩
noncomputable def split : SplitData 1099541 where
  t0 := Elkies28.K28Z038.datum248.translatedRoot
  t1 := Elkies28.K28Z038.datum249.translatedRoot
  t2 := Elkies28.K28Z038.datum250.translatedRoot
  exponent := Elkies28.K28Z038.datum248.exponent
  root0 := Elkies28.K28Z038.datum248.root
  root1 := Elkies28.K28Z038.datum249.root
  root2 := Elkies28.K28Z038.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85665, by decide⟩ ⟨85666, by decide⟩ ⟨85667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147969) = [(85665, 2), (85666, 2), (85667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum248 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum249 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum250 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum248 (mem428 Elkies28.K28Z038.datum248 hm0) ⟨85665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum249 (mem428 Elkies28.K28Z038.datum249 hm1) ⟨85666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum250 (mem428 Elkies28.K28Z038.datum250 hm2) ⟨85667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147969

namespace Row147970
local instance : Fact (Nat.Prime 1099589) := ⟨Elkies28.K28Z038.datum254.prime⟩
noncomputable def split : SplitData 1099589 where
  t0 := Elkies28.K28Z038.datum254.translatedRoot
  t1 := Elkies28.K28Z038.datum255.translatedRoot
  t2 := Elkies28.K28Z038.datum256.translatedRoot
  exponent := Elkies28.K28Z038.datum254.exponent
  root0 := Elkies28.K28Z038.datum254.root
  root1 := Elkies28.K28Z038.datum255.root
  root2 := Elkies28.K28Z038.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85671, by decide⟩ ⟨85672, by decide⟩ ⟨85673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147970) = [(85671, 2), (85672, 2), (85673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum254 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum255 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum256 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum254 (mem428 Elkies28.K28Z038.datum254 hm0) ⟨85671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum255 (mem428 Elkies28.K28Z038.datum255 hm1) ⟨85672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum256 (mem428 Elkies28.K28Z038.datum256 hm2) ⟨85673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147970

namespace Row147971
local instance : Fact (Nat.Prime 1099621) := ⟨Elkies28.K28Z038.datum257.prime⟩
noncomputable def split : SplitData 1099621 where
  t0 := Elkies28.K28Z038.datum257.translatedRoot
  t1 := Elkies28.K28Z038.datum258.translatedRoot
  t2 := Elkies28.K28Z038.datum259.translatedRoot
  exponent := Elkies28.K28Z038.datum257.exponent
  root0 := Elkies28.K28Z038.datum257.root
  root1 := Elkies28.K28Z038.datum258.root
  root2 := Elkies28.K28Z038.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85674, by decide⟩ ⟨85675, by decide⟩ ⟨85676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147971) = [(85674, 2), (85675, 2), (85676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum257 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum258 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum259 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum257 (mem428 Elkies28.K28Z038.datum257 hm0) ⟨85674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum258 (mem428 Elkies28.K28Z038.datum258 hm1) ⟨85675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum259 (mem428 Elkies28.K28Z038.datum259 hm2) ⟨85676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147971

namespace Row147972
local instance : Fact (Nat.Prime 1099687) := ⟨Elkies28.K28Z038.datum263.prime⟩
noncomputable def split : SplitData 1099687 where
  t0 := Elkies28.K28Z038.datum263.translatedRoot
  t1 := Elkies28.K28Z038.datum264.translatedRoot
  t2 := Elkies28.K28Z038.datum265.translatedRoot
  exponent := Elkies28.K28Z038.datum263.exponent
  root0 := Elkies28.K28Z038.datum263.root
  root1 := Elkies28.K28Z038.datum264.root
  root2 := Elkies28.K28Z038.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85680, by decide⟩ ⟨85681, by decide⟩ ⟨85682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147972) = [(85680, 2), (85681, 2), (85682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum263 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum264 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum265 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum263 (mem428 Elkies28.K28Z038.datum263 hm0) ⟨85680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum264 (mem428 Elkies28.K28Z038.datum264 hm1) ⟨85681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum265 (mem428 Elkies28.K28Z038.datum265 hm2) ⟨85682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147972

namespace Row147973
local instance : Fact (Nat.Prime 1099757) := ⟨Elkies28.K28Z038.datum270.prime⟩
noncomputable def split : SplitData 1099757 where
  t0 := Elkies28.K28Z038.datum270.translatedRoot
  t1 := Elkies28.K28Z038.datum271.translatedRoot
  t2 := Elkies28.K28Z038.datum272.translatedRoot
  exponent := Elkies28.K28Z038.datum270.exponent
  root0 := Elkies28.K28Z038.datum270.root
  root1 := Elkies28.K28Z038.datum271.root
  root2 := Elkies28.K28Z038.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85687, by decide⟩ ⟨85688, by decide⟩ ⟨85689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147973) = [(85687, 2), (85688, 2), (85689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum270 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum271 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum272 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum270 (mem428 Elkies28.K28Z038.datum270 hm0) ⟨85687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum271 (mem428 Elkies28.K28Z038.datum271 hm1) ⟨85688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum272 (mem428 Elkies28.K28Z038.datum272 hm2) ⟨85689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147973

namespace Row147974
local instance : Fact (Nat.Prime 1099783) := ⟨Elkies28.K28Z038.datum274.prime⟩
noncomputable def split : SplitData 1099783 where
  t0 := Elkies28.K28Z038.datum274.translatedRoot
  t1 := Elkies28.K28Z038.datum275.translatedRoot
  t2 := Elkies28.K28Z038.datum276.translatedRoot
  exponent := Elkies28.K28Z038.datum274.exponent
  root0 := Elkies28.K28Z038.datum274.root
  root1 := Elkies28.K28Z038.datum275.root
  root2 := Elkies28.K28Z038.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85691, by decide⟩ ⟨85692, by decide⟩ ⟨85693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147974) = [(85691, 2), (85692, 2), (85693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum274 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum275 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum276 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum274 (mem428 Elkies28.K28Z038.datum274 hm0) ⟨85691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum275 (mem428 Elkies28.K28Z038.datum275 hm1) ⟨85692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum276 (mem428 Elkies28.K28Z038.datum276 hm2) ⟨85693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147974

namespace Row147975
local instance : Fact (Nat.Prime 1099793) := ⟨Elkies28.K28Z038.datum277.prime⟩
noncomputable def split : SplitData 1099793 where
  t0 := Elkies28.K28Z038.datum277.translatedRoot
  t1 := Elkies28.K28Z038.datum278.translatedRoot
  t2 := Elkies28.K28Z038.datum279.translatedRoot
  exponent := Elkies28.K28Z038.datum277.exponent
  root0 := Elkies28.K28Z038.datum277.root
  root1 := Elkies28.K28Z038.datum278.root
  root2 := Elkies28.K28Z038.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85694, by decide⟩ ⟨85695, by decide⟩ ⟨85696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147975) = [(85694, 2), (85695, 2), (85696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum277 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum278 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum279 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum277 (mem428 Elkies28.K28Z038.datum277 hm0) ⟨85694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum278 (mem428 Elkies28.K28Z038.datum278 hm1) ⟨85695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum279 (mem428 Elkies28.K28Z038.datum279 hm2) ⟨85696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147975

namespace Row147976
local instance : Fact (Nat.Prime 1099961) := ⟨Elkies28.K28Z038.datum287.prime⟩
noncomputable def split : SplitData 1099961 where
  t0 := Elkies28.K28Z038.datum287.translatedRoot
  t1 := Elkies28.K28Z038.datum288.translatedRoot
  t2 := Elkies28.K28Z038.datum289.translatedRoot
  exponent := Elkies28.K28Z038.datum287.exponent
  root0 := Elkies28.K28Z038.datum287.root
  root1 := Elkies28.K28Z038.datum288.root
  root2 := Elkies28.K28Z038.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85704, by decide⟩ ⟨85705, by decide⟩ ⟨85706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147976) = [(85704, 2), (85705, 2), (85706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum287 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum288 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum289 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum287 (mem428 Elkies28.K28Z038.datum287 hm0) ⟨85704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum288 (mem428 Elkies28.K28Z038.datum288 hm1) ⟨85705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum289 (mem428 Elkies28.K28Z038.datum289 hm2) ⟨85706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147976

namespace Row147977
local instance : Fact (Nat.Prime 1100387) := ⟨Elkies28.K28Z038.datum307.prime⟩
noncomputable def split : SplitData 1100387 where
  t0 := Elkies28.K28Z038.datum307.translatedRoot
  t1 := Elkies28.K28Z038.datum308.translatedRoot
  t2 := Elkies28.K28Z038.datum309.translatedRoot
  exponent := Elkies28.K28Z038.datum307.exponent
  root0 := Elkies28.K28Z038.datum307.root
  root1 := Elkies28.K28Z038.datum308.root
  root2 := Elkies28.K28Z038.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85724, by decide⟩ ⟨85725, by decide⟩ ⟨85726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147977) = [(85724, 2), (85725, 2), (85726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum307 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum308 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum309 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum307 (mem428 Elkies28.K28Z038.datum307 hm0) ⟨85724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum308 (mem428 Elkies28.K28Z038.datum308 hm1) ⟨85725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum309 (mem428 Elkies28.K28Z038.datum309 hm2) ⟨85726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147977

namespace Row147978
local instance : Fact (Nat.Prime 1100467) := ⟨Elkies28.K28Z038.datum313.prime⟩
noncomputable def split : SplitData 1100467 where
  t0 := Elkies28.K28Z038.datum313.translatedRoot
  t1 := Elkies28.K28Z038.datum314.translatedRoot
  t2 := Elkies28.K28Z038.datum315.translatedRoot
  exponent := Elkies28.K28Z038.datum313.exponent
  root0 := Elkies28.K28Z038.datum313.root
  root1 := Elkies28.K28Z038.datum314.root
  root2 := Elkies28.K28Z038.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85730, by decide⟩ ⟨85731, by decide⟩ ⟨85732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147978) = [(85730, 2), (85731, 2), (85732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum313 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum314 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum315 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum313 (mem428 Elkies28.K28Z038.datum313 hm0) ⟨85730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum314 (mem428 Elkies28.K28Z038.datum314 hm1) ⟨85731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum315 (mem428 Elkies28.K28Z038.datum315 hm2) ⟨85732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147978

namespace Row147979
local instance : Fact (Nat.Prime 1100513) := ⟨Elkies28.K28Z038.datum319.prime⟩
noncomputable def split : SplitData 1100513 where
  t0 := Elkies28.K28Z038.datum319.translatedRoot
  t1 := Elkies28.K28Z038.datum320.translatedRoot
  t2 := Elkies28.K28Z038.datum321.translatedRoot
  exponent := Elkies28.K28Z038.datum319.exponent
  root0 := Elkies28.K28Z038.datum319.root
  root1 := Elkies28.K28Z038.datum320.root
  root2 := Elkies28.K28Z038.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85736, by decide⟩ ⟨85737, by decide⟩ ⟨85738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147979) = [(85736, 2), (85737, 2), (85738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum319 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum320 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum321 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum319 (mem428 Elkies28.K28Z038.datum319 hm0) ⟨85736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum320 (mem428 Elkies28.K28Z038.datum320 hm1) ⟨85737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum321 (mem428 Elkies28.K28Z038.datum321 hm2) ⟨85738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147979

namespace Row147980
local instance : Fact (Nat.Prime 1100641) := ⟨Elkies28.K28Z038.datum322.prime⟩
noncomputable def split : SplitData 1100641 where
  t0 := Elkies28.K28Z038.datum322.translatedRoot
  t1 := Elkies28.K28Z038.datum323.translatedRoot
  t2 := Elkies28.K28Z038.datum324.translatedRoot
  exponent := Elkies28.K28Z038.datum322.exponent
  root0 := Elkies28.K28Z038.datum322.root
  root1 := Elkies28.K28Z038.datum323.root
  root2 := Elkies28.K28Z038.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85739, by decide⟩ ⟨85740, by decide⟩ ⟨85741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147980) = [(85739, 2), (85740, 2), (85741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum322 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum323 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum324 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum322 (mem428 Elkies28.K28Z038.datum322 hm0) ⟨85739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum323 (mem428 Elkies28.K28Z038.datum323 hm1) ⟨85740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum324 (mem428 Elkies28.K28Z038.datum324 hm2) ⟨85741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147980

namespace Row147981
local instance : Fact (Nat.Prime 1100857) := ⟨Elkies28.K28Z038.datum335.prime⟩
noncomputable def split : SplitData 1100857 where
  t0 := Elkies28.K28Z038.datum335.translatedRoot
  t1 := Elkies28.K28Z038.datum336.translatedRoot
  t2 := Elkies28.K28Z038.datum337.translatedRoot
  exponent := Elkies28.K28Z038.datum335.exponent
  root0 := Elkies28.K28Z038.datum335.root
  root1 := Elkies28.K28Z038.datum336.root
  root2 := Elkies28.K28Z038.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85752, by decide⟩ ⟨85753, by decide⟩ ⟨85754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147981) = [(85752, 2), (85753, 2), (85754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum335 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum336 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum337 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum335 (mem428 Elkies28.K28Z038.datum335 hm0) ⟨85752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum336 (mem428 Elkies28.K28Z038.datum336 hm1) ⟨85753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum337 (mem428 Elkies28.K28Z038.datum337 hm2) ⟨85754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147981

namespace Row147982
local instance : Fact (Nat.Prime 1100887) := ⟨Elkies28.K28Z038.datum338.prime⟩
noncomputable def split : SplitData 1100887 where
  t0 := Elkies28.K28Z038.datum338.translatedRoot
  t1 := Elkies28.K28Z038.datum339.translatedRoot
  t2 := Elkies28.K28Z038.datum340.translatedRoot
  exponent := Elkies28.K28Z038.datum338.exponent
  root0 := Elkies28.K28Z038.datum338.root
  root1 := Elkies28.K28Z038.datum339.root
  root2 := Elkies28.K28Z038.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85755, by decide⟩ ⟨85756, by decide⟩ ⟨85757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147982) = [(85755, 2), (85756, 2), (85757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum338 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum339 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum340 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum338 (mem428 Elkies28.K28Z038.datum338 hm0) ⟨85755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum339 (mem428 Elkies28.K28Z038.datum339 hm1) ⟨85756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum340 (mem428 Elkies28.K28Z038.datum340 hm2) ⟨85757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147982

namespace Row147983
local instance : Fact (Nat.Prime 1100893) := ⟨Elkies28.K28Z038.datum341.prime⟩
noncomputable def split : SplitData 1100893 where
  t0 := Elkies28.K28Z038.datum341.translatedRoot
  t1 := Elkies28.K28Z038.datum342.translatedRoot
  t2 := Elkies28.K28Z038.datum343.translatedRoot
  exponent := Elkies28.K28Z038.datum341.exponent
  root0 := Elkies28.K28Z038.datum341.root
  root1 := Elkies28.K28Z038.datum342.root
  root2 := Elkies28.K28Z038.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85758, by decide⟩ ⟨85759, by decide⟩ ⟨85760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147983) = [(85758, 2), (85759, 2), (85760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum341 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum342 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum343 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum341 (mem428 Elkies28.K28Z038.datum341 hm0) ⟨85758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum342 (mem428 Elkies28.K28Z038.datum342 hm1) ⟨85759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum343 (mem428 Elkies28.K28Z038.datum343 hm2) ⟨85760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147983

namespace Row147984
local instance : Fact (Nat.Prime 1100947) := ⟨Elkies28.K28Z038.datum346.prime⟩
noncomputable def split : SplitData 1100947 where
  t0 := Elkies28.K28Z038.datum346.translatedRoot
  t1 := Elkies28.K28Z038.datum347.translatedRoot
  t2 := Elkies28.K28Z038.datum348.translatedRoot
  exponent := Elkies28.K28Z038.datum346.exponent
  root0 := Elkies28.K28Z038.datum346.root
  root1 := Elkies28.K28Z038.datum347.root
  root2 := Elkies28.K28Z038.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85763, by decide⟩ ⟨85764, by decide⟩ ⟨85765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147984) = [(85763, 2), (85764, 2), (85765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum346 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum347 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum348 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum346 (mem428 Elkies28.K28Z038.datum346 hm0) ⟨85763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum347 (mem428 Elkies28.K28Z038.datum347 hm1) ⟨85764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum348 (mem428 Elkies28.K28Z038.datum348 hm2) ⟨85765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147984

namespace Row147985
local instance : Fact (Nat.Prime 1101091) := ⟨Elkies28.K28Z038.datum350.prime⟩
noncomputable def split : SplitData 1101091 where
  t0 := Elkies28.K28Z038.datum350.translatedRoot
  t1 := Elkies28.K28Z038.datum351.translatedRoot
  t2 := Elkies28.K28Z038.datum352.translatedRoot
  exponent := Elkies28.K28Z038.datum350.exponent
  root0 := Elkies28.K28Z038.datum350.root
  root1 := Elkies28.K28Z038.datum351.root
  root2 := Elkies28.K28Z038.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85767, by decide⟩ ⟨85768, by decide⟩ ⟨85769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147985) = [(85767, 2), (85768, 2), (85769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum350 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum351 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum352 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum350 (mem428 Elkies28.K28Z038.datum350 hm0) ⟨85767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum351 (mem428 Elkies28.K28Z038.datum351 hm1) ⟨85768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum352 (mem428 Elkies28.K28Z038.datum352 hm2) ⟨85769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147985

namespace Row147986
local instance : Fact (Nat.Prime 1101229) := ⟨Elkies28.K28Z038.datum358.prime⟩
noncomputable def split : SplitData 1101229 where
  t0 := Elkies28.K28Z038.datum358.translatedRoot
  t1 := Elkies28.K28Z038.datum359.translatedRoot
  t2 := Elkies28.K28Z038.datum360.translatedRoot
  exponent := Elkies28.K28Z038.datum358.exponent
  root0 := Elkies28.K28Z038.datum358.root
  root1 := Elkies28.K28Z038.datum359.root
  root2 := Elkies28.K28Z038.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85775, by decide⟩ ⟨85776, by decide⟩ ⟨85777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147986) = [(85775, 2), (85776, 2), (85777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum358 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum359 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum360 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum358 (mem428 Elkies28.K28Z038.datum358 hm0) ⟨85775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum359 (mem428 Elkies28.K28Z038.datum359 hm1) ⟨85776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum360 (mem428 Elkies28.K28Z038.datum360 hm2) ⟨85777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147986

namespace Row147987
local instance : Fact (Nat.Prime 1101253) := ⟨Elkies28.K28Z038.datum361.prime⟩
noncomputable def split : SplitData 1101253 where
  t0 := Elkies28.K28Z038.datum361.translatedRoot
  t1 := Elkies28.K28Z038.datum362.translatedRoot
  t2 := Elkies28.K28Z038.datum363.translatedRoot
  exponent := Elkies28.K28Z038.datum361.exponent
  root0 := Elkies28.K28Z038.datum361.root
  root1 := Elkies28.K28Z038.datum362.root
  root2 := Elkies28.K28Z038.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85778, by decide⟩ ⟨85779, by decide⟩ ⟨85780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147987) = [(85778, 2), (85779, 2), (85780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum361 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum362 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum363 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum361 (mem428 Elkies28.K28Z038.datum361 hm0) ⟨85778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum362 (mem428 Elkies28.K28Z038.datum362 hm1) ⟨85779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum363 (mem428 Elkies28.K28Z038.datum363 hm2) ⟨85780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147987

namespace Row147988
local instance : Fact (Nat.Prime 1101283) := ⟨Elkies28.K28Z038.datum364.prime⟩
noncomputable def split : SplitData 1101283 where
  t0 := Elkies28.K28Z038.datum364.translatedRoot
  t1 := Elkies28.K28Z038.datum365.translatedRoot
  t2 := Elkies28.K28Z038.datum366.translatedRoot
  exponent := Elkies28.K28Z038.datum364.exponent
  root0 := Elkies28.K28Z038.datum364.root
  root1 := Elkies28.K28Z038.datum365.root
  root2 := Elkies28.K28Z038.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85781, by decide⟩ ⟨85782, by decide⟩ ⟨85783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147988) = [(85781, 2), (85782, 2), (85783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum364 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum365 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum366 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum364 (mem428 Elkies28.K28Z038.datum364 hm0) ⟨85781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum365 (mem428 Elkies28.K28Z038.datum365 hm1) ⟨85782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum366 (mem428 Elkies28.K28Z038.datum366 hm2) ⟨85783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147988

namespace Row147989
local instance : Fact (Nat.Prime 1101319) := ⟨Elkies28.K28Z038.datum368.prime⟩
noncomputable def split : SplitData 1101319 where
  t0 := Elkies28.K28Z038.datum368.translatedRoot
  t1 := Elkies28.K28Z038.datum369.translatedRoot
  t2 := Elkies28.K28Z038.datum370.translatedRoot
  exponent := Elkies28.K28Z038.datum368.exponent
  root0 := Elkies28.K28Z038.datum368.root
  root1 := Elkies28.K28Z038.datum369.root
  root2 := Elkies28.K28Z038.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85785, by decide⟩ ⟨85786, by decide⟩ ⟨85787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147989) = [(85785, 2), (85786, 2), (85787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum368 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum369 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum370 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum368 (mem428 Elkies28.K28Z038.datum368 hm0) ⟨85785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum369 (mem428 Elkies28.K28Z038.datum369 hm1) ⟨85786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum370 (mem428 Elkies28.K28Z038.datum370 hm2) ⟨85787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147989

namespace Row147990
local instance : Fact (Nat.Prime 1101473) := ⟨Elkies28.K28Z038.datum381.prime⟩
noncomputable def split : SplitData 1101473 where
  t0 := Elkies28.K28Z038.datum381.translatedRoot
  t1 := Elkies28.K28Z038.datum382.translatedRoot
  t2 := Elkies28.K28Z038.datum383.translatedRoot
  exponent := Elkies28.K28Z038.datum381.exponent
  root0 := Elkies28.K28Z038.datum381.root
  root1 := Elkies28.K28Z038.datum382.root
  root2 := Elkies28.K28Z038.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85798, by decide⟩ ⟨85799, by decide⟩ ⟨85800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147990) = [(85798, 2), (85799, 2), (85800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum381 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum382 ∈ Elkies28.K28C428.rawData := by simp [Elkies28.K28C428.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum383 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum381 (mem428 Elkies28.K28Z038.datum381 hm0) ⟨85798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum382 (mem428 Elkies28.K28Z038.datum382 hm1) ⟨85799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum383 (mem429 Elkies28.K28Z038.datum383 hm2) ⟨85800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147990

namespace Row147991
local instance : Fact (Nat.Prime 1101533) := ⟨Elkies28.K28Z038.datum386.prime⟩
noncomputable def split : SplitData 1101533 where
  t0 := Elkies28.K28Z038.datum386.translatedRoot
  t1 := Elkies28.K28Z038.datum387.translatedRoot
  t2 := Elkies28.K28Z038.datum388.translatedRoot
  exponent := Elkies28.K28Z038.datum386.exponent
  root0 := Elkies28.K28Z038.datum386.root
  root1 := Elkies28.K28Z038.datum387.root
  root2 := Elkies28.K28Z038.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85803, by decide⟩ ⟨85804, by decide⟩ ⟨85805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147991) = [(85803, 2), (85804, 2), (85805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum386 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum387 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum388 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum386 (mem429 Elkies28.K28Z038.datum386 hm0) ⟨85803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum387 (mem429 Elkies28.K28Z038.datum387 hm1) ⟨85804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum388 (mem429 Elkies28.K28Z038.datum388 hm2) ⟨85805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147991

namespace Row147992
local instance : Fact (Nat.Prime 1101767) := ⟨Elkies28.K28Z038.datum401.prime⟩
noncomputable def split : SplitData 1101767 where
  t0 := Elkies28.K28Z038.datum401.translatedRoot
  t1 := Elkies28.K28Z038.datum402.translatedRoot
  t2 := Elkies28.K28Z038.datum403.translatedRoot
  exponent := Elkies28.K28Z038.datum401.exponent
  root0 := Elkies28.K28Z038.datum401.root
  root1 := Elkies28.K28Z038.datum402.root
  root2 := Elkies28.K28Z038.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85818, by decide⟩ ⟨85819, by decide⟩ ⟨85820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147992) = [(85818, 2), (85819, 2), (85820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum401 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum402 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum403 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum401 (mem429 Elkies28.K28Z038.datum401 hm0) ⟨85818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum402 (mem429 Elkies28.K28Z038.datum402 hm1) ⟨85819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum403 (mem429 Elkies28.K28Z038.datum403 hm2) ⟨85820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147992

namespace Row147993
local instance : Fact (Nat.Prime 1101967) := ⟨Elkies28.K28Z038.datum413.prime⟩
noncomputable def split : SplitData 1101967 where
  t0 := Elkies28.K28Z038.datum413.translatedRoot
  t1 := Elkies28.K28Z038.datum414.translatedRoot
  t2 := Elkies28.K28Z038.datum415.translatedRoot
  exponent := Elkies28.K28Z038.datum413.exponent
  root0 := Elkies28.K28Z038.datum413.root
  root1 := Elkies28.K28Z038.datum414.root
  root2 := Elkies28.K28Z038.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85830, by decide⟩ ⟨85831, by decide⟩ ⟨85832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147993) = [(85830, 2), (85831, 2), (85832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum413 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum414 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum415 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum413 (mem429 Elkies28.K28Z038.datum413 hm0) ⟨85830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum414 (mem429 Elkies28.K28Z038.datum414 hm1) ⟨85831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum415 (mem429 Elkies28.K28Z038.datum415 hm2) ⟨85832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147993

namespace Row147994
local instance : Fact (Nat.Prime 1102007) := ⟨Elkies28.K28Z038.datum416.prime⟩
noncomputable def split : SplitData 1102007 where
  t0 := Elkies28.K28Z038.datum416.translatedRoot
  t1 := Elkies28.K28Z038.datum417.translatedRoot
  t2 := Elkies28.K28Z038.datum418.translatedRoot
  exponent := Elkies28.K28Z038.datum416.exponent
  root0 := Elkies28.K28Z038.datum416.root
  root1 := Elkies28.K28Z038.datum417.root
  root2 := Elkies28.K28Z038.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85833, by decide⟩ ⟨85834, by decide⟩ ⟨85835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147994) = [(85833, 2), (85834, 2), (85835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum416 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum417 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum418 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum416 (mem429 Elkies28.K28Z038.datum416 hm0) ⟨85833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum417 (mem429 Elkies28.K28Z038.datum417 hm1) ⟨85834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum418 (mem429 Elkies28.K28Z038.datum418 hm2) ⟨85835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147994

namespace Row147995
local instance : Fact (Nat.Prime 1102111) := ⟨Elkies28.K28Z038.datum421.prime⟩
noncomputable def split : SplitData 1102111 where
  t0 := Elkies28.K28Z038.datum421.translatedRoot
  t1 := Elkies28.K28Z038.datum422.translatedRoot
  t2 := Elkies28.K28Z038.datum423.translatedRoot
  exponent := Elkies28.K28Z038.datum421.exponent
  root0 := Elkies28.K28Z038.datum421.root
  root1 := Elkies28.K28Z038.datum422.root
  root2 := Elkies28.K28Z038.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85838, by decide⟩ ⟨85839, by decide⟩ ⟨85840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147995) = [(85838, 2), (85839, 2), (85840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum421 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum422 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum423 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum421 (mem429 Elkies28.K28Z038.datum421 hm0) ⟨85838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum422 (mem429 Elkies28.K28Z038.datum422 hm1) ⟨85839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum423 (mem429 Elkies28.K28Z038.datum423 hm2) ⟨85840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147995

namespace Row147996
local instance : Fact (Nat.Prime 1102463) := ⟨Elkies28.K28Z038.datum442.prime⟩
noncomputable def split : SplitData 1102463 where
  t0 := Elkies28.K28Z038.datum442.translatedRoot
  t1 := Elkies28.K28Z038.datum443.translatedRoot
  t2 := Elkies28.K28Z038.datum444.translatedRoot
  exponent := Elkies28.K28Z038.datum442.exponent
  root0 := Elkies28.K28Z038.datum442.root
  root1 := Elkies28.K28Z038.datum443.root
  root2 := Elkies28.K28Z038.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85859, by decide⟩ ⟨85860, by decide⟩ ⟨85861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147996) = [(85859, 2), (85860, 2), (85861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum442 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum443 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum444 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum442 (mem429 Elkies28.K28Z038.datum442 hm0) ⟨85859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum443 (mem429 Elkies28.K28Z038.datum443 hm1) ⟨85860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum444 (mem429 Elkies28.K28Z038.datum444 hm2) ⟨85861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147996

namespace Row147997
local instance : Fact (Nat.Prime 1102523) := ⟨Elkies28.K28Z038.datum447.prime⟩
noncomputable def split : SplitData 1102523 where
  t0 := Elkies28.K28Z038.datum447.translatedRoot
  t1 := Elkies28.K28Z038.datum448.translatedRoot
  t2 := Elkies28.K28Z038.datum449.translatedRoot
  exponent := Elkies28.K28Z038.datum447.exponent
  root0 := Elkies28.K28Z038.datum447.root
  root1 := Elkies28.K28Z038.datum448.root
  root2 := Elkies28.K28Z038.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85864, by decide⟩ ⟨85865, by decide⟩ ⟨85866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147997) = [(85864, 2), (85865, 2), (85866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum447 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum448 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum449 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum447 (mem429 Elkies28.K28Z038.datum447 hm0) ⟨85864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum448 (mem429 Elkies28.K28Z038.datum448 hm1) ⟨85865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum449 (mem429 Elkies28.K28Z038.datum449 hm2) ⟨85866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147997

namespace Row147998
local instance : Fact (Nat.Prime 1102679) := ⟨Elkies28.K28Z038.datum454.prime⟩
noncomputable def split : SplitData 1102679 where
  t0 := Elkies28.K28Z038.datum454.translatedRoot
  t1 := Elkies28.K28Z038.datum455.translatedRoot
  t2 := Elkies28.K28Z038.datum456.translatedRoot
  exponent := Elkies28.K28Z038.datum454.exponent
  root0 := Elkies28.K28Z038.datum454.root
  root1 := Elkies28.K28Z038.datum455.root
  root2 := Elkies28.K28Z038.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85871, by decide⟩ ⟨85872, by decide⟩ ⟨85873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147998) = [(85871, 2), (85872, 2), (85873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum454 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum455 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum456 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum454 (mem429 Elkies28.K28Z038.datum454 hm0) ⟨85871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum455 (mem429 Elkies28.K28Z038.datum455 hm1) ⟨85872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum456 (mem429 Elkies28.K28Z038.datum456 hm2) ⟨85873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147998

namespace Row147999
local instance : Fact (Nat.Prime 1102681) := ⟨Elkies28.K28Z038.datum457.prime⟩
noncomputable def split : SplitData 1102681 where
  t0 := Elkies28.K28Z038.datum457.translatedRoot
  t1 := Elkies28.K28Z038.datum458.translatedRoot
  t2 := Elkies28.K28Z038.datum459.translatedRoot
  exponent := Elkies28.K28Z038.datum457.exponent
  root0 := Elkies28.K28Z038.datum457.root
  root1 := Elkies28.K28Z038.datum458.root
  root2 := Elkies28.K28Z038.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85874, by decide⟩ ⟨85875, by decide⟩ ⟨85876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147999) = [(85874, 2), (85875, 2), (85876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum457 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum458 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum459 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum457 (mem429 Elkies28.K28Z038.datum457 hm0) ⟨85874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum458 (mem429 Elkies28.K28Z038.datum458 hm1) ⟨85875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum459 (mem429 Elkies28.K28Z038.datum459 hm2) ⟨85876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147999

namespace Row148000
local instance : Fact (Nat.Prime 1102979) := ⟨Elkies28.K28Z038.datum476.prime⟩
noncomputable def split : SplitData 1102979 where
  t0 := Elkies28.K28Z038.datum476.translatedRoot
  t1 := Elkies28.K28Z038.datum477.translatedRoot
  t2 := Elkies28.K28Z038.datum478.translatedRoot
  exponent := Elkies28.K28Z038.datum476.exponent
  root0 := Elkies28.K28Z038.datum476.root
  root1 := Elkies28.K28Z038.datum477.root
  root2 := Elkies28.K28Z038.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85893, by decide⟩ ⟨85894, by decide⟩ ⟨85895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148000) = [(85893, 2), (85894, 2), (85895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum476 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum477 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum478 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum476 (mem429 Elkies28.K28Z038.datum476 hm0) ⟨85893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum477 (mem429 Elkies28.K28Z038.datum477 hm1) ⟨85894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum478 (mem429 Elkies28.K28Z038.datum478 hm2) ⟨85895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148000

namespace Row148001
local instance : Fact (Nat.Prime 1102999) := ⟨Elkies28.K28Z038.datum480.prime⟩
noncomputable def split : SplitData 1102999 where
  t0 := Elkies28.K28Z038.datum480.translatedRoot
  t1 := Elkies28.K28Z038.datum481.translatedRoot
  t2 := Elkies28.K28Z038.datum482.translatedRoot
  exponent := Elkies28.K28Z038.datum480.exponent
  root0 := Elkies28.K28Z038.datum480.root
  root1 := Elkies28.K28Z038.datum481.root
  root2 := Elkies28.K28Z038.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85897, by decide⟩ ⟨85898, by decide⟩ ⟨85899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148001) = [(85897, 2), (85898, 2), (85899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum480 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum481 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum482 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum480 (mem429 Elkies28.K28Z038.datum480 hm0) ⟨85897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum481 (mem429 Elkies28.K28Z038.datum481 hm1) ⟨85898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum482 (mem429 Elkies28.K28Z038.datum482 hm2) ⟨85899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148001

namespace Row148002
local instance : Fact (Nat.Prime 1103059) := ⟨Elkies28.K28Z038.datum485.prime⟩
noncomputable def split : SplitData 1103059 where
  t0 := Elkies28.K28Z038.datum485.translatedRoot
  t1 := Elkies28.K28Z038.datum486.translatedRoot
  t2 := Elkies28.K28Z038.datum487.translatedRoot
  exponent := Elkies28.K28Z038.datum485.exponent
  root0 := Elkies28.K28Z038.datum485.root
  root1 := Elkies28.K28Z038.datum486.root
  root2 := Elkies28.K28Z038.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85902, by decide⟩ ⟨85903, by decide⟩ ⟨85904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148002) = [(85902, 2), (85903, 2), (85904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum485 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum486 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum487 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum485 (mem429 Elkies28.K28Z038.datum485 hm0) ⟨85902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum486 (mem429 Elkies28.K28Z038.datum486 hm1) ⟨85903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum487 (mem429 Elkies28.K28Z038.datum487 hm2) ⟨85904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148002

namespace Row148003
local instance : Fact (Nat.Prime 1103107) := ⟨Elkies28.K28Z038.datum490.prime⟩
noncomputable def split : SplitData 1103107 where
  t0 := Elkies28.K28Z038.datum490.translatedRoot
  t1 := Elkies28.K28Z038.datum491.translatedRoot
  t2 := Elkies28.K28Z038.datum492.translatedRoot
  exponent := Elkies28.K28Z038.datum490.exponent
  root0 := Elkies28.K28Z038.datum490.root
  root1 := Elkies28.K28Z038.datum491.root
  root2 := Elkies28.K28Z038.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85907, by decide⟩ ⟨85908, by decide⟩ ⟨85909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148003) = [(85907, 2), (85908, 2), (85909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum490 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum491 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum492 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum490 (mem429 Elkies28.K28Z038.datum490 hm0) ⟨85907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum491 (mem429 Elkies28.K28Z038.datum491 hm1) ⟨85908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum492 (mem429 Elkies28.K28Z038.datum492 hm2) ⟨85909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148003

namespace Row148004
local instance : Fact (Nat.Prime 1103143) := ⟨Elkies28.K28Z038.datum494.prime⟩
noncomputable def split : SplitData 1103143 where
  t0 := Elkies28.K28Z038.datum494.translatedRoot
  t1 := Elkies28.K28Z038.datum495.translatedRoot
  t2 := Elkies28.K28Z038.datum496.translatedRoot
  exponent := Elkies28.K28Z038.datum494.exponent
  root0 := Elkies28.K28Z038.datum494.root
  root1 := Elkies28.K28Z038.datum495.root
  root2 := Elkies28.K28Z038.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85911, by decide⟩ ⟨85912, by decide⟩ ⟨85913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148004) = [(85911, 2), (85912, 2), (85913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum494 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum495 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum496 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum494 (mem429 Elkies28.K28Z038.datum494 hm0) ⟨85911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum495 (mem429 Elkies28.K28Z038.datum495 hm1) ⟨85912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum496 (mem429 Elkies28.K28Z038.datum496 hm2) ⟨85913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148004

namespace Row148005
local instance : Fact (Nat.Prime 1103183) := ⟨Elkies28.K28Z038.datum497.prime⟩
noncomputable def split : SplitData 1103183 where
  t0 := Elkies28.K28Z038.datum497.translatedRoot
  t1 := Elkies28.K28Z038.datum498.translatedRoot
  t2 := Elkies28.K28Z038.datum499.translatedRoot
  exponent := Elkies28.K28Z038.datum497.exponent
  root0 := Elkies28.K28Z038.datum497.root
  root1 := Elkies28.K28Z038.datum498.root
  root2 := Elkies28.K28Z038.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85914, by decide⟩ ⟨85915, by decide⟩ ⟨85916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148005) = [(85914, 2), (85915, 2), (85916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum497 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum498 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum499 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum497 (mem429 Elkies28.K28Z038.datum497 hm0) ⟨85914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum498 (mem429 Elkies28.K28Z038.datum498 hm1) ⟨85915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum499 (mem429 Elkies28.K28Z038.datum499 hm2) ⟨85916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148005

namespace Row148006
local instance : Fact (Nat.Prime 1103257) := ⟨Elkies28.K28Z038.datum503.prime⟩
noncomputable def split : SplitData 1103257 where
  t0 := Elkies28.K28Z038.datum503.translatedRoot
  t1 := Elkies28.K28Z038.datum504.translatedRoot
  t2 := Elkies28.K28Z038.datum505.translatedRoot
  exponent := Elkies28.K28Z038.datum503.exponent
  root0 := Elkies28.K28Z038.datum503.root
  root1 := Elkies28.K28Z038.datum504.root
  root2 := Elkies28.K28Z038.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85920, by decide⟩ ⟨85921, by decide⟩ ⟨85922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148006) = [(85920, 2), (85921, 2), (85922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum503 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum504 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum505 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum503 (mem429 Elkies28.K28Z038.datum503 hm0) ⟨85920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum504 (mem429 Elkies28.K28Z038.datum504 hm1) ⟨85921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum505 (mem429 Elkies28.K28Z038.datum505 hm2) ⟨85922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148006

namespace Row148007
local instance : Fact (Nat.Prime 1103279) := ⟨Elkies28.K28Z038.datum506.prime⟩
noncomputable def split : SplitData 1103279 where
  t0 := Elkies28.K28Z038.datum506.translatedRoot
  t1 := Elkies28.K28Z038.datum507.translatedRoot
  t2 := Elkies28.K28Z038.datum508.translatedRoot
  exponent := Elkies28.K28Z038.datum506.exponent
  root0 := Elkies28.K28Z038.datum506.root
  root1 := Elkies28.K28Z038.datum507.root
  root2 := Elkies28.K28Z038.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85923, by decide⟩ ⟨85924, by decide⟩ ⟨85925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148007) = [(85923, 2), (85924, 2), (85925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum506 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum507 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum508 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum506 (mem429 Elkies28.K28Z038.datum506 hm0) ⟨85923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum507 (mem429 Elkies28.K28Z038.datum507 hm1) ⟨85924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum508 (mem429 Elkies28.K28Z038.datum508 hm2) ⟨85925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148007

namespace Row148008
local instance : Fact (Nat.Prime 1103339) := ⟨Elkies28.K28Z038.datum510.prime⟩
noncomputable def split : SplitData 1103339 where
  t0 := Elkies28.K28Z038.datum510.translatedRoot
  t1 := Elkies28.K28Z038.datum511.translatedRoot
  t2 := Elkies28.K28Z038.datum512.translatedRoot
  exponent := Elkies28.K28Z038.datum510.exponent
  root0 := Elkies28.K28Z038.datum510.root
  root1 := Elkies28.K28Z038.datum511.root
  root2 := Elkies28.K28Z038.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85927, by decide⟩ ⟨85928, by decide⟩ ⟨85929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148008) = [(85927, 2), (85928, 2), (85929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum510 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum511 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum512 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum510 (mem429 Elkies28.K28Z038.datum510 hm0) ⟨85927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum511 (mem429 Elkies28.K28Z038.datum511 hm1) ⟨85928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum512 (mem429 Elkies28.K28Z038.datum512 hm2) ⟨85929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148008

namespace Row148009
local instance : Fact (Nat.Prime 1103449) := ⟨Elkies28.K28Z038.datum517.prime⟩
noncomputable def split : SplitData 1103449 where
  t0 := Elkies28.K28Z038.datum517.translatedRoot
  t1 := Elkies28.K28Z038.datum518.translatedRoot
  t2 := Elkies28.K28Z038.datum519.translatedRoot
  exponent := Elkies28.K28Z038.datum517.exponent
  root0 := Elkies28.K28Z038.datum517.root
  root1 := Elkies28.K28Z038.datum518.root
  root2 := Elkies28.K28Z038.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85934, by decide⟩ ⟨85935, by decide⟩ ⟨85936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148009) = [(85934, 2), (85935, 2), (85936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum517 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum518 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum519 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum517 (mem429 Elkies28.K28Z038.datum517 hm0) ⟨85934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum518 (mem429 Elkies28.K28Z038.datum518 hm1) ⟨85935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum519 (mem429 Elkies28.K28Z038.datum519 hm2) ⟨85936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148009

namespace Row148010
local instance : Fact (Nat.Prime 1103497) := ⟨Elkies28.K28Z038.datum520.prime⟩
noncomputable def split : SplitData 1103497 where
  t0 := Elkies28.K28Z038.datum520.translatedRoot
  t1 := Elkies28.K28Z038.datum521.translatedRoot
  t2 := Elkies28.K28Z038.datum522.translatedRoot
  exponent := Elkies28.K28Z038.datum520.exponent
  root0 := Elkies28.K28Z038.datum520.root
  root1 := Elkies28.K28Z038.datum521.root
  root2 := Elkies28.K28Z038.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85937, by decide⟩ ⟨85938, by decide⟩ ⟨85939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148010) = [(85937, 2), (85938, 2), (85939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum520 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum521 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum522 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum520 (mem429 Elkies28.K28Z038.datum520 hm0) ⟨85937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum521 (mem429 Elkies28.K28Z038.datum521 hm1) ⟨85938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum522 (mem429 Elkies28.K28Z038.datum522 hm2) ⟨85939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148010

namespace Row148011
local instance : Fact (Nat.Prime 1103639) := ⟨Elkies28.K28Z038.datum529.prime⟩
noncomputable def split : SplitData 1103639 where
  t0 := Elkies28.K28Z038.datum529.translatedRoot
  t1 := Elkies28.K28Z038.datum530.translatedRoot
  t2 := Elkies28.K28Z038.datum531.translatedRoot
  exponent := Elkies28.K28Z038.datum529.exponent
  root0 := Elkies28.K28Z038.datum529.root
  root1 := Elkies28.K28Z038.datum530.root
  root2 := Elkies28.K28Z038.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85946, by decide⟩ ⟨85947, by decide⟩ ⟨85948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148011) = [(85946, 2), (85947, 2), (85948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum529 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum530 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum531 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum529 (mem429 Elkies28.K28Z038.datum529 hm0) ⟨85946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum530 (mem429 Elkies28.K28Z038.datum530 hm1) ⟨85947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum531 (mem429 Elkies28.K28Z038.datum531 hm2) ⟨85948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148011

namespace Row148012
local instance : Fact (Nat.Prime 1103749) := ⟨Elkies28.K28Z038.datum534.prime⟩
noncomputable def split : SplitData 1103749 where
  t0 := Elkies28.K28Z038.datum534.translatedRoot
  t1 := Elkies28.K28Z038.datum535.translatedRoot
  t2 := Elkies28.K28Z038.datum536.translatedRoot
  exponent := Elkies28.K28Z038.datum534.exponent
  root0 := Elkies28.K28Z038.datum534.root
  root1 := Elkies28.K28Z038.datum535.root
  root2 := Elkies28.K28Z038.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85951, by decide⟩ ⟨85952, by decide⟩ ⟨85953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148012) = [(85951, 2), (85952, 2), (85953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum534 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum535 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum536 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum534 (mem429 Elkies28.K28Z038.datum534 hm0) ⟨85951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum535 (mem429 Elkies28.K28Z038.datum535 hm1) ⟨85952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum536 (mem429 Elkies28.K28Z038.datum536 hm2) ⟨85953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148012

namespace Row148013
local instance : Fact (Nat.Prime 1103779) := ⟨Elkies28.K28Z038.datum537.prime⟩
noncomputable def split : SplitData 1103779 where
  t0 := Elkies28.K28Z038.datum537.translatedRoot
  t1 := Elkies28.K28Z038.datum538.translatedRoot
  t2 := Elkies28.K28Z038.datum539.translatedRoot
  exponent := Elkies28.K28Z038.datum537.exponent
  root0 := Elkies28.K28Z038.datum537.root
  root1 := Elkies28.K28Z038.datum538.root
  root2 := Elkies28.K28Z038.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85954, by decide⟩ ⟨85955, by decide⟩ ⟨85956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148013) = [(85954, 2), (85955, 2), (85956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum537 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum538 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum539 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum537 (mem429 Elkies28.K28Z038.datum537 hm0) ⟨85954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum538 (mem429 Elkies28.K28Z038.datum538 hm1) ⟨85955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum539 (mem429 Elkies28.K28Z038.datum539 hm2) ⟨85956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148013

namespace Row148014
local instance : Fact (Nat.Prime 1103911) := ⟨Elkies28.K28Z038.datum546.prime⟩
noncomputable def split : SplitData 1103911 where
  t0 := Elkies28.K28Z038.datum546.translatedRoot
  t1 := Elkies28.K28Z038.datum547.translatedRoot
  t2 := Elkies28.K28Z038.datum548.translatedRoot
  exponent := Elkies28.K28Z038.datum546.exponent
  root0 := Elkies28.K28Z038.datum546.root
  root1 := Elkies28.K28Z038.datum547.root
  root2 := Elkies28.K28Z038.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85963, by decide⟩ ⟨85964, by decide⟩ ⟨85965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148014) = [(85963, 2), (85964, 2), (85965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum546 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum547 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum548 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum546 (mem429 Elkies28.K28Z038.datum546 hm0) ⟨85963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum547 (mem429 Elkies28.K28Z038.datum547 hm1) ⟨85964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum548 (mem429 Elkies28.K28Z038.datum548 hm2) ⟨85965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148014

namespace Row148015
local instance : Fact (Nat.Prime 1103933) := ⟨Elkies28.K28Z038.datum550.prime⟩
noncomputable def split : SplitData 1103933 where
  t0 := Elkies28.K28Z038.datum550.translatedRoot
  t1 := Elkies28.K28Z038.datum551.translatedRoot
  t2 := Elkies28.K28Z038.datum552.translatedRoot
  exponent := Elkies28.K28Z038.datum550.exponent
  root0 := Elkies28.K28Z038.datum550.root
  root1 := Elkies28.K28Z038.datum551.root
  root2 := Elkies28.K28Z038.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85967, by decide⟩ ⟨85968, by decide⟩ ⟨85969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148015) = [(85967, 2), (85968, 2), (85969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum550 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum551 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum552 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum550 (mem429 Elkies28.K28Z038.datum550 hm0) ⟨85967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum551 (mem429 Elkies28.K28Z038.datum551 hm1) ⟨85968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum552 (mem429 Elkies28.K28Z038.datum552 hm2) ⟨85969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148015

namespace Row148016
local instance : Fact (Nat.Prime 1104241) := ⟨Elkies28.K28Z038.datum563.prime⟩
noncomputable def split : SplitData 1104241 where
  t0 := Elkies28.K28Z038.datum563.translatedRoot
  t1 := Elkies28.K28Z038.datum564.translatedRoot
  t2 := Elkies28.K28Z038.datum565.translatedRoot
  exponent := Elkies28.K28Z038.datum563.exponent
  root0 := Elkies28.K28Z038.datum563.root
  root1 := Elkies28.K28Z038.datum564.root
  root2 := Elkies28.K28Z038.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85980, by decide⟩ ⟨85981, by decide⟩ ⟨85982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148016) = [(85980, 2), (85981, 2), (85982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum563 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum564 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum565 ∈ Elkies28.K28C429.rawData := by simp [Elkies28.K28C429.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum563 (mem429 Elkies28.K28Z038.datum563 hm0) ⟨85980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum564 (mem429 Elkies28.K28Z038.datum564 hm1) ⟨85981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum565 (mem429 Elkies28.K28Z038.datum565 hm2) ⟨85982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148016

namespace Row148017
local instance : Fact (Nat.Prime 1104619) := ⟨Elkies28.K28Z038.datum583.prime⟩
noncomputable def split : SplitData 1104619 where
  t0 := Elkies28.K28Z038.datum583.translatedRoot
  t1 := Elkies28.K28Z038.datum584.translatedRoot
  t2 := Elkies28.K28Z038.datum585.translatedRoot
  exponent := Elkies28.K28Z038.datum583.exponent
  root0 := Elkies28.K28Z038.datum583.root
  root1 := Elkies28.K28Z038.datum584.root
  root2 := Elkies28.K28Z038.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86000, by decide⟩ ⟨86001, by decide⟩ ⟨86002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148017) = [(86000, 2), (86001, 2), (86002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum583 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum584 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum585 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum583 (mem430 Elkies28.K28Z038.datum583 hm0) ⟨86000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum584 (mem430 Elkies28.K28Z038.datum584 hm1) ⟨86001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum585 (mem430 Elkies28.K28Z038.datum585 hm2) ⟨86002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148017

namespace Row148018
local instance : Fact (Nat.Prime 1104703) := ⟨Elkies28.K28Z038.datum588.prime⟩
noncomputable def split : SplitData 1104703 where
  t0 := Elkies28.K28Z038.datum588.translatedRoot
  t1 := Elkies28.K28Z038.datum589.translatedRoot
  t2 := Elkies28.K28Z038.datum590.translatedRoot
  exponent := Elkies28.K28Z038.datum588.exponent
  root0 := Elkies28.K28Z038.datum588.root
  root1 := Elkies28.K28Z038.datum589.root
  root2 := Elkies28.K28Z038.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86005, by decide⟩ ⟨86006, by decide⟩ ⟨86007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148018) = [(86005, 2), (86006, 2), (86007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum588 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum589 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum590 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum588 (mem430 Elkies28.K28Z038.datum588 hm0) ⟨86005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum589 (mem430 Elkies28.K28Z038.datum589 hm1) ⟨86006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum590 (mem430 Elkies28.K28Z038.datum590 hm2) ⟨86007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148018

namespace Row148019
local instance : Fact (Nat.Prime 1104769) := ⟨Elkies28.K28Z038.datum596.prime⟩
noncomputable def split : SplitData 1104769 where
  t0 := Elkies28.K28Z038.datum596.translatedRoot
  t1 := Elkies28.K28Z038.datum597.translatedRoot
  t2 := Elkies28.K28Z038.datum598.translatedRoot
  exponent := Elkies28.K28Z038.datum596.exponent
  root0 := Elkies28.K28Z038.datum596.root
  root1 := Elkies28.K28Z038.datum597.root
  root2 := Elkies28.K28Z038.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86013, by decide⟩ ⟨86014, by decide⟩ ⟨86015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148019) = [(86013, 2), (86014, 2), (86015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum596 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum597 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum598 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum596 (mem430 Elkies28.K28Z038.datum596 hm0) ⟨86013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum597 (mem430 Elkies28.K28Z038.datum597 hm1) ⟨86014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum598 (mem430 Elkies28.K28Z038.datum598 hm2) ⟨86015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148019

namespace Row148020
local instance : Fact (Nat.Prime 1105333) := ⟨Elkies28.K28Z038.datum627.prime⟩
noncomputable def split : SplitData 1105333 where
  t0 := Elkies28.K28Z038.datum627.translatedRoot
  t1 := Elkies28.K28Z038.datum628.translatedRoot
  t2 := Elkies28.K28Z038.datum629.translatedRoot
  exponent := Elkies28.K28Z038.datum627.exponent
  root0 := Elkies28.K28Z038.datum627.root
  root1 := Elkies28.K28Z038.datum628.root
  root2 := Elkies28.K28Z038.datum629.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86044, by decide⟩ ⟨86045, by decide⟩ ⟨86046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148020) = [(86044, 2), (86045, 2), (86046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum627 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum628 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum629 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum627 (mem430 Elkies28.K28Z038.datum627 hm0) ⟨86044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum628 (mem430 Elkies28.K28Z038.datum628 hm1) ⟨86045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum629 (mem430 Elkies28.K28Z038.datum629 hm2) ⟨86046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148020

namespace Row148021
local instance : Fact (Nat.Prime 1105397) := ⟨Elkies28.K28Z038.datum632.prime⟩
noncomputable def split : SplitData 1105397 where
  t0 := Elkies28.K28Z038.datum632.translatedRoot
  t1 := Elkies28.K28Z038.datum633.translatedRoot
  t2 := Elkies28.K28Z038.datum634.translatedRoot
  exponent := Elkies28.K28Z038.datum632.exponent
  root0 := Elkies28.K28Z038.datum632.root
  root1 := Elkies28.K28Z038.datum633.root
  root2 := Elkies28.K28Z038.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86049, by decide⟩ ⟨86050, by decide⟩ ⟨86051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148021) = [(86049, 2), (86050, 2), (86051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum632 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum633 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum634 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum632 (mem430 Elkies28.K28Z038.datum632 hm0) ⟨86049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum633 (mem430 Elkies28.K28Z038.datum633 hm1) ⟨86050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum634 (mem430 Elkies28.K28Z038.datum634 hm2) ⟨86051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148021

namespace Row148022
local instance : Fact (Nat.Prime 1105519) := ⟨Elkies28.K28Z038.datum638.prime⟩
noncomputable def split : SplitData 1105519 where
  t0 := Elkies28.K28Z038.datum638.translatedRoot
  t1 := Elkies28.K28Z038.datum639.translatedRoot
  t2 := Elkies28.K28Z038.datum640.translatedRoot
  exponent := Elkies28.K28Z038.datum638.exponent
  root0 := Elkies28.K28Z038.datum638.root
  root1 := Elkies28.K28Z038.datum639.root
  root2 := Elkies28.K28Z038.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86055, by decide⟩ ⟨86056, by decide⟩ ⟨86057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148022) = [(86055, 2), (86056, 2), (86057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum638 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum639 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum640 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum638 (mem430 Elkies28.K28Z038.datum638 hm0) ⟨86055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum639 (mem430 Elkies28.K28Z038.datum639 hm1) ⟨86056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum640 (mem430 Elkies28.K28Z038.datum640 hm2) ⟨86057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148022

namespace Row148023
local instance : Fact (Nat.Prime 1105583) := ⟨Elkies28.K28Z038.datum643.prime⟩
noncomputable def split : SplitData 1105583 where
  t0 := Elkies28.K28Z038.datum643.translatedRoot
  t1 := Elkies28.K28Z038.datum644.translatedRoot
  t2 := Elkies28.K28Z038.datum645.translatedRoot
  exponent := Elkies28.K28Z038.datum643.exponent
  root0 := Elkies28.K28Z038.datum643.root
  root1 := Elkies28.K28Z038.datum644.root
  root2 := Elkies28.K28Z038.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86060, by decide⟩ ⟨86061, by decide⟩ ⟨86062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148023) = [(86060, 2), (86061, 2), (86062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum643 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum644 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum645 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum643 (mem430 Elkies28.K28Z038.datum643 hm0) ⟨86060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum644 (mem430 Elkies28.K28Z038.datum644 hm1) ⟨86061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum645 (mem430 Elkies28.K28Z038.datum645 hm2) ⟨86062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148023

namespace Row148024
local instance : Fact (Nat.Prime 1105589) := ⟨Elkies28.K28Z038.datum646.prime⟩
noncomputable def split : SplitData 1105589 where
  t0 := Elkies28.K28Z038.datum646.translatedRoot
  t1 := Elkies28.K28Z038.datum647.translatedRoot
  t2 := Elkies28.K28Z038.datum648.translatedRoot
  exponent := Elkies28.K28Z038.datum646.exponent
  root0 := Elkies28.K28Z038.datum646.root
  root1 := Elkies28.K28Z038.datum647.root
  root2 := Elkies28.K28Z038.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86063, by decide⟩ ⟨86064, by decide⟩ ⟨86065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148024) = [(86063, 2), (86064, 2), (86065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum646 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum647 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum648 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum646 (mem430 Elkies28.K28Z038.datum646 hm0) ⟨86063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum647 (mem430 Elkies28.K28Z038.datum647 hm1) ⟨86064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum648 (mem430 Elkies28.K28Z038.datum648 hm2) ⟨86065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148024

namespace Row148025
local instance : Fact (Nat.Prime 1105607) := ⟨Elkies28.K28Z038.datum649.prime⟩
noncomputable def split : SplitData 1105607 where
  t0 := Elkies28.K28Z038.datum649.translatedRoot
  t1 := Elkies28.K28Z038.datum650.translatedRoot
  t2 := Elkies28.K28Z038.datum651.translatedRoot
  exponent := Elkies28.K28Z038.datum649.exponent
  root0 := Elkies28.K28Z038.datum649.root
  root1 := Elkies28.K28Z038.datum650.root
  root2 := Elkies28.K28Z038.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86066, by decide⟩ ⟨86067, by decide⟩ ⟨86068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148025) = [(86066, 2), (86067, 2), (86068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum649 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum650 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum651 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum649 (mem430 Elkies28.K28Z038.datum649 hm0) ⟨86066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum650 (mem430 Elkies28.K28Z038.datum650 hm1) ⟨86067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum651 (mem430 Elkies28.K28Z038.datum651 hm2) ⟨86068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148025

namespace Row148026
local instance : Fact (Nat.Prime 1105613) := ⟨Elkies28.K28Z038.datum652.prime⟩
noncomputable def split : SplitData 1105613 where
  t0 := Elkies28.K28Z038.datum652.translatedRoot
  t1 := Elkies28.K28Z038.datum653.translatedRoot
  t2 := Elkies28.K28Z038.datum654.translatedRoot
  exponent := Elkies28.K28Z038.datum652.exponent
  root0 := Elkies28.K28Z038.datum652.root
  root1 := Elkies28.K28Z038.datum653.root
  root2 := Elkies28.K28Z038.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86069, by decide⟩ ⟨86070, by decide⟩ ⟨86071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148026) = [(86069, 2), (86070, 2), (86071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum652 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum653 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum654 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum652 (mem430 Elkies28.K28Z038.datum652 hm0) ⟨86069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum653 (mem430 Elkies28.K28Z038.datum653 hm1) ⟨86070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum654 (mem430 Elkies28.K28Z038.datum654 hm2) ⟨86071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148026

namespace Row148027
local instance : Fact (Nat.Prime 1105847) := ⟨Elkies28.K28Z038.datum666.prime⟩
noncomputable def split : SplitData 1105847 where
  t0 := Elkies28.K28Z038.datum666.translatedRoot
  t1 := Elkies28.K28Z038.datum667.translatedRoot
  t2 := Elkies28.K28Z038.datum668.translatedRoot
  exponent := Elkies28.K28Z038.datum666.exponent
  root0 := Elkies28.K28Z038.datum666.root
  root1 := Elkies28.K28Z038.datum667.root
  root2 := Elkies28.K28Z038.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86083, by decide⟩ ⟨86084, by decide⟩ ⟨86085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148027) = [(86083, 2), (86084, 2), (86085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum666 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum667 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum668 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum666 (mem430 Elkies28.K28Z038.datum666 hm0) ⟨86083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum667 (mem430 Elkies28.K28Z038.datum667 hm1) ⟨86084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum668 (mem430 Elkies28.K28Z038.datum668 hm2) ⟨86085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148027

namespace Row148028
local instance : Fact (Nat.Prime 1105879) := ⟨Elkies28.K28Z038.datum671.prime⟩
noncomputable def split : SplitData 1105879 where
  t0 := Elkies28.K28Z038.datum671.translatedRoot
  t1 := Elkies28.K28Z038.datum672.translatedRoot
  t2 := Elkies28.K28Z038.datum673.translatedRoot
  exponent := Elkies28.K28Z038.datum671.exponent
  root0 := Elkies28.K28Z038.datum671.root
  root1 := Elkies28.K28Z038.datum672.root
  root2 := Elkies28.K28Z038.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86088, by decide⟩ ⟨86089, by decide⟩ ⟨86090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148028) = [(86088, 2), (86089, 2), (86090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum671 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum672 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum673 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum671 (mem430 Elkies28.K28Z038.datum671 hm0) ⟨86088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum672 (mem430 Elkies28.K28Z038.datum672 hm1) ⟨86089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum673 (mem430 Elkies28.K28Z038.datum673 hm2) ⟨86090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148028

namespace Row148029
local instance : Fact (Nat.Prime 1106101) := ⟨Elkies28.K28Z038.datum680.prime⟩
noncomputable def split : SplitData 1106101 where
  t0 := Elkies28.K28Z038.datum680.translatedRoot
  t1 := Elkies28.K28Z038.datum681.translatedRoot
  t2 := Elkies28.K28Z038.datum682.translatedRoot
  exponent := Elkies28.K28Z038.datum680.exponent
  root0 := Elkies28.K28Z038.datum680.root
  root1 := Elkies28.K28Z038.datum681.root
  root2 := Elkies28.K28Z038.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86097, by decide⟩ ⟨86098, by decide⟩ ⟨86099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148029) = [(86097, 2), (86098, 2), (86099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum680 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum681 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum682 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum680 (mem430 Elkies28.K28Z038.datum680 hm0) ⟨86097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum681 (mem430 Elkies28.K28Z038.datum681 hm1) ⟨86098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum682 (mem430 Elkies28.K28Z038.datum682 hm2) ⟨86099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148029

namespace Row148030
local instance : Fact (Nat.Prime 1106137) := ⟨Elkies28.K28Z038.datum684.prime⟩
noncomputable def split : SplitData 1106137 where
  t0 := Elkies28.K28Z038.datum684.translatedRoot
  t1 := Elkies28.K28Z038.datum685.translatedRoot
  t2 := Elkies28.K28Z038.datum686.translatedRoot
  exponent := Elkies28.K28Z038.datum684.exponent
  root0 := Elkies28.K28Z038.datum684.root
  root1 := Elkies28.K28Z038.datum685.root
  root2 := Elkies28.K28Z038.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86101, by decide⟩ ⟨86102, by decide⟩ ⟨86103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148030) = [(86101, 2), (86102, 2), (86103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum684 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum685 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum686 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum684 (mem430 Elkies28.K28Z038.datum684 hm0) ⟨86101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum685 (mem430 Elkies28.K28Z038.datum685 hm1) ⟨86102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum686 (mem430 Elkies28.K28Z038.datum686 hm2) ⟨86103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148030

namespace Row148031
local instance : Fact (Nat.Prime 1106179) := ⟨Elkies28.K28Z038.datum689.prime⟩
noncomputable def split : SplitData 1106179 where
  t0 := Elkies28.K28Z038.datum689.translatedRoot
  t1 := Elkies28.K28Z038.datum690.translatedRoot
  t2 := Elkies28.K28Z038.datum691.translatedRoot
  exponent := Elkies28.K28Z038.datum689.exponent
  root0 := Elkies28.K28Z038.datum689.root
  root1 := Elkies28.K28Z038.datum690.root
  root2 := Elkies28.K28Z038.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86106, by decide⟩ ⟨86107, by decide⟩ ⟨86108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148031) = [(86106, 2), (86107, 2), (86108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum689 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum690 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum691 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum689 (mem430 Elkies28.K28Z038.datum689 hm0) ⟨86106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum690 (mem430 Elkies28.K28Z038.datum690 hm1) ⟨86107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum691 (mem430 Elkies28.K28Z038.datum691 hm2) ⟨86108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148031

namespace Row148032
local instance : Fact (Nat.Prime 1106243) := ⟨Elkies28.K28Z038.datum696.prime⟩
noncomputable def split : SplitData 1106243 where
  t0 := Elkies28.K28Z038.datum696.translatedRoot
  t1 := Elkies28.K28Z038.datum697.translatedRoot
  t2 := Elkies28.K28Z038.datum698.translatedRoot
  exponent := Elkies28.K28Z038.datum696.exponent
  root0 := Elkies28.K28Z038.datum696.root
  root1 := Elkies28.K28Z038.datum697.root
  root2 := Elkies28.K28Z038.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86113, by decide⟩ ⟨86114, by decide⟩ ⟨86115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148032) = [(86113, 2), (86114, 2), (86115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum696 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum697 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum698 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum696 (mem430 Elkies28.K28Z038.datum696 hm0) ⟨86113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum697 (mem430 Elkies28.K28Z038.datum697 hm1) ⟨86114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum698 (mem430 Elkies28.K28Z038.datum698 hm2) ⟨86115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148032

namespace Row148033
local instance : Fact (Nat.Prime 1106267) := ⟨Elkies28.K28Z038.datum701.prime⟩
noncomputable def split : SplitData 1106267 where
  t0 := Elkies28.K28Z038.datum701.translatedRoot
  t1 := Elkies28.K28Z038.datum702.translatedRoot
  t2 := Elkies28.K28Z038.datum703.translatedRoot
  exponent := Elkies28.K28Z038.datum701.exponent
  root0 := Elkies28.K28Z038.datum701.root
  root1 := Elkies28.K28Z038.datum702.root
  root2 := Elkies28.K28Z038.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86118, by decide⟩ ⟨86119, by decide⟩ ⟨86120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148033) = [(86118, 2), (86119, 2), (86120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum701 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum702 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum703 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum701 (mem430 Elkies28.K28Z038.datum701 hm0) ⟨86118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum702 (mem430 Elkies28.K28Z038.datum702 hm1) ⟨86119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum703 (mem430 Elkies28.K28Z038.datum703 hm2) ⟨86120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148033

namespace Row148034
local instance : Fact (Nat.Prime 1106381) := ⟨Elkies28.K28Z038.datum706.prime⟩
noncomputable def split : SplitData 1106381 where
  t0 := Elkies28.K28Z038.datum706.translatedRoot
  t1 := Elkies28.K28Z038.datum707.translatedRoot
  t2 := Elkies28.K28Z038.datum708.translatedRoot
  exponent := Elkies28.K28Z038.datum706.exponent
  root0 := Elkies28.K28Z038.datum706.root
  root1 := Elkies28.K28Z038.datum707.root
  root2 := Elkies28.K28Z038.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86123, by decide⟩ ⟨86124, by decide⟩ ⟨86125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148034) = [(86123, 2), (86124, 2), (86125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum706 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum707 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum708 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum706 (mem430 Elkies28.K28Z038.datum706 hm0) ⟨86123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum707 (mem430 Elkies28.K28Z038.datum707 hm1) ⟨86124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum708 (mem430 Elkies28.K28Z038.datum708 hm2) ⟨86125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148034

namespace Row148035
local instance : Fact (Nat.Prime 1106419) := ⟨Elkies28.K28Z038.datum711.prime⟩
noncomputable def split : SplitData 1106419 where
  t0 := Elkies28.K28Z038.datum711.translatedRoot
  t1 := Elkies28.K28Z038.datum712.translatedRoot
  t2 := Elkies28.K28Z038.datum713.translatedRoot
  exponent := Elkies28.K28Z038.datum711.exponent
  root0 := Elkies28.K28Z038.datum711.root
  root1 := Elkies28.K28Z038.datum712.root
  root2 := Elkies28.K28Z038.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86128, by decide⟩ ⟨86129, by decide⟩ ⟨86130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148035) = [(86128, 2), (86129, 2), (86130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum711 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum712 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum713 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum711 (mem430 Elkies28.K28Z038.datum711 hm0) ⟨86128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum712 (mem430 Elkies28.K28Z038.datum712 hm1) ⟨86129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum713 (mem430 Elkies28.K28Z038.datum713 hm2) ⟨86130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148035

namespace Row148036
local instance : Fact (Nat.Prime 1106447) := ⟨Elkies28.K28Z038.datum715.prime⟩
noncomputable def split : SplitData 1106447 where
  t0 := Elkies28.K28Z038.datum715.translatedRoot
  t1 := Elkies28.K28Z038.datum716.translatedRoot
  t2 := Elkies28.K28Z038.datum717.translatedRoot
  exponent := Elkies28.K28Z038.datum715.exponent
  root0 := Elkies28.K28Z038.datum715.root
  root1 := Elkies28.K28Z038.datum716.root
  root2 := Elkies28.K28Z038.datum717.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86132, by decide⟩ ⟨86133, by decide⟩ ⟨86134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148036) = [(86132, 2), (86133, 2), (86134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum715 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum716 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum717 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum715 (mem430 Elkies28.K28Z038.datum715 hm0) ⟨86132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum716 (mem430 Elkies28.K28Z038.datum716 hm1) ⟨86133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum717 (mem430 Elkies28.K28Z038.datum717 hm2) ⟨86134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148036

namespace Row148037
local instance : Fact (Nat.Prime 1106477) := ⟨Elkies28.K28Z038.datum718.prime⟩
noncomputable def split : SplitData 1106477 where
  t0 := Elkies28.K28Z038.datum718.translatedRoot
  t1 := Elkies28.K28Z038.datum719.translatedRoot
  t2 := Elkies28.K28Z038.datum720.translatedRoot
  exponent := Elkies28.K28Z038.datum718.exponent
  root0 := Elkies28.K28Z038.datum718.root
  root1 := Elkies28.K28Z038.datum719.root
  root2 := Elkies28.K28Z038.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86135, by decide⟩ ⟨86136, by decide⟩ ⟨86137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148037) = [(86135, 2), (86136, 2), (86137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum718 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum719 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum720 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum718 (mem430 Elkies28.K28Z038.datum718 hm0) ⟨86135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum719 (mem430 Elkies28.K28Z038.datum719 hm1) ⟨86136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum720 (mem430 Elkies28.K28Z038.datum720 hm2) ⟨86137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148037

namespace Row148038
local instance : Fact (Nat.Prime 1106491) := ⟨Elkies28.K28Z038.datum721.prime⟩
noncomputable def split : SplitData 1106491 where
  t0 := Elkies28.K28Z038.datum721.translatedRoot
  t1 := Elkies28.K28Z038.datum722.translatedRoot
  t2 := Elkies28.K28Z038.datum723.translatedRoot
  exponent := Elkies28.K28Z038.datum721.exponent
  root0 := Elkies28.K28Z038.datum721.root
  root1 := Elkies28.K28Z038.datum722.root
  root2 := Elkies28.K28Z038.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86138, by decide⟩ ⟨86139, by decide⟩ ⟨86140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148038) = [(86138, 2), (86139, 2), (86140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum721 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum722 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum723 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum721 (mem430 Elkies28.K28Z038.datum721 hm0) ⟨86138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum722 (mem430 Elkies28.K28Z038.datum722 hm1) ⟨86139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum723 (mem430 Elkies28.K28Z038.datum723 hm2) ⟨86140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148038

namespace Row148039
local instance : Fact (Nat.Prime 1106527) := ⟨Elkies28.K28Z038.datum724.prime⟩
noncomputable def split : SplitData 1106527 where
  t0 := Elkies28.K28Z038.datum724.translatedRoot
  t1 := Elkies28.K28Z038.datum725.translatedRoot
  t2 := Elkies28.K28Z038.datum726.translatedRoot
  exponent := Elkies28.K28Z038.datum724.exponent
  root0 := Elkies28.K28Z038.datum724.root
  root1 := Elkies28.K28Z038.datum725.root
  root2 := Elkies28.K28Z038.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86141, by decide⟩ ⟨86142, by decide⟩ ⟨86143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148039) = [(86141, 2), (86142, 2), (86143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum724 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum725 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum726 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum724 (mem430 Elkies28.K28Z038.datum724 hm0) ⟨86141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum725 (mem430 Elkies28.K28Z038.datum725 hm1) ⟨86142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum726 (mem430 Elkies28.K28Z038.datum726 hm2) ⟨86143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148039

namespace Row148040
local instance : Fact (Nat.Prime 1106569) := ⟨Elkies28.K28Z038.datum730.prime⟩
noncomputable def split : SplitData 1106569 where
  t0 := Elkies28.K28Z038.datum730.translatedRoot
  t1 := Elkies28.K28Z038.datum731.translatedRoot
  t2 := Elkies28.K28Z038.datum732.translatedRoot
  exponent := Elkies28.K28Z038.datum730.exponent
  root0 := Elkies28.K28Z038.datum730.root
  root1 := Elkies28.K28Z038.datum731.root
  root2 := Elkies28.K28Z038.datum732.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86147, by decide⟩ ⟨86148, by decide⟩ ⟨86149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148040) = [(86147, 2), (86148, 2), (86149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum730 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum731 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum732 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum730 (mem430 Elkies28.K28Z038.datum730 hm0) ⟨86147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum731 (mem430 Elkies28.K28Z038.datum731 hm1) ⟨86148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum732 (mem430 Elkies28.K28Z038.datum732 hm2) ⟨86149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148040

namespace Row148041
local instance : Fact (Nat.Prime 1106621) := ⟨Elkies28.K28Z038.datum734.prime⟩
noncomputable def split : SplitData 1106621 where
  t0 := Elkies28.K28Z038.datum734.translatedRoot
  t1 := Elkies28.K28Z038.datum735.translatedRoot
  t2 := Elkies28.K28Z038.datum736.translatedRoot
  exponent := Elkies28.K28Z038.datum734.exponent
  root0 := Elkies28.K28Z038.datum734.root
  root1 := Elkies28.K28Z038.datum735.root
  root2 := Elkies28.K28Z038.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86151, by decide⟩ ⟨86152, by decide⟩ ⟨86153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148041) = [(86151, 2), (86152, 2), (86153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum734 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum735 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum736 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum734 (mem430 Elkies28.K28Z038.datum734 hm0) ⟨86151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum735 (mem430 Elkies28.K28Z038.datum735 hm1) ⟨86152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum736 (mem430 Elkies28.K28Z038.datum736 hm2) ⟨86153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148041

namespace Row148042
local instance : Fact (Nat.Prime 1106687) := ⟨Elkies28.K28Z038.datum740.prime⟩
noncomputable def split : SplitData 1106687 where
  t0 := Elkies28.K28Z038.datum740.translatedRoot
  t1 := Elkies28.K28Z038.datum741.translatedRoot
  t2 := Elkies28.K28Z038.datum742.translatedRoot
  exponent := Elkies28.K28Z038.datum740.exponent
  root0 := Elkies28.K28Z038.datum740.root
  root1 := Elkies28.K28Z038.datum741.root
  root2 := Elkies28.K28Z038.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86157, by decide⟩ ⟨86158, by decide⟩ ⟨86159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148042) = [(86157, 2), (86158, 2), (86159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum740 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum741 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum742 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum740 (mem430 Elkies28.K28Z038.datum740 hm0) ⟨86157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum741 (mem430 Elkies28.K28Z038.datum741 hm1) ⟨86158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum742 (mem430 Elkies28.K28Z038.datum742 hm2) ⟨86159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148042

namespace Row148043
local instance : Fact (Nat.Prime 1106689) := ⟨Elkies28.K28Z038.datum743.prime⟩
noncomputable def split : SplitData 1106689 where
  t0 := Elkies28.K28Z038.datum743.translatedRoot
  t1 := Elkies28.K28Z038.datum744.translatedRoot
  t2 := Elkies28.K28Z038.datum745.translatedRoot
  exponent := Elkies28.K28Z038.datum743.exponent
  root0 := Elkies28.K28Z038.datum743.root
  root1 := Elkies28.K28Z038.datum744.root
  root2 := Elkies28.K28Z038.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86160, by decide⟩ ⟨86161, by decide⟩ ⟨86162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148043) = [(86160, 2), (86161, 2), (86162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum743 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum744 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum745 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum743 (mem430 Elkies28.K28Z038.datum743 hm0) ⟨86160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum744 (mem430 Elkies28.K28Z038.datum744 hm1) ⟨86161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum745 (mem430 Elkies28.K28Z038.datum745 hm2) ⟨86162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148043

namespace Row148044
local instance : Fact (Nat.Prime 1106909) := ⟨Elkies28.K28Z038.datum758.prime⟩
noncomputable def split : SplitData 1106909 where
  t0 := Elkies28.K28Z038.datum758.translatedRoot
  t1 := Elkies28.K28Z038.datum759.translatedRoot
  t2 := Elkies28.K28Z038.datum760.translatedRoot
  exponent := Elkies28.K28Z038.datum758.exponent
  root0 := Elkies28.K28Z038.datum758.root
  root1 := Elkies28.K28Z038.datum759.root
  root2 := Elkies28.K28Z038.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86175, by decide⟩ ⟨86176, by decide⟩ ⟨86177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148044) = [(86175, 2), (86176, 2), (86177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum758 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum759 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum760 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum758 (mem430 Elkies28.K28Z038.datum758 hm0) ⟨86175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum759 (mem430 Elkies28.K28Z038.datum759 hm1) ⟨86176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum760 (mem430 Elkies28.K28Z038.datum760 hm2) ⟨86177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148044

namespace Row148045
local instance : Fact (Nat.Prime 1107157) := ⟨Elkies28.K28Z038.datum775.prime⟩
noncomputable def split : SplitData 1107157 where
  t0 := Elkies28.K28Z038.datum775.translatedRoot
  t1 := Elkies28.K28Z038.datum776.translatedRoot
  t2 := Elkies28.K28Z038.datum777.translatedRoot
  exponent := Elkies28.K28Z038.datum775.exponent
  root0 := Elkies28.K28Z038.datum775.root
  root1 := Elkies28.K28Z038.datum776.root
  root2 := Elkies28.K28Z038.datum777.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86192, by decide⟩ ⟨86193, by decide⟩ ⟨86194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148045) = [(86192, 2), (86193, 2), (86194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum775 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum776 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum777 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum775 (mem430 Elkies28.K28Z038.datum775 hm0) ⟨86192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum776 (mem430 Elkies28.K28Z038.datum776 hm1) ⟨86193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum777 (mem430 Elkies28.K28Z038.datum777 hm2) ⟨86194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148045

namespace Row148046
local instance : Fact (Nat.Prime 1107203) := ⟨Elkies28.K28Z038.datum778.prime⟩
noncomputable def split : SplitData 1107203 where
  t0 := Elkies28.K28Z038.datum778.translatedRoot
  t1 := Elkies28.K28Z038.datum779.translatedRoot
  t2 := Elkies28.K28Z038.datum780.translatedRoot
  exponent := Elkies28.K28Z038.datum778.exponent
  root0 := Elkies28.K28Z038.datum778.root
  root1 := Elkies28.K28Z038.datum779.root
  root2 := Elkies28.K28Z038.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86195, by decide⟩ ⟨86196, by decide⟩ ⟨86197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148046) = [(86195, 2), (86196, 2), (86197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum778 (mem430 Elkies28.K28Z038.datum778 hm0) ⟨86195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum779 (mem430 Elkies28.K28Z038.datum779 hm1) ⟨86196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum780 (mem430 Elkies28.K28Z038.datum780 hm2) ⟨86197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148046

namespace Row148047
local instance : Fact (Nat.Prime 1107269) := ⟨Elkies28.K28Z038.datum782.prime⟩
noncomputable def split : SplitData 1107269 where
  t0 := Elkies28.K28Z038.datum782.translatedRoot
  t1 := Elkies28.K28Z038.datum783.translatedRoot
  t2 := Elkies28.K28Z038.datum784.translatedRoot
  exponent := Elkies28.K28Z038.datum782.exponent
  root0 := Elkies28.K28Z038.datum782.root
  root1 := Elkies28.K28Z038.datum783.root
  root2 := Elkies28.K28Z038.datum784.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86199, by decide⟩ ⟨86200, by decide⟩ ⟨86201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148047) = [(86199, 2), (86200, 2), (86201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ Elkies28.K28C430.rawData := by simp [Elkies28.K28C430.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum782 (mem430 Elkies28.K28Z038.datum782 hm0) ⟨86199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum783 (mem431 Elkies28.K28Z038.datum783 hm1) ⟨86200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum784 (mem431 Elkies28.K28Z038.datum784 hm2) ⟨86201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148047

def part000 : List (Fin 149155) := [rowFin 147948, rowFin 147949, rowFin 147950, rowFin 147951, rowFin 147952, rowFin 147953, rowFin 147954, rowFin 147955, rowFin 147956, rowFin 147957]

def part001 : List (Fin 149155) := [rowFin 147958, rowFin 147959, rowFin 147960, rowFin 147961, rowFin 147962, rowFin 147963, rowFin 147964, rowFin 147965, rowFin 147966, rowFin 147967]

def part002 : List (Fin 149155) := [rowFin 147968, rowFin 147969, rowFin 147970, rowFin 147971, rowFin 147972, rowFin 147973, rowFin 147974, rowFin 147975, rowFin 147976, rowFin 147977]

def part003 : List (Fin 149155) := [rowFin 147978, rowFin 147979, rowFin 147980, rowFin 147981, rowFin 147982, rowFin 147983, rowFin 147984, rowFin 147985, rowFin 147986, rowFin 147987]

def part004 : List (Fin 149155) := [rowFin 147988, rowFin 147989, rowFin 147990, rowFin 147991, rowFin 147992, rowFin 147993, rowFin 147994, rowFin 147995, rowFin 147996, rowFin 147997]

def part005 : List (Fin 149155) := [rowFin 147998, rowFin 147999, rowFin 148000, rowFin 148001, rowFin 148002, rowFin 148003, rowFin 148004, rowFin 148005, rowFin 148006, rowFin 148007]

def part006 : List (Fin 149155) := [rowFin 148008, rowFin 148009, rowFin 148010, rowFin 148011, rowFin 148012, rowFin 148013, rowFin 148014, rowFin 148015, rowFin 148016, rowFin 148017]

def part007 : List (Fin 149155) := [rowFin 148018, rowFin 148019, rowFin 148020, rowFin 148021, rowFin 148022, rowFin 148023, rowFin 148024, rowFin 148025, rowFin 148026, rowFin 148027]

def part008 : List (Fin 149155) := [rowFin 148028, rowFin 148029, rowFin 148030, rowFin 148031, rowFin 148032, rowFin 148033, rowFin 148034, rowFin 148035, rowFin 148036, rowFin 148037]

def part009 : List (Fin 149155) := [rowFin 148038, rowFin 148039, rowFin 148040, rowFin 148041, rowFin 148042, rowFin 148043, rowFin 148044, rowFin 148045, rowFin 148046, rowFin 148047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147948.done (And.intro Row147949.done (And.intro Row147950.done (And.intro Row147951.done (And.intro Row147952.done (And.intro Row147953.done (And.intro Row147954.done (And.intro Row147955.done (And.intro Row147956.done (Row147957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147958.done (And.intro Row147959.done (And.intro Row147960.done (And.intro Row147961.done (And.intro Row147962.done (And.intro Row147963.done (And.intro Row147964.done (And.intro Row147965.done (And.intro Row147966.done (Row147967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147968.done (And.intro Row147969.done (And.intro Row147970.done (And.intro Row147971.done (And.intro Row147972.done (And.intro Row147973.done (And.intro Row147974.done (And.intro Row147975.done (And.intro Row147976.done (Row147977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147978.done (And.intro Row147979.done (And.intro Row147980.done (And.intro Row147981.done (And.intro Row147982.done (And.intro Row147983.done (And.intro Row147984.done (And.intro Row147985.done (And.intro Row147986.done (Row147987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147988.done (And.intro Row147989.done (And.intro Row147990.done (And.intro Row147991.done (And.intro Row147992.done (And.intro Row147993.done (And.intro Row147994.done (And.intro Row147995.done (And.intro Row147996.done (Row147997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147998.done (And.intro Row147999.done (And.intro Row148000.done (And.intro Row148001.done (And.intro Row148002.done (And.intro Row148003.done (And.intro Row148004.done (And.intro Row148005.done (And.intro Row148006.done (Row148007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148008.done (And.intro Row148009.done (And.intro Row148010.done (And.intro Row148011.done (And.intro Row148012.done (And.intro Row148013.done (And.intro Row148014.done (And.intro Row148015.done (And.intro Row148016.done (Row148017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148018.done (And.intro Row148019.done (And.intro Row148020.done (And.intro Row148021.done (And.intro Row148022.done (And.intro Row148023.done (And.intro Row148024.done (And.intro Row148025.done (And.intro Row148026.done (Row148027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148028.done (And.intro Row148029.done (And.intro Row148030.done (And.intro Row148031.done (And.intro Row148032.done (And.intro Row148033.done (And.intro Row148034.done (And.intro Row148035.done (And.intro Row148036.done (Row148037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148038.done (And.intro Row148039.done (And.intro Row148040.done (And.intro Row148041.done (And.intro Row148042.done (And.intro Row148043.done (And.intro Row148044.done (And.intro Row148045.done (And.intro Row148046.done (Row148047.done)))))))))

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
end Elkies28.ScalarShards.G144
