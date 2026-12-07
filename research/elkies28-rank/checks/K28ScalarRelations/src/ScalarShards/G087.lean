import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z004

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G087
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem257 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C257.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem258 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C258.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem259 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C259.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem260 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C260.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row142248
local instance : Fact (Nat.Prime 634373) := ⟨Elkies28.K28Z004.datum117.prime⟩
noncomputable def split : SplitData 634373 where
  t0 := Elkies28.K28Z004.datum117.translatedRoot
  t1 := Elkies28.K28Z004.datum118.translatedRoot
  t2 := Elkies28.K28Z004.datum119.translatedRoot
  exponent := Elkies28.K28Z004.datum117.exponent
  root0 := Elkies28.K28Z004.datum117.root
  root1 := Elkies28.K28Z004.datum118.root
  root2 := Elkies28.K28Z004.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51534, by decide⟩ ⟨51535, by decide⟩ ⟨51536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142248) = [(51534, 2), (51535, 2), (51536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum117 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum118 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum119 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum117 (mem257 Elkies28.K28Z004.datum117 hm0) ⟨51534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum118 (mem257 Elkies28.K28Z004.datum118 hm1) ⟨51535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum119 (mem257 Elkies28.K28Z004.datum119 hm2) ⟨51536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142248

namespace Row142249
local instance : Fact (Nat.Prime 634397) := ⟨Elkies28.K28Z004.datum120.prime⟩
noncomputable def split : SplitData 634397 where
  t0 := Elkies28.K28Z004.datum120.translatedRoot
  t1 := Elkies28.K28Z004.datum121.translatedRoot
  t2 := Elkies28.K28Z004.datum122.translatedRoot
  exponent := Elkies28.K28Z004.datum120.exponent
  root0 := Elkies28.K28Z004.datum120.root
  root1 := Elkies28.K28Z004.datum121.root
  root2 := Elkies28.K28Z004.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51537, by decide⟩ ⟨51538, by decide⟩ ⟨51539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142249) = [(51537, 2), (51538, 2), (51539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum120 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum121 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum122 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum120 (mem257 Elkies28.K28Z004.datum120 hm0) ⟨51537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum121 (mem257 Elkies28.K28Z004.datum121 hm1) ⟨51538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum122 (mem257 Elkies28.K28Z004.datum122 hm2) ⟨51539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142249

namespace Row142250
local instance : Fact (Nat.Prime 634471) := ⟨Elkies28.K28Z004.datum124.prime⟩
noncomputable def split : SplitData 634471 where
  t0 := Elkies28.K28Z004.datum124.translatedRoot
  t1 := Elkies28.K28Z004.datum125.translatedRoot
  t2 := Elkies28.K28Z004.datum126.translatedRoot
  exponent := Elkies28.K28Z004.datum124.exponent
  root0 := Elkies28.K28Z004.datum124.root
  root1 := Elkies28.K28Z004.datum125.root
  root2 := Elkies28.K28Z004.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51541, by decide⟩ ⟨51542, by decide⟩ ⟨51543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142250) = [(51541, 2), (51542, 2), (51543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum124 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum125 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum126 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum124 (mem257 Elkies28.K28Z004.datum124 hm0) ⟨51541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum125 (mem257 Elkies28.K28Z004.datum125 hm1) ⟨51542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum126 (mem257 Elkies28.K28Z004.datum126 hm2) ⟨51543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142250

namespace Row142251
local instance : Fact (Nat.Prime 634519) := ⟨Elkies28.K28Z004.datum128.prime⟩
noncomputable def split : SplitData 634519 where
  t0 := Elkies28.K28Z004.datum128.translatedRoot
  t1 := Elkies28.K28Z004.datum129.translatedRoot
  t2 := Elkies28.K28Z004.datum130.translatedRoot
  exponent := Elkies28.K28Z004.datum128.exponent
  root0 := Elkies28.K28Z004.datum128.root
  root1 := Elkies28.K28Z004.datum129.root
  root2 := Elkies28.K28Z004.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51545, by decide⟩ ⟨51546, by decide⟩ ⟨51547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142251) = [(51545, 2), (51546, 2), (51547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum128 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum129 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum130 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum128 (mem257 Elkies28.K28Z004.datum128 hm0) ⟨51545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum129 (mem257 Elkies28.K28Z004.datum129 hm1) ⟨51546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum130 (mem257 Elkies28.K28Z004.datum130 hm2) ⟨51547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142251

namespace Row142252
local instance : Fact (Nat.Prime 634541) := ⟨Elkies28.K28Z004.datum131.prime⟩
noncomputable def split : SplitData 634541 where
  t0 := Elkies28.K28Z004.datum131.translatedRoot
  t1 := Elkies28.K28Z004.datum132.translatedRoot
  t2 := Elkies28.K28Z004.datum133.translatedRoot
  exponent := Elkies28.K28Z004.datum131.exponent
  root0 := Elkies28.K28Z004.datum131.root
  root1 := Elkies28.K28Z004.datum132.root
  root2 := Elkies28.K28Z004.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51548, by decide⟩ ⟨51549, by decide⟩ ⟨51550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142252) = [(51548, 2), (51549, 2), (51550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum131 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum132 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum133 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum131 (mem257 Elkies28.K28Z004.datum131 hm0) ⟨51548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum132 (mem257 Elkies28.K28Z004.datum132 hm1) ⟨51549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum133 (mem257 Elkies28.K28Z004.datum133 hm2) ⟨51550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142252

namespace Row142253
local instance : Fact (Nat.Prime 634741) := ⟨Elkies28.K28Z004.datum144.prime⟩
noncomputable def split : SplitData 634741 where
  t0 := Elkies28.K28Z004.datum144.translatedRoot
  t1 := Elkies28.K28Z004.datum145.translatedRoot
  t2 := Elkies28.K28Z004.datum146.translatedRoot
  exponent := Elkies28.K28Z004.datum144.exponent
  root0 := Elkies28.K28Z004.datum144.root
  root1 := Elkies28.K28Z004.datum145.root
  root2 := Elkies28.K28Z004.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51561, by decide⟩ ⟨51562, by decide⟩ ⟨51563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142253) = [(51561, 2), (51562, 2), (51563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum144 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum145 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum146 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum144 (mem257 Elkies28.K28Z004.datum144 hm0) ⟨51561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum145 (mem257 Elkies28.K28Z004.datum145 hm1) ⟨51562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum146 (mem257 Elkies28.K28Z004.datum146 hm2) ⟨51563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142253

namespace Row142254
local instance : Fact (Nat.Prime 634747) := ⟨Elkies28.K28Z004.datum147.prime⟩
noncomputable def split : SplitData 634747 where
  t0 := Elkies28.K28Z004.datum147.translatedRoot
  t1 := Elkies28.K28Z004.datum148.translatedRoot
  t2 := Elkies28.K28Z004.datum149.translatedRoot
  exponent := Elkies28.K28Z004.datum147.exponent
  root0 := Elkies28.K28Z004.datum147.root
  root1 := Elkies28.K28Z004.datum148.root
  root2 := Elkies28.K28Z004.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51564, by decide⟩ ⟨51565, by decide⟩ ⟨51566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142254) = [(51564, 2), (51565, 2), (51566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum147 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum148 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum149 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum147 (mem257 Elkies28.K28Z004.datum147 hm0) ⟨51564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum148 (mem257 Elkies28.K28Z004.datum148 hm1) ⟨51565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum149 (mem257 Elkies28.K28Z004.datum149 hm2) ⟨51566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142254

namespace Row142255
local instance : Fact (Nat.Prime 634807) := ⟨Elkies28.K28Z004.datum153.prime⟩
noncomputable def split : SplitData 634807 where
  t0 := Elkies28.K28Z004.datum153.translatedRoot
  t1 := Elkies28.K28Z004.datum154.translatedRoot
  t2 := Elkies28.K28Z004.datum155.translatedRoot
  exponent := Elkies28.K28Z004.datum153.exponent
  root0 := Elkies28.K28Z004.datum153.root
  root1 := Elkies28.K28Z004.datum154.root
  root2 := Elkies28.K28Z004.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51570, by decide⟩ ⟨51571, by decide⟩ ⟨51572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142255) = [(51570, 2), (51571, 2), (51572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum153 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum154 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum155 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum153 (mem257 Elkies28.K28Z004.datum153 hm0) ⟨51570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum154 (mem257 Elkies28.K28Z004.datum154 hm1) ⟨51571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum155 (mem257 Elkies28.K28Z004.datum155 hm2) ⟨51572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142255

namespace Row142256
local instance : Fact (Nat.Prime 634979) := ⟨Elkies28.K28Z004.datum169.prime⟩
noncomputable def split : SplitData 634979 where
  t0 := Elkies28.K28Z004.datum169.translatedRoot
  t1 := Elkies28.K28Z004.datum170.translatedRoot
  t2 := Elkies28.K28Z004.datum171.translatedRoot
  exponent := Elkies28.K28Z004.datum169.exponent
  root0 := Elkies28.K28Z004.datum169.root
  root1 := Elkies28.K28Z004.datum170.root
  root2 := Elkies28.K28Z004.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51586, by decide⟩ ⟨51587, by decide⟩ ⟨51588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142256) = [(51586, 2), (51587, 2), (51588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum169 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum170 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum171 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum169 (mem257 Elkies28.K28Z004.datum169 hm0) ⟨51586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum170 (mem257 Elkies28.K28Z004.datum170 hm1) ⟨51587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum171 (mem257 Elkies28.K28Z004.datum171 hm2) ⟨51588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142256

namespace Row142257
local instance : Fact (Nat.Prime 635197) := ⟨Elkies28.K28Z004.datum177.prime⟩
noncomputable def split : SplitData 635197 where
  t0 := Elkies28.K28Z004.datum177.translatedRoot
  t1 := Elkies28.K28Z004.datum178.translatedRoot
  t2 := Elkies28.K28Z004.datum179.translatedRoot
  exponent := Elkies28.K28Z004.datum177.exponent
  root0 := Elkies28.K28Z004.datum177.root
  root1 := Elkies28.K28Z004.datum178.root
  root2 := Elkies28.K28Z004.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51594, by decide⟩ ⟨51595, by decide⟩ ⟨51596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142257) = [(51594, 2), (51595, 2), (51596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum177 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum178 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum179 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum177 (mem257 Elkies28.K28Z004.datum177 hm0) ⟨51594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum178 (mem257 Elkies28.K28Z004.datum178 hm1) ⟨51595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum179 (mem257 Elkies28.K28Z004.datum179 hm2) ⟨51596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142257

namespace Row142258
local instance : Fact (Nat.Prime 635279) := ⟨Elkies28.K28Z004.datum184.prime⟩
noncomputable def split : SplitData 635279 where
  t0 := Elkies28.K28Z004.datum184.translatedRoot
  t1 := Elkies28.K28Z004.datum185.translatedRoot
  t2 := Elkies28.K28Z004.datum186.translatedRoot
  exponent := Elkies28.K28Z004.datum184.exponent
  root0 := Elkies28.K28Z004.datum184.root
  root1 := Elkies28.K28Z004.datum185.root
  root2 := Elkies28.K28Z004.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51601, by decide⟩ ⟨51602, by decide⟩ ⟨51603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142258) = [(51601, 2), (51602, 2), (51603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum184 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum185 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum186 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum184 (mem258 Elkies28.K28Z004.datum184 hm0) ⟨51601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum185 (mem258 Elkies28.K28Z004.datum185 hm1) ⟨51602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum186 (mem258 Elkies28.K28Z004.datum186 hm2) ⟨51603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142258

namespace Row142259
local instance : Fact (Nat.Prime 635287) := ⟨Elkies28.K28Z004.datum187.prime⟩
noncomputable def split : SplitData 635287 where
  t0 := Elkies28.K28Z004.datum187.translatedRoot
  t1 := Elkies28.K28Z004.datum188.translatedRoot
  t2 := Elkies28.K28Z004.datum189.translatedRoot
  exponent := Elkies28.K28Z004.datum187.exponent
  root0 := Elkies28.K28Z004.datum187.root
  root1 := Elkies28.K28Z004.datum188.root
  root2 := Elkies28.K28Z004.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51604, by decide⟩ ⟨51605, by decide⟩ ⟨51606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142259) = [(51604, 2), (51605, 2), (51606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum187 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum188 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum189 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum187 (mem258 Elkies28.K28Z004.datum187 hm0) ⟨51604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum188 (mem258 Elkies28.K28Z004.datum188 hm1) ⟨51605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum189 (mem258 Elkies28.K28Z004.datum189 hm2) ⟨51606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142259

namespace Row142260
local instance : Fact (Nat.Prime 635347) := ⟨Elkies28.K28Z004.datum192.prime⟩
noncomputable def split : SplitData 635347 where
  t0 := Elkies28.K28Z004.datum192.translatedRoot
  t1 := Elkies28.K28Z004.datum193.translatedRoot
  t2 := Elkies28.K28Z004.datum194.translatedRoot
  exponent := Elkies28.K28Z004.datum192.exponent
  root0 := Elkies28.K28Z004.datum192.root
  root1 := Elkies28.K28Z004.datum193.root
  root2 := Elkies28.K28Z004.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51609, by decide⟩ ⟨51610, by decide⟩ ⟨51611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142260) = [(51609, 2), (51610, 2), (51611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum192 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum193 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum194 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum192 (mem258 Elkies28.K28Z004.datum192 hm0) ⟨51609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum193 (mem258 Elkies28.K28Z004.datum193 hm1) ⟨51610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum194 (mem258 Elkies28.K28Z004.datum194 hm2) ⟨51611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142260

namespace Row142261
local instance : Fact (Nat.Prime 635363) := ⟨Elkies28.K28Z004.datum198.prime⟩
noncomputable def split : SplitData 635363 where
  t0 := Elkies28.K28Z004.datum198.translatedRoot
  t1 := Elkies28.K28Z004.datum199.translatedRoot
  t2 := Elkies28.K28Z004.datum200.translatedRoot
  exponent := Elkies28.K28Z004.datum198.exponent
  root0 := Elkies28.K28Z004.datum198.root
  root1 := Elkies28.K28Z004.datum199.root
  root2 := Elkies28.K28Z004.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51615, by decide⟩ ⟨51616, by decide⟩ ⟨51617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142261) = [(51615, 2), (51616, 2), (51617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum198 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum199 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum200 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum198 (mem258 Elkies28.K28Z004.datum198 hm0) ⟨51615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum199 (mem258 Elkies28.K28Z004.datum199 hm1) ⟨51616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum200 (mem258 Elkies28.K28Z004.datum200 hm2) ⟨51617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142261

namespace Row142262
local instance : Fact (Nat.Prime 635389) := ⟨Elkies28.K28Z004.datum202.prime⟩
noncomputable def split : SplitData 635389 where
  t0 := Elkies28.K28Z004.datum202.translatedRoot
  t1 := Elkies28.K28Z004.datum203.translatedRoot
  t2 := Elkies28.K28Z004.datum204.translatedRoot
  exponent := Elkies28.K28Z004.datum202.exponent
  root0 := Elkies28.K28Z004.datum202.root
  root1 := Elkies28.K28Z004.datum203.root
  root2 := Elkies28.K28Z004.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51619, by decide⟩ ⟨51620, by decide⟩ ⟨51621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142262) = [(51619, 2), (51620, 2), (51621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum202 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum203 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum204 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum202 (mem258 Elkies28.K28Z004.datum202 hm0) ⟨51619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum203 (mem258 Elkies28.K28Z004.datum203 hm1) ⟨51620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum204 (mem258 Elkies28.K28Z004.datum204 hm2) ⟨51621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142262

namespace Row142263
local instance : Fact (Nat.Prime 635441) := ⟨Elkies28.K28Z004.datum207.prime⟩
noncomputable def split : SplitData 635441 where
  t0 := Elkies28.K28Z004.datum207.translatedRoot
  t1 := Elkies28.K28Z004.datum208.translatedRoot
  t2 := Elkies28.K28Z004.datum209.translatedRoot
  exponent := Elkies28.K28Z004.datum207.exponent
  root0 := Elkies28.K28Z004.datum207.root
  root1 := Elkies28.K28Z004.datum208.root
  root2 := Elkies28.K28Z004.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51624, by decide⟩ ⟨51625, by decide⟩ ⟨51626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142263) = [(51624, 2), (51625, 2), (51626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum207 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum208 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum209 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum207 (mem258 Elkies28.K28Z004.datum207 hm0) ⟨51624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum208 (mem258 Elkies28.K28Z004.datum208 hm1) ⟨51625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum209 (mem258 Elkies28.K28Z004.datum209 hm2) ⟨51626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142263

namespace Row142264
local instance : Fact (Nat.Prime 635449) := ⟨Elkies28.K28Z004.datum210.prime⟩
noncomputable def split : SplitData 635449 where
  t0 := Elkies28.K28Z004.datum210.translatedRoot
  t1 := Elkies28.K28Z004.datum211.translatedRoot
  t2 := Elkies28.K28Z004.datum212.translatedRoot
  exponent := Elkies28.K28Z004.datum210.exponent
  root0 := Elkies28.K28Z004.datum210.root
  root1 := Elkies28.K28Z004.datum211.root
  root2 := Elkies28.K28Z004.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51627, by decide⟩ ⟨51628, by decide⟩ ⟨51629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142264) = [(51627, 2), (51628, 2), (51629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum210 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum211 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum212 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum210 (mem258 Elkies28.K28Z004.datum210 hm0) ⟨51627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum211 (mem258 Elkies28.K28Z004.datum211 hm1) ⟨51628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum212 (mem258 Elkies28.K28Z004.datum212 hm2) ⟨51629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142264

namespace Row142265
local instance : Fact (Nat.Prime 635483) := ⟨Elkies28.K28Z004.datum214.prime⟩
noncomputable def split : SplitData 635483 where
  t0 := Elkies28.K28Z004.datum214.translatedRoot
  t1 := Elkies28.K28Z004.datum215.translatedRoot
  t2 := Elkies28.K28Z004.datum216.translatedRoot
  exponent := Elkies28.K28Z004.datum214.exponent
  root0 := Elkies28.K28Z004.datum214.root
  root1 := Elkies28.K28Z004.datum215.root
  root2 := Elkies28.K28Z004.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51631, by decide⟩ ⟨51632, by decide⟩ ⟨51633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142265) = [(51631, 2), (51632, 2), (51633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum214 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum215 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum216 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum214 (mem258 Elkies28.K28Z004.datum214 hm0) ⟨51631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum215 (mem258 Elkies28.K28Z004.datum215 hm1) ⟨51632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum216 (mem258 Elkies28.K28Z004.datum216 hm2) ⟨51633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142265

namespace Row142266
local instance : Fact (Nat.Prime 635507) := ⟨Elkies28.K28Z004.datum217.prime⟩
noncomputable def split : SplitData 635507 where
  t0 := Elkies28.K28Z004.datum217.translatedRoot
  t1 := Elkies28.K28Z004.datum218.translatedRoot
  t2 := Elkies28.K28Z004.datum219.translatedRoot
  exponent := Elkies28.K28Z004.datum217.exponent
  root0 := Elkies28.K28Z004.datum217.root
  root1 := Elkies28.K28Z004.datum218.root
  root2 := Elkies28.K28Z004.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51634, by decide⟩ ⟨51635, by decide⟩ ⟨51636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142266) = [(51634, 2), (51635, 2), (51636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum217 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum218 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum219 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum217 (mem258 Elkies28.K28Z004.datum217 hm0) ⟨51634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum218 (mem258 Elkies28.K28Z004.datum218 hm1) ⟨51635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum219 (mem258 Elkies28.K28Z004.datum219 hm2) ⟨51636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142266

namespace Row142267
local instance : Fact (Nat.Prime 635567) := ⟨Elkies28.K28Z004.datum224.prime⟩
noncomputable def split : SplitData 635567 where
  t0 := Elkies28.K28Z004.datum224.translatedRoot
  t1 := Elkies28.K28Z004.datum225.translatedRoot
  t2 := Elkies28.K28Z004.datum226.translatedRoot
  exponent := Elkies28.K28Z004.datum224.exponent
  root0 := Elkies28.K28Z004.datum224.root
  root1 := Elkies28.K28Z004.datum225.root
  root2 := Elkies28.K28Z004.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51641, by decide⟩ ⟨51642, by decide⟩ ⟨51643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142267) = [(51641, 2), (51642, 2), (51643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum224 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum225 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum226 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum224 (mem258 Elkies28.K28Z004.datum224 hm0) ⟨51641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum225 (mem258 Elkies28.K28Z004.datum225 hm1) ⟨51642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum226 (mem258 Elkies28.K28Z004.datum226 hm2) ⟨51643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142267

namespace Row142268
local instance : Fact (Nat.Prime 635599) := ⟨Elkies28.K28Z004.datum227.prime⟩
noncomputable def split : SplitData 635599 where
  t0 := Elkies28.K28Z004.datum227.translatedRoot
  t1 := Elkies28.K28Z004.datum228.translatedRoot
  t2 := Elkies28.K28Z004.datum229.translatedRoot
  exponent := Elkies28.K28Z004.datum227.exponent
  root0 := Elkies28.K28Z004.datum227.root
  root1 := Elkies28.K28Z004.datum228.root
  root2 := Elkies28.K28Z004.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51644, by decide⟩ ⟨51645, by decide⟩ ⟨51646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142268) = [(51644, 2), (51645, 2), (51646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum227 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum228 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum229 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum227 (mem258 Elkies28.K28Z004.datum227 hm0) ⟨51644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum228 (mem258 Elkies28.K28Z004.datum228 hm1) ⟨51645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum229 (mem258 Elkies28.K28Z004.datum229 hm2) ⟨51646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142268

namespace Row142269
local instance : Fact (Nat.Prime 635617) := ⟨Elkies28.K28Z004.datum231.prime⟩
noncomputable def split : SplitData 635617 where
  t0 := Elkies28.K28Z004.datum231.translatedRoot
  t1 := Elkies28.K28Z004.datum232.translatedRoot
  t2 := Elkies28.K28Z004.datum233.translatedRoot
  exponent := Elkies28.K28Z004.datum231.exponent
  root0 := Elkies28.K28Z004.datum231.root
  root1 := Elkies28.K28Z004.datum232.root
  root2 := Elkies28.K28Z004.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51648, by decide⟩ ⟨51649, by decide⟩ ⟨51650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142269) = [(51648, 2), (51649, 2), (51650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum231 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum232 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum233 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum231 (mem258 Elkies28.K28Z004.datum231 hm0) ⟨51648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum232 (mem258 Elkies28.K28Z004.datum232 hm1) ⟨51649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum233 (mem258 Elkies28.K28Z004.datum233 hm2) ⟨51650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142269

namespace Row142270
local instance : Fact (Nat.Prime 635711) := ⟨Elkies28.K28Z004.datum239.prime⟩
noncomputable def split : SplitData 635711 where
  t0 := Elkies28.K28Z004.datum239.translatedRoot
  t1 := Elkies28.K28Z004.datum240.translatedRoot
  t2 := Elkies28.K28Z004.datum241.translatedRoot
  exponent := Elkies28.K28Z004.datum239.exponent
  root0 := Elkies28.K28Z004.datum239.root
  root1 := Elkies28.K28Z004.datum240.root
  root2 := Elkies28.K28Z004.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51656, by decide⟩ ⟨51657, by decide⟩ ⟨51658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142270) = [(51656, 2), (51657, 2), (51658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum239 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum240 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum241 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum239 (mem258 Elkies28.K28Z004.datum239 hm0) ⟨51656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum240 (mem258 Elkies28.K28Z004.datum240 hm1) ⟨51657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum241 (mem258 Elkies28.K28Z004.datum241 hm2) ⟨51658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142270

namespace Row142271
local instance : Fact (Nat.Prime 635737) := ⟨Elkies28.K28Z004.datum244.prime⟩
noncomputable def split : SplitData 635737 where
  t0 := Elkies28.K28Z004.datum244.translatedRoot
  t1 := Elkies28.K28Z004.datum245.translatedRoot
  t2 := Elkies28.K28Z004.datum246.translatedRoot
  exponent := Elkies28.K28Z004.datum244.exponent
  root0 := Elkies28.K28Z004.datum244.root
  root1 := Elkies28.K28Z004.datum245.root
  root2 := Elkies28.K28Z004.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51661, by decide⟩ ⟨51662, by decide⟩ ⟨51663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142271) = [(51661, 2), (51662, 2), (51663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum244 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum245 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum246 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum244 (mem258 Elkies28.K28Z004.datum244 hm0) ⟨51661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum245 (mem258 Elkies28.K28Z004.datum245 hm1) ⟨51662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum246 (mem258 Elkies28.K28Z004.datum246 hm2) ⟨51663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142271

namespace Row142272
local instance : Fact (Nat.Prime 635837) := ⟨Elkies28.K28Z004.datum249.prime⟩
noncomputable def split : SplitData 635837 where
  t0 := Elkies28.K28Z004.datum249.translatedRoot
  t1 := Elkies28.K28Z004.datum250.translatedRoot
  t2 := Elkies28.K28Z004.datum251.translatedRoot
  exponent := Elkies28.K28Z004.datum249.exponent
  root0 := Elkies28.K28Z004.datum249.root
  root1 := Elkies28.K28Z004.datum250.root
  root2 := Elkies28.K28Z004.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51666, by decide⟩ ⟨51667, by decide⟩ ⟨51668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142272) = [(51666, 2), (51667, 2), (51668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum249 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum250 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum251 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum249 (mem258 Elkies28.K28Z004.datum249 hm0) ⟨51666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum250 (mem258 Elkies28.K28Z004.datum250 hm1) ⟨51667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum251 (mem258 Elkies28.K28Z004.datum251 hm2) ⟨51668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142272

namespace Row142273
local instance : Fact (Nat.Prime 635917) := ⟨Elkies28.K28Z004.datum255.prime⟩
noncomputable def split : SplitData 635917 where
  t0 := Elkies28.K28Z004.datum255.translatedRoot
  t1 := Elkies28.K28Z004.datum256.translatedRoot
  t2 := Elkies28.K28Z004.datum257.translatedRoot
  exponent := Elkies28.K28Z004.datum255.exponent
  root0 := Elkies28.K28Z004.datum255.root
  root1 := Elkies28.K28Z004.datum256.root
  root2 := Elkies28.K28Z004.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51672, by decide⟩ ⟨51673, by decide⟩ ⟨51674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142273) = [(51672, 2), (51673, 2), (51674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum255 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum256 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum257 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum255 (mem258 Elkies28.K28Z004.datum255 hm0) ⟨51672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum256 (mem258 Elkies28.K28Z004.datum256 hm1) ⟨51673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum257 (mem258 Elkies28.K28Z004.datum257 hm2) ⟨51674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142273

namespace Row142274
local instance : Fact (Nat.Prime 635977) := ⟨Elkies28.K28Z004.datum261.prime⟩
noncomputable def split : SplitData 635977 where
  t0 := Elkies28.K28Z004.datum261.translatedRoot
  t1 := Elkies28.K28Z004.datum262.translatedRoot
  t2 := Elkies28.K28Z004.datum263.translatedRoot
  exponent := Elkies28.K28Z004.datum261.exponent
  root0 := Elkies28.K28Z004.datum261.root
  root1 := Elkies28.K28Z004.datum262.root
  root2 := Elkies28.K28Z004.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51678, by decide⟩ ⟨51679, by decide⟩ ⟨51680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142274) = [(51678, 2), (51679, 2), (51680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum261 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum262 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum263 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum261 (mem258 Elkies28.K28Z004.datum261 hm0) ⟨51678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum262 (mem258 Elkies28.K28Z004.datum262 hm1) ⟨51679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum263 (mem258 Elkies28.K28Z004.datum263 hm2) ⟨51680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142274

namespace Row142275
local instance : Fact (Nat.Prime 635983) := ⟨Elkies28.K28Z004.datum264.prime⟩
noncomputable def split : SplitData 635983 where
  t0 := Elkies28.K28Z004.datum264.translatedRoot
  t1 := Elkies28.K28Z004.datum265.translatedRoot
  t2 := Elkies28.K28Z004.datum266.translatedRoot
  exponent := Elkies28.K28Z004.datum264.exponent
  root0 := Elkies28.K28Z004.datum264.root
  root1 := Elkies28.K28Z004.datum265.root
  root2 := Elkies28.K28Z004.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51681, by decide⟩ ⟨51682, by decide⟩ ⟨51683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142275) = [(51681, 2), (51682, 2), (51683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum264 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum265 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum266 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum264 (mem258 Elkies28.K28Z004.datum264 hm0) ⟨51681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum265 (mem258 Elkies28.K28Z004.datum265 hm1) ⟨51682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum266 (mem258 Elkies28.K28Z004.datum266 hm2) ⟨51683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142275

namespace Row142276
local instance : Fact (Nat.Prime 636023) := ⟨Elkies28.K28Z004.datum268.prime⟩
noncomputable def split : SplitData 636023 where
  t0 := Elkies28.K28Z004.datum268.translatedRoot
  t1 := Elkies28.K28Z004.datum269.translatedRoot
  t2 := Elkies28.K28Z004.datum270.translatedRoot
  exponent := Elkies28.K28Z004.datum268.exponent
  root0 := Elkies28.K28Z004.datum268.root
  root1 := Elkies28.K28Z004.datum269.root
  root2 := Elkies28.K28Z004.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51685, by decide⟩ ⟨51686, by decide⟩ ⟨51687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142276) = [(51685, 2), (51686, 2), (51687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum268 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum269 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum270 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum268 (mem258 Elkies28.K28Z004.datum268 hm0) ⟨51685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum269 (mem258 Elkies28.K28Z004.datum269 hm1) ⟨51686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum270 (mem258 Elkies28.K28Z004.datum270 hm2) ⟨51687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142276

namespace Row142277
local instance : Fact (Nat.Prime 636137) := ⟨Elkies28.K28Z004.datum277.prime⟩
noncomputable def split : SplitData 636137 where
  t0 := Elkies28.K28Z004.datum277.translatedRoot
  t1 := Elkies28.K28Z004.datum278.translatedRoot
  t2 := Elkies28.K28Z004.datum279.translatedRoot
  exponent := Elkies28.K28Z004.datum277.exponent
  root0 := Elkies28.K28Z004.datum277.root
  root1 := Elkies28.K28Z004.datum278.root
  root2 := Elkies28.K28Z004.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51694, by decide⟩ ⟨51695, by decide⟩ ⟨51696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142277) = [(51694, 2), (51695, 2), (51696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum277 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum278 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum279 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum277 (mem258 Elkies28.K28Z004.datum277 hm0) ⟨51694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum278 (mem258 Elkies28.K28Z004.datum278 hm1) ⟨51695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum279 (mem258 Elkies28.K28Z004.datum279 hm2) ⟨51696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142277

namespace Row142278
local instance : Fact (Nat.Prime 636217) := ⟨Elkies28.K28Z004.datum282.prime⟩
noncomputable def split : SplitData 636217 where
  t0 := Elkies28.K28Z004.datum282.translatedRoot
  t1 := Elkies28.K28Z004.datum283.translatedRoot
  t2 := Elkies28.K28Z004.datum284.translatedRoot
  exponent := Elkies28.K28Z004.datum282.exponent
  root0 := Elkies28.K28Z004.datum282.root
  root1 := Elkies28.K28Z004.datum283.root
  root2 := Elkies28.K28Z004.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51699, by decide⟩ ⟨51700, by decide⟩ ⟨51701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142278) = [(51699, 2), (51700, 2), (51701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum282 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum283 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum284 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum282 (mem258 Elkies28.K28Z004.datum282 hm0) ⟨51699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum283 (mem258 Elkies28.K28Z004.datum283 hm1) ⟨51700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum284 (mem258 Elkies28.K28Z004.datum284 hm2) ⟨51701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142278

namespace Row142279
local instance : Fact (Nat.Prime 636263) := ⟨Elkies28.K28Z004.datum287.prime⟩
noncomputable def split : SplitData 636263 where
  t0 := Elkies28.K28Z004.datum287.translatedRoot
  t1 := Elkies28.K28Z004.datum288.translatedRoot
  t2 := Elkies28.K28Z004.datum289.translatedRoot
  exponent := Elkies28.K28Z004.datum287.exponent
  root0 := Elkies28.K28Z004.datum287.root
  root1 := Elkies28.K28Z004.datum288.root
  root2 := Elkies28.K28Z004.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51704, by decide⟩ ⟨51705, by decide⟩ ⟨51706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142279) = [(51704, 2), (51705, 2), (51706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum287 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum288 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum289 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum287 (mem258 Elkies28.K28Z004.datum287 hm0) ⟨51704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum288 (mem258 Elkies28.K28Z004.datum288 hm1) ⟨51705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum289 (mem258 Elkies28.K28Z004.datum289 hm2) ⟨51706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142279

namespace Row142280
local instance : Fact (Nat.Prime 636407) := ⟨Elkies28.K28Z004.datum298.prime⟩
noncomputable def split : SplitData 636407 where
  t0 := Elkies28.K28Z004.datum298.translatedRoot
  t1 := Elkies28.K28Z004.datum299.translatedRoot
  t2 := Elkies28.K28Z004.datum300.translatedRoot
  exponent := Elkies28.K28Z004.datum298.exponent
  root0 := Elkies28.K28Z004.datum298.root
  root1 := Elkies28.K28Z004.datum299.root
  root2 := Elkies28.K28Z004.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51715, by decide⟩ ⟨51716, by decide⟩ ⟨51717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142280) = [(51715, 2), (51716, 2), (51717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum298 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum299 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum300 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum298 (mem258 Elkies28.K28Z004.datum298 hm0) ⟨51715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum299 (mem258 Elkies28.K28Z004.datum299 hm1) ⟨51716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum300 (mem258 Elkies28.K28Z004.datum300 hm2) ⟨51717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142280

namespace Row142281
local instance : Fact (Nat.Prime 636547) := ⟨Elkies28.K28Z004.datum307.prime⟩
noncomputable def split : SplitData 636547 where
  t0 := Elkies28.K28Z004.datum307.translatedRoot
  t1 := Elkies28.K28Z004.datum308.translatedRoot
  t2 := Elkies28.K28Z004.datum309.translatedRoot
  exponent := Elkies28.K28Z004.datum307.exponent
  root0 := Elkies28.K28Z004.datum307.root
  root1 := Elkies28.K28Z004.datum308.root
  root2 := Elkies28.K28Z004.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51724, by decide⟩ ⟨51725, by decide⟩ ⟨51726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142281) = [(51724, 2), (51725, 2), (51726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum307 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum308 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum309 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum307 (mem258 Elkies28.K28Z004.datum307 hm0) ⟨51724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum308 (mem258 Elkies28.K28Z004.datum308 hm1) ⟨51725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum309 (mem258 Elkies28.K28Z004.datum309 hm2) ⟨51726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142281

namespace Row142282
local instance : Fact (Nat.Prime 636613) := ⟨Elkies28.K28Z004.datum313.prime⟩
noncomputable def split : SplitData 636613 where
  t0 := Elkies28.K28Z004.datum313.translatedRoot
  t1 := Elkies28.K28Z004.datum314.translatedRoot
  t2 := Elkies28.K28Z004.datum315.translatedRoot
  exponent := Elkies28.K28Z004.datum313.exponent
  root0 := Elkies28.K28Z004.datum313.root
  root1 := Elkies28.K28Z004.datum314.root
  root2 := Elkies28.K28Z004.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51730, by decide⟩ ⟨51731, by decide⟩ ⟨51732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142282) = [(51730, 2), (51731, 2), (51732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum313 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum314 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum315 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum313 (mem258 Elkies28.K28Z004.datum313 hm0) ⟨51730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum314 (mem258 Elkies28.K28Z004.datum314 hm1) ⟨51731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum315 (mem258 Elkies28.K28Z004.datum315 hm2) ⟨51732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142282

namespace Row142283
local instance : Fact (Nat.Prime 636721) := ⟨Elkies28.K28Z004.datum320.prime⟩
noncomputable def split : SplitData 636721 where
  t0 := Elkies28.K28Z004.datum320.translatedRoot
  t1 := Elkies28.K28Z004.datum321.translatedRoot
  t2 := Elkies28.K28Z004.datum322.translatedRoot
  exponent := Elkies28.K28Z004.datum320.exponent
  root0 := Elkies28.K28Z004.datum320.root
  root1 := Elkies28.K28Z004.datum321.root
  root2 := Elkies28.K28Z004.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51737, by decide⟩ ⟨51738, by decide⟩ ⟨51739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142283) = [(51737, 2), (51738, 2), (51739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum320 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum321 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum322 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum320 (mem258 Elkies28.K28Z004.datum320 hm0) ⟨51737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum321 (mem258 Elkies28.K28Z004.datum321 hm1) ⟨51738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum322 (mem258 Elkies28.K28Z004.datum322 hm2) ⟨51739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142283

namespace Row142284
local instance : Fact (Nat.Prime 636773) := ⟨Elkies28.K28Z004.datum326.prime⟩
noncomputable def split : SplitData 636773 where
  t0 := Elkies28.K28Z004.datum326.translatedRoot
  t1 := Elkies28.K28Z004.datum327.translatedRoot
  t2 := Elkies28.K28Z004.datum328.translatedRoot
  exponent := Elkies28.K28Z004.datum326.exponent
  root0 := Elkies28.K28Z004.datum326.root
  root1 := Elkies28.K28Z004.datum327.root
  root2 := Elkies28.K28Z004.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51743, by decide⟩ ⟨51744, by decide⟩ ⟨51745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142284) = [(51743, 2), (51744, 2), (51745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum326 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum327 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum328 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum326 (mem258 Elkies28.K28Z004.datum326 hm0) ⟨51743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum327 (mem258 Elkies28.K28Z004.datum327 hm1) ⟨51744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum328 (mem258 Elkies28.K28Z004.datum328 hm2) ⟨51745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142284

namespace Row142285
local instance : Fact (Nat.Prime 636997) := ⟨Elkies28.K28Z004.datum337.prime⟩
noncomputable def split : SplitData 636997 where
  t0 := Elkies28.K28Z004.datum337.translatedRoot
  t1 := Elkies28.K28Z004.datum338.translatedRoot
  t2 := Elkies28.K28Z004.datum339.translatedRoot
  exponent := Elkies28.K28Z004.datum337.exponent
  root0 := Elkies28.K28Z004.datum337.root
  root1 := Elkies28.K28Z004.datum338.root
  root2 := Elkies28.K28Z004.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51754, by decide⟩ ⟨51755, by decide⟩ ⟨51756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142285) = [(51754, 2), (51755, 2), (51756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum337 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum338 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum339 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum337 (mem258 Elkies28.K28Z004.datum337 hm0) ⟨51754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum338 (mem258 Elkies28.K28Z004.datum338 hm1) ⟨51755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum339 (mem258 Elkies28.K28Z004.datum339 hm2) ⟨51756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142285

namespace Row142286
local instance : Fact (Nat.Prime 637283) := ⟨Elkies28.K28Z004.datum348.prime⟩
noncomputable def split : SplitData 637283 where
  t0 := Elkies28.K28Z004.datum348.translatedRoot
  t1 := Elkies28.K28Z004.datum349.translatedRoot
  t2 := Elkies28.K28Z004.datum350.translatedRoot
  exponent := Elkies28.K28Z004.datum348.exponent
  root0 := Elkies28.K28Z004.datum348.root
  root1 := Elkies28.K28Z004.datum349.root
  root2 := Elkies28.K28Z004.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51765, by decide⟩ ⟨51766, by decide⟩ ⟨51767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142286) = [(51765, 2), (51766, 2), (51767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum348 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum349 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum350 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum348 (mem258 Elkies28.K28Z004.datum348 hm0) ⟨51765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum349 (mem258 Elkies28.K28Z004.datum349 hm1) ⟨51766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum350 (mem258 Elkies28.K28Z004.datum350 hm2) ⟨51767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142286

namespace Row142287
local instance : Fact (Nat.Prime 637499) := ⟨Elkies28.K28Z004.datum362.prime⟩
noncomputable def split : SplitData 637499 where
  t0 := Elkies28.K28Z004.datum362.translatedRoot
  t1 := Elkies28.K28Z004.datum363.translatedRoot
  t2 := Elkies28.K28Z004.datum364.translatedRoot
  exponent := Elkies28.K28Z004.datum362.exponent
  root0 := Elkies28.K28Z004.datum362.root
  root1 := Elkies28.K28Z004.datum363.root
  root2 := Elkies28.K28Z004.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51779, by decide⟩ ⟨51780, by decide⟩ ⟨51781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142287) = [(51779, 2), (51780, 2), (51781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum362 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum363 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum364 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum362 (mem258 Elkies28.K28Z004.datum362 hm0) ⟨51779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum363 (mem258 Elkies28.K28Z004.datum363 hm1) ⟨51780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum364 (mem258 Elkies28.K28Z004.datum364 hm2) ⟨51781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142287

namespace Row142288
local instance : Fact (Nat.Prime 637709) := ⟨Elkies28.K28Z004.datum371.prime⟩
noncomputable def split : SplitData 637709 where
  t0 := Elkies28.K28Z004.datum371.translatedRoot
  t1 := Elkies28.K28Z004.datum372.translatedRoot
  t2 := Elkies28.K28Z004.datum373.translatedRoot
  exponent := Elkies28.K28Z004.datum371.exponent
  root0 := Elkies28.K28Z004.datum371.root
  root1 := Elkies28.K28Z004.datum372.root
  root2 := Elkies28.K28Z004.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51788, by decide⟩ ⟨51789, by decide⟩ ⟨51790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142288) = [(51788, 2), (51789, 2), (51790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum371 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum372 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum373 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum371 (mem258 Elkies28.K28Z004.datum371 hm0) ⟨51788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum372 (mem258 Elkies28.K28Z004.datum372 hm1) ⟨51789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum373 (mem258 Elkies28.K28Z004.datum373 hm2) ⟨51790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142288

namespace Row142289
local instance : Fact (Nat.Prime 637717) := ⟨Elkies28.K28Z004.datum375.prime⟩
noncomputable def split : SplitData 637717 where
  t0 := Elkies28.K28Z004.datum375.translatedRoot
  t1 := Elkies28.K28Z004.datum376.translatedRoot
  t2 := Elkies28.K28Z004.datum377.translatedRoot
  exponent := Elkies28.K28Z004.datum375.exponent
  root0 := Elkies28.K28Z004.datum375.root
  root1 := Elkies28.K28Z004.datum376.root
  root2 := Elkies28.K28Z004.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51792, by decide⟩ ⟨51793, by decide⟩ ⟨51794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142289) = [(51792, 2), (51793, 2), (51794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum375 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum376 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum377 ∈ Elkies28.K28C258.rawData := by simp [Elkies28.K28C258.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum375 (mem258 Elkies28.K28Z004.datum375 hm0) ⟨51792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum376 (mem258 Elkies28.K28Z004.datum376 hm1) ⟨51793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum377 (mem258 Elkies28.K28Z004.datum377 hm2) ⟨51794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142289

namespace Row142290
local instance : Fact (Nat.Prime 637781) := ⟨Elkies28.K28Z004.datum383.prime⟩
noncomputable def split : SplitData 637781 where
  t0 := Elkies28.K28Z004.datum383.translatedRoot
  t1 := Elkies28.K28Z004.datum384.translatedRoot
  t2 := Elkies28.K28Z004.datum385.translatedRoot
  exponent := Elkies28.K28Z004.datum383.exponent
  root0 := Elkies28.K28Z004.datum383.root
  root1 := Elkies28.K28Z004.datum384.root
  root2 := Elkies28.K28Z004.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51800, by decide⟩ ⟨51801, by decide⟩ ⟨51802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142290) = [(51800, 2), (51801, 2), (51802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum383 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum384 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum385 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum383 (mem259 Elkies28.K28Z004.datum383 hm0) ⟨51800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum384 (mem259 Elkies28.K28Z004.datum384 hm1) ⟨51801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum385 (mem259 Elkies28.K28Z004.datum385 hm2) ⟨51802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142290

namespace Row142291
local instance : Fact (Nat.Prime 637787) := ⟨Elkies28.K28Z004.datum386.prime⟩
noncomputable def split : SplitData 637787 where
  t0 := Elkies28.K28Z004.datum386.translatedRoot
  t1 := Elkies28.K28Z004.datum387.translatedRoot
  t2 := Elkies28.K28Z004.datum388.translatedRoot
  exponent := Elkies28.K28Z004.datum386.exponent
  root0 := Elkies28.K28Z004.datum386.root
  root1 := Elkies28.K28Z004.datum387.root
  root2 := Elkies28.K28Z004.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51803, by decide⟩ ⟨51804, by decide⟩ ⟨51805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142291) = [(51803, 2), (51804, 2), (51805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum386 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum387 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum388 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum386 (mem259 Elkies28.K28Z004.datum386 hm0) ⟨51803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum387 (mem259 Elkies28.K28Z004.datum387 hm1) ⟨51804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum388 (mem259 Elkies28.K28Z004.datum388 hm2) ⟨51805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142291

namespace Row142292
local instance : Fact (Nat.Prime 637817) := ⟨Elkies28.K28Z004.datum389.prime⟩
noncomputable def split : SplitData 637817 where
  t0 := Elkies28.K28Z004.datum389.translatedRoot
  t1 := Elkies28.K28Z004.datum390.translatedRoot
  t2 := Elkies28.K28Z004.datum391.translatedRoot
  exponent := Elkies28.K28Z004.datum389.exponent
  root0 := Elkies28.K28Z004.datum389.root
  root1 := Elkies28.K28Z004.datum390.root
  root2 := Elkies28.K28Z004.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51806, by decide⟩ ⟨51807, by decide⟩ ⟨51808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142292) = [(51806, 2), (51807, 2), (51808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum389 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum390 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum391 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum389 (mem259 Elkies28.K28Z004.datum389 hm0) ⟨51806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum390 (mem259 Elkies28.K28Z004.datum390 hm1) ⟨51807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum391 (mem259 Elkies28.K28Z004.datum391 hm2) ⟨51808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142292

namespace Row142293
local instance : Fact (Nat.Prime 637873) := ⟨Elkies28.K28Z004.datum393.prime⟩
noncomputable def split : SplitData 637873 where
  t0 := Elkies28.K28Z004.datum393.translatedRoot
  t1 := Elkies28.K28Z004.datum394.translatedRoot
  t2 := Elkies28.K28Z004.datum395.translatedRoot
  exponent := Elkies28.K28Z004.datum393.exponent
  root0 := Elkies28.K28Z004.datum393.root
  root1 := Elkies28.K28Z004.datum394.root
  root2 := Elkies28.K28Z004.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51810, by decide⟩ ⟨51811, by decide⟩ ⟨51812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142293) = [(51810, 2), (51811, 2), (51812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum393 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum394 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum395 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum393 (mem259 Elkies28.K28Z004.datum393 hm0) ⟨51810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum394 (mem259 Elkies28.K28Z004.datum394 hm1) ⟨51811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum395 (mem259 Elkies28.K28Z004.datum395 hm2) ⟨51812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142293

namespace Row142294
local instance : Fact (Nat.Prime 638047) := ⟨Elkies28.K28Z004.datum401.prime⟩
noncomputable def split : SplitData 638047 where
  t0 := Elkies28.K28Z004.datum401.translatedRoot
  t1 := Elkies28.K28Z004.datum402.translatedRoot
  t2 := Elkies28.K28Z004.datum403.translatedRoot
  exponent := Elkies28.K28Z004.datum401.exponent
  root0 := Elkies28.K28Z004.datum401.root
  root1 := Elkies28.K28Z004.datum402.root
  root2 := Elkies28.K28Z004.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51818, by decide⟩ ⟨51819, by decide⟩ ⟨51820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142294) = [(51818, 2), (51819, 2), (51820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum401 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum402 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum403 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum401 (mem259 Elkies28.K28Z004.datum401 hm0) ⟨51818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum402 (mem259 Elkies28.K28Z004.datum402 hm1) ⟨51819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum403 (mem259 Elkies28.K28Z004.datum403 hm2) ⟨51820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142294

namespace Row142295
local instance : Fact (Nat.Prime 638063) := ⟨Elkies28.K28Z004.datum406.prime⟩
noncomputable def split : SplitData 638063 where
  t0 := Elkies28.K28Z004.datum406.translatedRoot
  t1 := Elkies28.K28Z004.datum407.translatedRoot
  t2 := Elkies28.K28Z004.datum408.translatedRoot
  exponent := Elkies28.K28Z004.datum406.exponent
  root0 := Elkies28.K28Z004.datum406.root
  root1 := Elkies28.K28Z004.datum407.root
  root2 := Elkies28.K28Z004.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51823, by decide⟩ ⟨51824, by decide⟩ ⟨51825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142295) = [(51823, 2), (51824, 2), (51825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum406 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum407 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum408 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum406 (mem259 Elkies28.K28Z004.datum406 hm0) ⟨51823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum407 (mem259 Elkies28.K28Z004.datum407 hm1) ⟨51824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum408 (mem259 Elkies28.K28Z004.datum408 hm2) ⟨51825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142295

namespace Row142296
local instance : Fact (Nat.Prime 638081) := ⟨Elkies28.K28Z004.datum409.prime⟩
noncomputable def split : SplitData 638081 where
  t0 := Elkies28.K28Z004.datum409.translatedRoot
  t1 := Elkies28.K28Z004.datum410.translatedRoot
  t2 := Elkies28.K28Z004.datum411.translatedRoot
  exponent := Elkies28.K28Z004.datum409.exponent
  root0 := Elkies28.K28Z004.datum409.root
  root1 := Elkies28.K28Z004.datum410.root
  root2 := Elkies28.K28Z004.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51826, by decide⟩ ⟨51827, by decide⟩ ⟨51828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142296) = [(51826, 2), (51827, 2), (51828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum409 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum410 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum411 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum409 (mem259 Elkies28.K28Z004.datum409 hm0) ⟨51826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum410 (mem259 Elkies28.K28Z004.datum410 hm1) ⟨51827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum411 (mem259 Elkies28.K28Z004.datum411 hm2) ⟨51828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142296

namespace Row142297
local instance : Fact (Nat.Prime 638179) := ⟨Elkies28.K28Z004.datum416.prime⟩
noncomputable def split : SplitData 638179 where
  t0 := Elkies28.K28Z004.datum416.translatedRoot
  t1 := Elkies28.K28Z004.datum417.translatedRoot
  t2 := Elkies28.K28Z004.datum418.translatedRoot
  exponent := Elkies28.K28Z004.datum416.exponent
  root0 := Elkies28.K28Z004.datum416.root
  root1 := Elkies28.K28Z004.datum417.root
  root2 := Elkies28.K28Z004.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51833, by decide⟩ ⟨51834, by decide⟩ ⟨51835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142297) = [(51833, 2), (51834, 2), (51835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum416 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum417 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum418 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum416 (mem259 Elkies28.K28Z004.datum416 hm0) ⟨51833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum417 (mem259 Elkies28.K28Z004.datum417 hm1) ⟨51834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum418 (mem259 Elkies28.K28Z004.datum418 hm2) ⟨51835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142297

namespace Row142298
local instance : Fact (Nat.Prime 638233) := ⟨Elkies28.K28Z004.datum420.prime⟩
noncomputable def split : SplitData 638233 where
  t0 := Elkies28.K28Z004.datum420.translatedRoot
  t1 := Elkies28.K28Z004.datum421.translatedRoot
  t2 := Elkies28.K28Z004.datum422.translatedRoot
  exponent := Elkies28.K28Z004.datum420.exponent
  root0 := Elkies28.K28Z004.datum420.root
  root1 := Elkies28.K28Z004.datum421.root
  root2 := Elkies28.K28Z004.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51837, by decide⟩ ⟨51838, by decide⟩ ⟨51839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142298) = [(51837, 2), (51838, 2), (51839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum420 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum421 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum422 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum420 (mem259 Elkies28.K28Z004.datum420 hm0) ⟨51837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum421 (mem259 Elkies28.K28Z004.datum421 hm1) ⟨51838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum422 (mem259 Elkies28.K28Z004.datum422 hm2) ⟨51839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142298

namespace Row142299
local instance : Fact (Nat.Prime 638431) := ⟨Elkies28.K28Z004.datum430.prime⟩
noncomputable def split : SplitData 638431 where
  t0 := Elkies28.K28Z004.datum430.translatedRoot
  t1 := Elkies28.K28Z004.datum431.translatedRoot
  t2 := Elkies28.K28Z004.datum432.translatedRoot
  exponent := Elkies28.K28Z004.datum430.exponent
  root0 := Elkies28.K28Z004.datum430.root
  root1 := Elkies28.K28Z004.datum431.root
  root2 := Elkies28.K28Z004.datum432.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51847, by decide⟩ ⟨51848, by decide⟩ ⟨51849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142299) = [(51847, 2), (51848, 2), (51849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum430 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum431 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum432 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum430 (mem259 Elkies28.K28Z004.datum430 hm0) ⟨51847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum431 (mem259 Elkies28.K28Z004.datum431 hm1) ⟨51848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum432 (mem259 Elkies28.K28Z004.datum432 hm2) ⟨51849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142299

namespace Row142300
local instance : Fact (Nat.Prime 638453) := ⟨Elkies28.K28Z004.datum434.prime⟩
noncomputable def split : SplitData 638453 where
  t0 := Elkies28.K28Z004.datum434.translatedRoot
  t1 := Elkies28.K28Z004.datum435.translatedRoot
  t2 := Elkies28.K28Z004.datum436.translatedRoot
  exponent := Elkies28.K28Z004.datum434.exponent
  root0 := Elkies28.K28Z004.datum434.root
  root1 := Elkies28.K28Z004.datum435.root
  root2 := Elkies28.K28Z004.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51851, by decide⟩ ⟨51852, by decide⟩ ⟨51853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142300) = [(51851, 2), (51852, 2), (51853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum434 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum435 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum436 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum434 (mem259 Elkies28.K28Z004.datum434 hm0) ⟨51851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum435 (mem259 Elkies28.K28Z004.datum435 hm1) ⟨51852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum436 (mem259 Elkies28.K28Z004.datum436 hm2) ⟨51853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142300

namespace Row142301
local instance : Fact (Nat.Prime 638567) := ⟨Elkies28.K28Z004.datum440.prime⟩
noncomputable def split : SplitData 638567 where
  t0 := Elkies28.K28Z004.datum440.translatedRoot
  t1 := Elkies28.K28Z004.datum441.translatedRoot
  t2 := Elkies28.K28Z004.datum442.translatedRoot
  exponent := Elkies28.K28Z004.datum440.exponent
  root0 := Elkies28.K28Z004.datum440.root
  root1 := Elkies28.K28Z004.datum441.root
  root2 := Elkies28.K28Z004.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51857, by decide⟩ ⟨51858, by decide⟩ ⟨51859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142301) = [(51857, 2), (51858, 2), (51859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum440 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum441 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum442 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum440 (mem259 Elkies28.K28Z004.datum440 hm0) ⟨51857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum441 (mem259 Elkies28.K28Z004.datum441 hm1) ⟨51858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum442 (mem259 Elkies28.K28Z004.datum442 hm2) ⟨51859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142301

namespace Row142302
local instance : Fact (Nat.Prime 638587) := ⟨Elkies28.K28Z004.datum444.prime⟩
noncomputable def split : SplitData 638587 where
  t0 := Elkies28.K28Z004.datum444.translatedRoot
  t1 := Elkies28.K28Z004.datum445.translatedRoot
  t2 := Elkies28.K28Z004.datum446.translatedRoot
  exponent := Elkies28.K28Z004.datum444.exponent
  root0 := Elkies28.K28Z004.datum444.root
  root1 := Elkies28.K28Z004.datum445.root
  root2 := Elkies28.K28Z004.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51861, by decide⟩ ⟨51862, by decide⟩ ⟨51863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142302) = [(51861, 2), (51862, 2), (51863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum444 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum445 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum446 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum444 (mem259 Elkies28.K28Z004.datum444 hm0) ⟨51861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum445 (mem259 Elkies28.K28Z004.datum445 hm1) ⟨51862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum446 (mem259 Elkies28.K28Z004.datum446 hm2) ⟨51863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142302

namespace Row142303
local instance : Fact (Nat.Prime 638857) := ⟨Elkies28.K28Z004.datum452.prime⟩
noncomputable def split : SplitData 638857 where
  t0 := Elkies28.K28Z004.datum452.translatedRoot
  t1 := Elkies28.K28Z004.datum453.translatedRoot
  t2 := Elkies28.K28Z004.datum454.translatedRoot
  exponent := Elkies28.K28Z004.datum452.exponent
  root0 := Elkies28.K28Z004.datum452.root
  root1 := Elkies28.K28Z004.datum453.root
  root2 := Elkies28.K28Z004.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51869, by decide⟩ ⟨51870, by decide⟩ ⟨51871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142303) = [(51869, 2), (51870, 2), (51871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum452 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum453 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum454 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum452 (mem259 Elkies28.K28Z004.datum452 hm0) ⟨51869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum453 (mem259 Elkies28.K28Z004.datum453 hm1) ⟨51870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum454 (mem259 Elkies28.K28Z004.datum454 hm2) ⟨51871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142303

namespace Row142304
local instance : Fact (Nat.Prime 638861) := ⟨Elkies28.K28Z004.datum455.prime⟩
noncomputable def split : SplitData 638861 where
  t0 := Elkies28.K28Z004.datum455.translatedRoot
  t1 := Elkies28.K28Z004.datum456.translatedRoot
  t2 := Elkies28.K28Z004.datum457.translatedRoot
  exponent := Elkies28.K28Z004.datum455.exponent
  root0 := Elkies28.K28Z004.datum455.root
  root1 := Elkies28.K28Z004.datum456.root
  root2 := Elkies28.K28Z004.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51872, by decide⟩ ⟨51873, by decide⟩ ⟨51874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142304) = [(51872, 2), (51873, 2), (51874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum455 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum456 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum457 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum455 (mem259 Elkies28.K28Z004.datum455 hm0) ⟨51872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum456 (mem259 Elkies28.K28Z004.datum456 hm1) ⟨51873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum457 (mem259 Elkies28.K28Z004.datum457 hm2) ⟨51874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142304

namespace Row142305
local instance : Fact (Nat.Prime 639043) := ⟨Elkies28.K28Z004.datum466.prime⟩
noncomputable def split : SplitData 639043 where
  t0 := Elkies28.K28Z004.datum466.translatedRoot
  t1 := Elkies28.K28Z004.datum467.translatedRoot
  t2 := Elkies28.K28Z004.datum468.translatedRoot
  exponent := Elkies28.K28Z004.datum466.exponent
  root0 := Elkies28.K28Z004.datum466.root
  root1 := Elkies28.K28Z004.datum467.root
  root2 := Elkies28.K28Z004.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51883, by decide⟩ ⟨51884, by decide⟩ ⟨51885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142305) = [(51883, 2), (51884, 2), (51885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum466 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum467 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum468 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum466 (mem259 Elkies28.K28Z004.datum466 hm0) ⟨51883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum467 (mem259 Elkies28.K28Z004.datum467 hm1) ⟨51884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum468 (mem259 Elkies28.K28Z004.datum468 hm2) ⟨51885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142305

namespace Row142306
local instance : Fact (Nat.Prime 639167) := ⟨Elkies28.K28Z004.datum472.prime⟩
noncomputable def split : SplitData 639167 where
  t0 := Elkies28.K28Z004.datum472.translatedRoot
  t1 := Elkies28.K28Z004.datum473.translatedRoot
  t2 := Elkies28.K28Z004.datum474.translatedRoot
  exponent := Elkies28.K28Z004.datum472.exponent
  root0 := Elkies28.K28Z004.datum472.root
  root1 := Elkies28.K28Z004.datum473.root
  root2 := Elkies28.K28Z004.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51889, by decide⟩ ⟨51890, by decide⟩ ⟨51891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142306) = [(51889, 2), (51890, 2), (51891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum472 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum473 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum474 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum472 (mem259 Elkies28.K28Z004.datum472 hm0) ⟨51889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum473 (mem259 Elkies28.K28Z004.datum473 hm1) ⟨51890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum474 (mem259 Elkies28.K28Z004.datum474 hm2) ⟨51891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142306

namespace Row142307
local instance : Fact (Nat.Prime 639299) := ⟨Elkies28.K28Z004.datum478.prime⟩
noncomputable def split : SplitData 639299 where
  t0 := Elkies28.K28Z004.datum478.translatedRoot
  t1 := Elkies28.K28Z004.datum479.translatedRoot
  t2 := Elkies28.K28Z004.datum480.translatedRoot
  exponent := Elkies28.K28Z004.datum478.exponent
  root0 := Elkies28.K28Z004.datum478.root
  root1 := Elkies28.K28Z004.datum479.root
  root2 := Elkies28.K28Z004.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51895, by decide⟩ ⟨51896, by decide⟩ ⟨51897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142307) = [(51895, 2), (51896, 2), (51897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum478 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum479 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum480 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum478 (mem259 Elkies28.K28Z004.datum478 hm0) ⟨51895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum479 (mem259 Elkies28.K28Z004.datum479 hm1) ⟨51896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum480 (mem259 Elkies28.K28Z004.datum480 hm2) ⟨51897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142307

namespace Row142308
local instance : Fact (Nat.Prime 639371) := ⟨Elkies28.K28Z004.datum484.prime⟩
noncomputable def split : SplitData 639371 where
  t0 := Elkies28.K28Z004.datum484.translatedRoot
  t1 := Elkies28.K28Z004.datum485.translatedRoot
  t2 := Elkies28.K28Z004.datum486.translatedRoot
  exponent := Elkies28.K28Z004.datum484.exponent
  root0 := Elkies28.K28Z004.datum484.root
  root1 := Elkies28.K28Z004.datum485.root
  root2 := Elkies28.K28Z004.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51901, by decide⟩ ⟨51902, by decide⟩ ⟨51903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142308) = [(51901, 2), (51902, 2), (51903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum484 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum485 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum486 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum484 (mem259 Elkies28.K28Z004.datum484 hm0) ⟨51901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum485 (mem259 Elkies28.K28Z004.datum485 hm1) ⟨51902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum486 (mem259 Elkies28.K28Z004.datum486 hm2) ⟨51903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142308

namespace Row142309
local instance : Fact (Nat.Prime 639491) := ⟨Elkies28.K28Z004.datum489.prime⟩
noncomputable def split : SplitData 639491 where
  t0 := Elkies28.K28Z004.datum489.translatedRoot
  t1 := Elkies28.K28Z004.datum490.translatedRoot
  t2 := Elkies28.K28Z004.datum491.translatedRoot
  exponent := Elkies28.K28Z004.datum489.exponent
  root0 := Elkies28.K28Z004.datum489.root
  root1 := Elkies28.K28Z004.datum490.root
  root2 := Elkies28.K28Z004.datum491.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51906, by decide⟩ ⟨51907, by decide⟩ ⟨51908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142309) = [(51906, 2), (51907, 2), (51908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum489 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum490 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum491 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum489 (mem259 Elkies28.K28Z004.datum489 hm0) ⟨51906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum490 (mem259 Elkies28.K28Z004.datum490 hm1) ⟨51907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum491 (mem259 Elkies28.K28Z004.datum491 hm2) ⟨51908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142309

namespace Row142310
local instance : Fact (Nat.Prime 639547) := ⟨Elkies28.K28Z004.datum494.prime⟩
noncomputable def split : SplitData 639547 where
  t0 := Elkies28.K28Z004.datum494.translatedRoot
  t1 := Elkies28.K28Z004.datum495.translatedRoot
  t2 := Elkies28.K28Z004.datum496.translatedRoot
  exponent := Elkies28.K28Z004.datum494.exponent
  root0 := Elkies28.K28Z004.datum494.root
  root1 := Elkies28.K28Z004.datum495.root
  root2 := Elkies28.K28Z004.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51911, by decide⟩ ⟨51912, by decide⟩ ⟨51913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142310) = [(51911, 2), (51912, 2), (51913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum494 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum495 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum496 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum494 (mem259 Elkies28.K28Z004.datum494 hm0) ⟨51911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum495 (mem259 Elkies28.K28Z004.datum495 hm1) ⟨51912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum496 (mem259 Elkies28.K28Z004.datum496 hm2) ⟨51913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142310

namespace Row142311
local instance : Fact (Nat.Prime 639671) := ⟨Elkies28.K28Z004.datum501.prime⟩
noncomputable def split : SplitData 639671 where
  t0 := Elkies28.K28Z004.datum501.translatedRoot
  t1 := Elkies28.K28Z004.datum502.translatedRoot
  t2 := Elkies28.K28Z004.datum503.translatedRoot
  exponent := Elkies28.K28Z004.datum501.exponent
  root0 := Elkies28.K28Z004.datum501.root
  root1 := Elkies28.K28Z004.datum502.root
  root2 := Elkies28.K28Z004.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51918, by decide⟩ ⟨51919, by decide⟩ ⟨51920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142311) = [(51918, 2), (51919, 2), (51920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum501 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum502 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum503 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum501 (mem259 Elkies28.K28Z004.datum501 hm0) ⟨51918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum502 (mem259 Elkies28.K28Z004.datum502 hm1) ⟨51919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum503 (mem259 Elkies28.K28Z004.datum503 hm2) ⟨51920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142311

namespace Row142312
local instance : Fact (Nat.Prime 639703) := ⟨Elkies28.K28Z004.datum506.prime⟩
noncomputable def split : SplitData 639703 where
  t0 := Elkies28.K28Z004.datum506.translatedRoot
  t1 := Elkies28.K28Z004.datum507.translatedRoot
  t2 := Elkies28.K28Z004.datum508.translatedRoot
  exponent := Elkies28.K28Z004.datum506.exponent
  root0 := Elkies28.K28Z004.datum506.root
  root1 := Elkies28.K28Z004.datum507.root
  root2 := Elkies28.K28Z004.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51923, by decide⟩ ⟨51924, by decide⟩ ⟨51925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142312) = [(51923, 2), (51924, 2), (51925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum506 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum507 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum508 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum506 (mem259 Elkies28.K28Z004.datum506 hm0) ⟨51923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum507 (mem259 Elkies28.K28Z004.datum507 hm1) ⟨51924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum508 (mem259 Elkies28.K28Z004.datum508 hm2) ⟨51925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142312

namespace Row142313
local instance : Fact (Nat.Prime 639757) := ⟨Elkies28.K28Z004.datum512.prime⟩
noncomputable def split : SplitData 639757 where
  t0 := Elkies28.K28Z004.datum512.translatedRoot
  t1 := Elkies28.K28Z004.datum513.translatedRoot
  t2 := Elkies28.K28Z004.datum514.translatedRoot
  exponent := Elkies28.K28Z004.datum512.exponent
  root0 := Elkies28.K28Z004.datum512.root
  root1 := Elkies28.K28Z004.datum513.root
  root2 := Elkies28.K28Z004.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51929, by decide⟩ ⟨51930, by decide⟩ ⟨51931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142313) = [(51929, 2), (51930, 2), (51931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum512 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum513 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum514 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum512 (mem259 Elkies28.K28Z004.datum512 hm0) ⟨51929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum513 (mem259 Elkies28.K28Z004.datum513 hm1) ⟨51930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum514 (mem259 Elkies28.K28Z004.datum514 hm2) ⟨51931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142313

namespace Row142314
local instance : Fact (Nat.Prime 639839) := ⟨Elkies28.K28Z004.datum515.prime⟩
noncomputable def split : SplitData 639839 where
  t0 := Elkies28.K28Z004.datum515.translatedRoot
  t1 := Elkies28.K28Z004.datum516.translatedRoot
  t2 := Elkies28.K28Z004.datum517.translatedRoot
  exponent := Elkies28.K28Z004.datum515.exponent
  root0 := Elkies28.K28Z004.datum515.root
  root1 := Elkies28.K28Z004.datum516.root
  root2 := Elkies28.K28Z004.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51932, by decide⟩ ⟨51933, by decide⟩ ⟨51934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142314) = [(51932, 2), (51933, 2), (51934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum515 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum516 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum517 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum515 (mem259 Elkies28.K28Z004.datum515 hm0) ⟨51932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum516 (mem259 Elkies28.K28Z004.datum516 hm1) ⟨51933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum517 (mem259 Elkies28.K28Z004.datum517 hm2) ⟨51934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142314

namespace Row142315
local instance : Fact (Nat.Prime 639857) := ⟨Elkies28.K28Z004.datum519.prime⟩
noncomputable def split : SplitData 639857 where
  t0 := Elkies28.K28Z004.datum519.translatedRoot
  t1 := Elkies28.K28Z004.datum520.translatedRoot
  t2 := Elkies28.K28Z004.datum521.translatedRoot
  exponent := Elkies28.K28Z004.datum519.exponent
  root0 := Elkies28.K28Z004.datum519.root
  root1 := Elkies28.K28Z004.datum520.root
  root2 := Elkies28.K28Z004.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51936, by decide⟩ ⟨51937, by decide⟩ ⟨51938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142315) = [(51936, 2), (51937, 2), (51938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum519 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum520 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum521 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum519 (mem259 Elkies28.K28Z004.datum519 hm0) ⟨51936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum520 (mem259 Elkies28.K28Z004.datum520 hm1) ⟨51937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum521 (mem259 Elkies28.K28Z004.datum521 hm2) ⟨51938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142315

namespace Row142316
local instance : Fact (Nat.Prime 639907) := ⟨Elkies28.K28Z004.datum522.prime⟩
noncomputable def split : SplitData 639907 where
  t0 := Elkies28.K28Z004.datum522.translatedRoot
  t1 := Elkies28.K28Z004.datum523.translatedRoot
  t2 := Elkies28.K28Z004.datum524.translatedRoot
  exponent := Elkies28.K28Z004.datum522.exponent
  root0 := Elkies28.K28Z004.datum522.root
  root1 := Elkies28.K28Z004.datum523.root
  root2 := Elkies28.K28Z004.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51939, by decide⟩ ⟨51940, by decide⟩ ⟨51941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142316) = [(51939, 2), (51940, 2), (51941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum522 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum523 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum524 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum522 (mem259 Elkies28.K28Z004.datum522 hm0) ⟨51939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum523 (mem259 Elkies28.K28Z004.datum523 hm1) ⟨51940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum524 (mem259 Elkies28.K28Z004.datum524 hm2) ⟨51941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142316

namespace Row142317
local instance : Fact (Nat.Prime 640121) := ⟨Elkies28.K28Z004.datum534.prime⟩
noncomputable def split : SplitData 640121 where
  t0 := Elkies28.K28Z004.datum534.translatedRoot
  t1 := Elkies28.K28Z004.datum535.translatedRoot
  t2 := Elkies28.K28Z004.datum536.translatedRoot
  exponent := Elkies28.K28Z004.datum534.exponent
  root0 := Elkies28.K28Z004.datum534.root
  root1 := Elkies28.K28Z004.datum535.root
  root2 := Elkies28.K28Z004.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51951, by decide⟩ ⟨51952, by decide⟩ ⟨51953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142317) = [(51951, 2), (51952, 2), (51953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum534 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum535 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum536 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum534 (mem259 Elkies28.K28Z004.datum534 hm0) ⟨51951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum535 (mem259 Elkies28.K28Z004.datum535 hm1) ⟨51952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum536 (mem259 Elkies28.K28Z004.datum536 hm2) ⟨51953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142317

namespace Row142318
local instance : Fact (Nat.Prime 640151) := ⟨Elkies28.K28Z004.datum539.prime⟩
noncomputable def split : SplitData 640151 where
  t0 := Elkies28.K28Z004.datum539.translatedRoot
  t1 := Elkies28.K28Z004.datum540.translatedRoot
  t2 := Elkies28.K28Z004.datum541.translatedRoot
  exponent := Elkies28.K28Z004.datum539.exponent
  root0 := Elkies28.K28Z004.datum539.root
  root1 := Elkies28.K28Z004.datum540.root
  root2 := Elkies28.K28Z004.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51956, by decide⟩ ⟨51957, by decide⟩ ⟨51958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142318) = [(51956, 2), (51957, 2), (51958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum539 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum540 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum541 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum539 (mem259 Elkies28.K28Z004.datum539 hm0) ⟨51956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum540 (mem259 Elkies28.K28Z004.datum540 hm1) ⟨51957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum541 (mem259 Elkies28.K28Z004.datum541 hm2) ⟨51958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142318

namespace Row142319
local instance : Fact (Nat.Prime 640219) := ⟨Elkies28.K28Z004.datum543.prime⟩
noncomputable def split : SplitData 640219 where
  t0 := Elkies28.K28Z004.datum543.translatedRoot
  t1 := Elkies28.K28Z004.datum544.translatedRoot
  t2 := Elkies28.K28Z004.datum545.translatedRoot
  exponent := Elkies28.K28Z004.datum543.exponent
  root0 := Elkies28.K28Z004.datum543.root
  root1 := Elkies28.K28Z004.datum544.root
  root2 := Elkies28.K28Z004.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51960, by decide⟩ ⟨51961, by decide⟩ ⟨51962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142319) = [(51960, 2), (51961, 2), (51962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum543 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum544 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum545 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum543 (mem259 Elkies28.K28Z004.datum543 hm0) ⟨51960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum544 (mem259 Elkies28.K28Z004.datum544 hm1) ⟨51961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum545 (mem259 Elkies28.K28Z004.datum545 hm2) ⟨51962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142319

namespace Row142320
local instance : Fact (Nat.Prime 640223) := ⟨Elkies28.K28Z004.datum546.prime⟩
noncomputable def split : SplitData 640223 where
  t0 := Elkies28.K28Z004.datum546.translatedRoot
  t1 := Elkies28.K28Z004.datum547.translatedRoot
  t2 := Elkies28.K28Z004.datum548.translatedRoot
  exponent := Elkies28.K28Z004.datum546.exponent
  root0 := Elkies28.K28Z004.datum546.root
  root1 := Elkies28.K28Z004.datum547.root
  root2 := Elkies28.K28Z004.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51963, by decide⟩ ⟨51964, by decide⟩ ⟨51965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142320) = [(51963, 2), (51964, 2), (51965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum546 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum547 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum548 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum546 (mem259 Elkies28.K28Z004.datum546 hm0) ⟨51963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum547 (mem259 Elkies28.K28Z004.datum547 hm1) ⟨51964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum548 (mem259 Elkies28.K28Z004.datum548 hm2) ⟨51965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142320

namespace Row142321
local instance : Fact (Nat.Prime 640247) := ⟨Elkies28.K28Z004.datum550.prime⟩
noncomputable def split : SplitData 640247 where
  t0 := Elkies28.K28Z004.datum550.translatedRoot
  t1 := Elkies28.K28Z004.datum551.translatedRoot
  t2 := Elkies28.K28Z004.datum552.translatedRoot
  exponent := Elkies28.K28Z004.datum550.exponent
  root0 := Elkies28.K28Z004.datum550.root
  root1 := Elkies28.K28Z004.datum551.root
  root2 := Elkies28.K28Z004.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51967, by decide⟩ ⟨51968, by decide⟩ ⟨51969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142321) = [(51967, 2), (51968, 2), (51969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum550 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum551 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum552 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum550 (mem259 Elkies28.K28Z004.datum550 hm0) ⟨51967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum551 (mem259 Elkies28.K28Z004.datum551 hm1) ⟨51968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum552 (mem259 Elkies28.K28Z004.datum552 hm2) ⟨51969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142321

namespace Row142322
local instance : Fact (Nat.Prime 640363) := ⟨Elkies28.K28Z004.datum557.prime⟩
noncomputable def split : SplitData 640363 where
  t0 := Elkies28.K28Z004.datum557.translatedRoot
  t1 := Elkies28.K28Z004.datum558.translatedRoot
  t2 := Elkies28.K28Z004.datum559.translatedRoot
  exponent := Elkies28.K28Z004.datum557.exponent
  root0 := Elkies28.K28Z004.datum557.root
  root1 := Elkies28.K28Z004.datum558.root
  root2 := Elkies28.K28Z004.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51974, by decide⟩ ⟨51975, by decide⟩ ⟨51976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142322) = [(51974, 2), (51975, 2), (51976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum557 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum558 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum559 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum557 (mem259 Elkies28.K28Z004.datum557 hm0) ⟨51974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum558 (mem259 Elkies28.K28Z004.datum558 hm1) ⟨51975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum559 (mem259 Elkies28.K28Z004.datum559 hm2) ⟨51976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142322

namespace Row142323
local instance : Fact (Nat.Prime 640411) := ⟨Elkies28.K28Z004.datum561.prime⟩
noncomputable def split : SplitData 640411 where
  t0 := Elkies28.K28Z004.datum561.translatedRoot
  t1 := Elkies28.K28Z004.datum562.translatedRoot
  t2 := Elkies28.K28Z004.datum563.translatedRoot
  exponent := Elkies28.K28Z004.datum561.exponent
  root0 := Elkies28.K28Z004.datum561.root
  root1 := Elkies28.K28Z004.datum562.root
  root2 := Elkies28.K28Z004.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51978, by decide⟩ ⟨51979, by decide⟩ ⟨51980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142323) = [(51978, 2), (51979, 2), (51980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum561 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum562 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum563 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum561 (mem259 Elkies28.K28Z004.datum561 hm0) ⟨51978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum562 (mem259 Elkies28.K28Z004.datum562 hm1) ⟨51979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum563 (mem259 Elkies28.K28Z004.datum563 hm2) ⟨51980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142323

namespace Row142324
local instance : Fact (Nat.Prime 640457) := ⟨Elkies28.K28Z004.datum565.prime⟩
noncomputable def split : SplitData 640457 where
  t0 := Elkies28.K28Z004.datum565.translatedRoot
  t1 := Elkies28.K28Z004.datum566.translatedRoot
  t2 := Elkies28.K28Z004.datum567.translatedRoot
  exponent := Elkies28.K28Z004.datum565.exponent
  root0 := Elkies28.K28Z004.datum565.root
  root1 := Elkies28.K28Z004.datum566.root
  root2 := Elkies28.K28Z004.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51982, by decide⟩ ⟨51983, by decide⟩ ⟨51984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142324) = [(51982, 2), (51983, 2), (51984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum565 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum566 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum567 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum565 (mem259 Elkies28.K28Z004.datum565 hm0) ⟨51982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum566 (mem259 Elkies28.K28Z004.datum566 hm1) ⟨51983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum567 (mem259 Elkies28.K28Z004.datum567 hm2) ⟨51984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142324

namespace Row142325
local instance : Fact (Nat.Prime 640483) := ⟨Elkies28.K28Z004.datum570.prime⟩
noncomputable def split : SplitData 640483 where
  t0 := Elkies28.K28Z004.datum570.translatedRoot
  t1 := Elkies28.K28Z004.datum571.translatedRoot
  t2 := Elkies28.K28Z004.datum572.translatedRoot
  exponent := Elkies28.K28Z004.datum570.exponent
  root0 := Elkies28.K28Z004.datum570.root
  root1 := Elkies28.K28Z004.datum571.root
  root2 := Elkies28.K28Z004.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51987, by decide⟩ ⟨51988, by decide⟩ ⟨51989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142325) = [(51987, 2), (51988, 2), (51989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum570 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum571 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum572 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum570 (mem259 Elkies28.K28Z004.datum570 hm0) ⟨51987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum571 (mem259 Elkies28.K28Z004.datum571 hm1) ⟨51988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum572 (mem259 Elkies28.K28Z004.datum572 hm2) ⟨51989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142325

namespace Row142326
local instance : Fact (Nat.Prime 640579) := ⟨Elkies28.K28Z004.datum575.prime⟩
noncomputable def split : SplitData 640579 where
  t0 := Elkies28.K28Z004.datum575.translatedRoot
  t1 := Elkies28.K28Z004.datum576.translatedRoot
  t2 := Elkies28.K28Z004.datum577.translatedRoot
  exponent := Elkies28.K28Z004.datum575.exponent
  root0 := Elkies28.K28Z004.datum575.root
  root1 := Elkies28.K28Z004.datum576.root
  root2 := Elkies28.K28Z004.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51992, by decide⟩ ⟨51993, by decide⟩ ⟨51994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142326) = [(51992, 2), (51993, 2), (51994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum575 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum576 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum577 ∈ Elkies28.K28C259.rawData := by simp [Elkies28.K28C259.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum575 (mem259 Elkies28.K28Z004.datum575 hm0) ⟨51992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum576 (mem259 Elkies28.K28Z004.datum576 hm1) ⟨51993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum577 (mem259 Elkies28.K28Z004.datum577 hm2) ⟨51994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142326

namespace Row142327
local instance : Fact (Nat.Prime 640691) := ⟨Elkies28.K28Z004.datum586.prime⟩
noncomputable def split : SplitData 640691 where
  t0 := Elkies28.K28Z004.datum586.translatedRoot
  t1 := Elkies28.K28Z004.datum587.translatedRoot
  t2 := Elkies28.K28Z004.datum588.translatedRoot
  exponent := Elkies28.K28Z004.datum586.exponent
  root0 := Elkies28.K28Z004.datum586.root
  root1 := Elkies28.K28Z004.datum587.root
  root2 := Elkies28.K28Z004.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52003, by decide⟩ ⟨52004, by decide⟩ ⟨52005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142327) = [(52003, 2), (52004, 2), (52005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum586 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum587 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum588 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum586 (mem260 Elkies28.K28Z004.datum586 hm0) ⟨52003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum587 (mem260 Elkies28.K28Z004.datum587 hm1) ⟨52004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum588 (mem260 Elkies28.K28Z004.datum588 hm2) ⟨52005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142327

namespace Row142328
local instance : Fact (Nat.Prime 640733) := ⟨Elkies28.K28Z004.datum590.prime⟩
noncomputable def split : SplitData 640733 where
  t0 := Elkies28.K28Z004.datum590.translatedRoot
  t1 := Elkies28.K28Z004.datum591.translatedRoot
  t2 := Elkies28.K28Z004.datum592.translatedRoot
  exponent := Elkies28.K28Z004.datum590.exponent
  root0 := Elkies28.K28Z004.datum590.root
  root1 := Elkies28.K28Z004.datum591.root
  root2 := Elkies28.K28Z004.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52007, by decide⟩ ⟨52008, by decide⟩ ⟨52009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142328) = [(52007, 2), (52008, 2), (52009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum590 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum591 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum592 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum590 (mem260 Elkies28.K28Z004.datum590 hm0) ⟨52007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum591 (mem260 Elkies28.K28Z004.datum591 hm1) ⟨52008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum592 (mem260 Elkies28.K28Z004.datum592 hm2) ⟨52009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142328

namespace Row142329
local instance : Fact (Nat.Prime 640741) := ⟨Elkies28.K28Z004.datum593.prime⟩
noncomputable def split : SplitData 640741 where
  t0 := Elkies28.K28Z004.datum593.translatedRoot
  t1 := Elkies28.K28Z004.datum594.translatedRoot
  t2 := Elkies28.K28Z004.datum595.translatedRoot
  exponent := Elkies28.K28Z004.datum593.exponent
  root0 := Elkies28.K28Z004.datum593.root
  root1 := Elkies28.K28Z004.datum594.root
  root2 := Elkies28.K28Z004.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52010, by decide⟩ ⟨52011, by decide⟩ ⟨52012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142329) = [(52010, 2), (52011, 2), (52012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum593 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum594 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum595 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum593 (mem260 Elkies28.K28Z004.datum593 hm0) ⟨52010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum594 (mem260 Elkies28.K28Z004.datum594 hm1) ⟨52011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum595 (mem260 Elkies28.K28Z004.datum595 hm2) ⟨52012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142329

namespace Row142330
local instance : Fact (Nat.Prime 640907) := ⟨Elkies28.K28Z004.datum600.prime⟩
noncomputable def split : SplitData 640907 where
  t0 := Elkies28.K28Z004.datum600.translatedRoot
  t1 := Elkies28.K28Z004.datum601.translatedRoot
  t2 := Elkies28.K28Z004.datum602.translatedRoot
  exponent := Elkies28.K28Z004.datum600.exponent
  root0 := Elkies28.K28Z004.datum600.root
  root1 := Elkies28.K28Z004.datum601.root
  root2 := Elkies28.K28Z004.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52017, by decide⟩ ⟨52018, by decide⟩ ⟨52019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142330) = [(52017, 2), (52018, 2), (52019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum600 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum601 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum602 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum600 (mem260 Elkies28.K28Z004.datum600 hm0) ⟨52017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum601 (mem260 Elkies28.K28Z004.datum601 hm1) ⟨52018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum602 (mem260 Elkies28.K28Z004.datum602 hm2) ⟨52019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142330

namespace Row142331
local instance : Fact (Nat.Prime 641287) := ⟨Elkies28.K28Z004.datum619.prime⟩
noncomputable def split : SplitData 641287 where
  t0 := Elkies28.K28Z004.datum619.translatedRoot
  t1 := Elkies28.K28Z004.datum620.translatedRoot
  t2 := Elkies28.K28Z004.datum621.translatedRoot
  exponent := Elkies28.K28Z004.datum619.exponent
  root0 := Elkies28.K28Z004.datum619.root
  root1 := Elkies28.K28Z004.datum620.root
  root2 := Elkies28.K28Z004.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52036, by decide⟩ ⟨52037, by decide⟩ ⟨52038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142331) = [(52036, 2), (52037, 2), (52038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum619 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum620 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum621 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum619 (mem260 Elkies28.K28Z004.datum619 hm0) ⟨52036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum620 (mem260 Elkies28.K28Z004.datum620 hm1) ⟨52037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum621 (mem260 Elkies28.K28Z004.datum621 hm2) ⟨52038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142331

namespace Row142332
local instance : Fact (Nat.Prime 641519) := ⟨Elkies28.K28Z004.datum631.prime⟩
noncomputable def split : SplitData 641519 where
  t0 := Elkies28.K28Z004.datum631.translatedRoot
  t1 := Elkies28.K28Z004.datum632.translatedRoot
  t2 := Elkies28.K28Z004.datum633.translatedRoot
  exponent := Elkies28.K28Z004.datum631.exponent
  root0 := Elkies28.K28Z004.datum631.root
  root1 := Elkies28.K28Z004.datum632.root
  root2 := Elkies28.K28Z004.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52048, by decide⟩ ⟨52049, by decide⟩ ⟨52050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142332) = [(52048, 2), (52049, 2), (52050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum631 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum632 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum633 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum631 (mem260 Elkies28.K28Z004.datum631 hm0) ⟨52048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum632 (mem260 Elkies28.K28Z004.datum632 hm1) ⟨52049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum633 (mem260 Elkies28.K28Z004.datum633 hm2) ⟨52050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142332

namespace Row142333
local instance : Fact (Nat.Prime 641623) := ⟨Elkies28.K28Z004.datum638.prime⟩
noncomputable def split : SplitData 641623 where
  t0 := Elkies28.K28Z004.datum638.translatedRoot
  t1 := Elkies28.K28Z004.datum639.translatedRoot
  t2 := Elkies28.K28Z004.datum640.translatedRoot
  exponent := Elkies28.K28Z004.datum638.exponent
  root0 := Elkies28.K28Z004.datum638.root
  root1 := Elkies28.K28Z004.datum639.root
  root2 := Elkies28.K28Z004.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52055, by decide⟩ ⟨52056, by decide⟩ ⟨52057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142333) = [(52055, 2), (52056, 2), (52057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum638 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum639 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum640 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum638 (mem260 Elkies28.K28Z004.datum638 hm0) ⟨52055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum639 (mem260 Elkies28.K28Z004.datum639 hm1) ⟨52056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum640 (mem260 Elkies28.K28Z004.datum640 hm2) ⟨52057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142333

namespace Row142334
local instance : Fact (Nat.Prime 641791) := ⟨Elkies28.K28Z004.datum646.prime⟩
noncomputable def split : SplitData 641791 where
  t0 := Elkies28.K28Z004.datum646.translatedRoot
  t1 := Elkies28.K28Z004.datum647.translatedRoot
  t2 := Elkies28.K28Z004.datum648.translatedRoot
  exponent := Elkies28.K28Z004.datum646.exponent
  root0 := Elkies28.K28Z004.datum646.root
  root1 := Elkies28.K28Z004.datum647.root
  root2 := Elkies28.K28Z004.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52063, by decide⟩ ⟨52064, by decide⟩ ⟨52065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142334) = [(52063, 2), (52064, 2), (52065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum646 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum647 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum648 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum646 (mem260 Elkies28.K28Z004.datum646 hm0) ⟨52063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum647 (mem260 Elkies28.K28Z004.datum647 hm1) ⟨52064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum648 (mem260 Elkies28.K28Z004.datum648 hm2) ⟨52065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142334

namespace Row142335
local instance : Fact (Nat.Prime 641813) := ⟨Elkies28.K28Z004.datum650.prime⟩
noncomputable def split : SplitData 641813 where
  t0 := Elkies28.K28Z004.datum650.translatedRoot
  t1 := Elkies28.K28Z004.datum651.translatedRoot
  t2 := Elkies28.K28Z004.datum652.translatedRoot
  exponent := Elkies28.K28Z004.datum650.exponent
  root0 := Elkies28.K28Z004.datum650.root
  root1 := Elkies28.K28Z004.datum651.root
  root2 := Elkies28.K28Z004.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52067, by decide⟩ ⟨52068, by decide⟩ ⟨52069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142335) = [(52067, 2), (52068, 2), (52069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum650 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum651 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum652 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum650 (mem260 Elkies28.K28Z004.datum650 hm0) ⟨52067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum651 (mem260 Elkies28.K28Z004.datum651 hm1) ⟨52068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum652 (mem260 Elkies28.K28Z004.datum652 hm2) ⟨52069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142335

namespace Row142336
local instance : Fact (Nat.Prime 641819) := ⟨Elkies28.K28Z004.datum653.prime⟩
noncomputable def split : SplitData 641819 where
  t0 := Elkies28.K28Z004.datum653.translatedRoot
  t1 := Elkies28.K28Z004.datum654.translatedRoot
  t2 := Elkies28.K28Z004.datum655.translatedRoot
  exponent := Elkies28.K28Z004.datum653.exponent
  root0 := Elkies28.K28Z004.datum653.root
  root1 := Elkies28.K28Z004.datum654.root
  root2 := Elkies28.K28Z004.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52070, by decide⟩ ⟨52071, by decide⟩ ⟨52072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142336) = [(52070, 2), (52071, 2), (52072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum653 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum654 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum655 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum653 (mem260 Elkies28.K28Z004.datum653 hm0) ⟨52070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum654 (mem260 Elkies28.K28Z004.datum654 hm1) ⟨52071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum655 (mem260 Elkies28.K28Z004.datum655 hm2) ⟨52072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142336

namespace Row142337
local instance : Fact (Nat.Prime 641827) := ⟨Elkies28.K28Z004.datum656.prime⟩
noncomputable def split : SplitData 641827 where
  t0 := Elkies28.K28Z004.datum656.translatedRoot
  t1 := Elkies28.K28Z004.datum657.translatedRoot
  t2 := Elkies28.K28Z004.datum658.translatedRoot
  exponent := Elkies28.K28Z004.datum656.exponent
  root0 := Elkies28.K28Z004.datum656.root
  root1 := Elkies28.K28Z004.datum657.root
  root2 := Elkies28.K28Z004.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52073, by decide⟩ ⟨52074, by decide⟩ ⟨52075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142337) = [(52073, 2), (52074, 2), (52075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum656 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum657 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum658 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum656 (mem260 Elkies28.K28Z004.datum656 hm0) ⟨52073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum657 (mem260 Elkies28.K28Z004.datum657 hm1) ⟨52074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum658 (mem260 Elkies28.K28Z004.datum658 hm2) ⟨52075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142337

namespace Row142338
local instance : Fact (Nat.Prime 641909) := ⟨Elkies28.K28Z004.datum663.prime⟩
noncomputable def split : SplitData 641909 where
  t0 := Elkies28.K28Z004.datum663.translatedRoot
  t1 := Elkies28.K28Z004.datum664.translatedRoot
  t2 := Elkies28.K28Z004.datum665.translatedRoot
  exponent := Elkies28.K28Z004.datum663.exponent
  root0 := Elkies28.K28Z004.datum663.root
  root1 := Elkies28.K28Z004.datum664.root
  root2 := Elkies28.K28Z004.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52080, by decide⟩ ⟨52081, by decide⟩ ⟨52082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142338) = [(52080, 2), (52081, 2), (52082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum663 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum664 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum665 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum663 (mem260 Elkies28.K28Z004.datum663 hm0) ⟨52080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum664 (mem260 Elkies28.K28Z004.datum664 hm1) ⟨52081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum665 (mem260 Elkies28.K28Z004.datum665 hm2) ⟨52082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142338

namespace Row142339
local instance : Fact (Nat.Prime 641959) := ⟨Elkies28.K28Z004.datum668.prime⟩
noncomputable def split : SplitData 641959 where
  t0 := Elkies28.K28Z004.datum668.translatedRoot
  t1 := Elkies28.K28Z004.datum669.translatedRoot
  t2 := Elkies28.K28Z004.datum670.translatedRoot
  exponent := Elkies28.K28Z004.datum668.exponent
  root0 := Elkies28.K28Z004.datum668.root
  root1 := Elkies28.K28Z004.datum669.root
  root2 := Elkies28.K28Z004.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52085, by decide⟩ ⟨52086, by decide⟩ ⟨52087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142339) = [(52085, 2), (52086, 2), (52087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum668 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum669 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum670 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum668 (mem260 Elkies28.K28Z004.datum668 hm0) ⟨52085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum669 (mem260 Elkies28.K28Z004.datum669 hm1) ⟨52086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum670 (mem260 Elkies28.K28Z004.datum670 hm2) ⟨52087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142339

namespace Row142340
local instance : Fact (Nat.Prime 642077) := ⟨Elkies28.K28Z004.datum674.prime⟩
noncomputable def split : SplitData 642077 where
  t0 := Elkies28.K28Z004.datum674.translatedRoot
  t1 := Elkies28.K28Z004.datum675.translatedRoot
  t2 := Elkies28.K28Z004.datum676.translatedRoot
  exponent := Elkies28.K28Z004.datum674.exponent
  root0 := Elkies28.K28Z004.datum674.root
  root1 := Elkies28.K28Z004.datum675.root
  root2 := Elkies28.K28Z004.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52091, by decide⟩ ⟨52092, by decide⟩ ⟨52093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142340) = [(52091, 2), (52092, 2), (52093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum674 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum675 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum676 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum674 (mem260 Elkies28.K28Z004.datum674 hm0) ⟨52091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum675 (mem260 Elkies28.K28Z004.datum675 hm1) ⟨52092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum676 (mem260 Elkies28.K28Z004.datum676 hm2) ⟨52093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142340

namespace Row142341
local instance : Fact (Nat.Prime 642199) := ⟨Elkies28.K28Z004.datum681.prime⟩
noncomputable def split : SplitData 642199 where
  t0 := Elkies28.K28Z004.datum681.translatedRoot
  t1 := Elkies28.K28Z004.datum682.translatedRoot
  t2 := Elkies28.K28Z004.datum683.translatedRoot
  exponent := Elkies28.K28Z004.datum681.exponent
  root0 := Elkies28.K28Z004.datum681.root
  root1 := Elkies28.K28Z004.datum682.root
  root2 := Elkies28.K28Z004.datum683.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52098, by decide⟩ ⟨52099, by decide⟩ ⟨52100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142341) = [(52098, 2), (52099, 2), (52100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum681 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum682 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum683 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum681 (mem260 Elkies28.K28Z004.datum681 hm0) ⟨52098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum682 (mem260 Elkies28.K28Z004.datum682 hm1) ⟨52099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum683 (mem260 Elkies28.K28Z004.datum683 hm2) ⟨52100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142341

namespace Row142342
local instance : Fact (Nat.Prime 642223) := ⟨Elkies28.K28Z004.datum686.prime⟩
noncomputable def split : SplitData 642223 where
  t0 := Elkies28.K28Z004.datum686.translatedRoot
  t1 := Elkies28.K28Z004.datum687.translatedRoot
  t2 := Elkies28.K28Z004.datum688.translatedRoot
  exponent := Elkies28.K28Z004.datum686.exponent
  root0 := Elkies28.K28Z004.datum686.root
  root1 := Elkies28.K28Z004.datum687.root
  root2 := Elkies28.K28Z004.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52103, by decide⟩ ⟨52104, by decide⟩ ⟨52105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142342) = [(52103, 2), (52104, 2), (52105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum686 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum687 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum688 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum686 (mem260 Elkies28.K28Z004.datum686 hm0) ⟨52103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum687 (mem260 Elkies28.K28Z004.datum687 hm1) ⟨52104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum688 (mem260 Elkies28.K28Z004.datum688 hm2) ⟨52105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142342

namespace Row142343
local instance : Fact (Nat.Prime 642487) := ⟨Elkies28.K28Z004.datum700.prime⟩
noncomputable def split : SplitData 642487 where
  t0 := Elkies28.K28Z004.datum700.translatedRoot
  t1 := Elkies28.K28Z004.datum701.translatedRoot
  t2 := Elkies28.K28Z004.datum702.translatedRoot
  exponent := Elkies28.K28Z004.datum700.exponent
  root0 := Elkies28.K28Z004.datum700.root
  root1 := Elkies28.K28Z004.datum701.root
  root2 := Elkies28.K28Z004.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52117, by decide⟩ ⟨52118, by decide⟩ ⟨52119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142343) = [(52117, 2), (52118, 2), (52119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum700 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum701 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum702 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum700 (mem260 Elkies28.K28Z004.datum700 hm0) ⟨52117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum701 (mem260 Elkies28.K28Z004.datum701 hm1) ⟨52118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum702 (mem260 Elkies28.K28Z004.datum702 hm2) ⟨52119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142343

namespace Row142344
local instance : Fact (Nat.Prime 642581) := ⟨Elkies28.K28Z004.datum705.prime⟩
noncomputable def split : SplitData 642581 where
  t0 := Elkies28.K28Z004.datum705.translatedRoot
  t1 := Elkies28.K28Z004.datum706.translatedRoot
  t2 := Elkies28.K28Z004.datum707.translatedRoot
  exponent := Elkies28.K28Z004.datum705.exponent
  root0 := Elkies28.K28Z004.datum705.root
  root1 := Elkies28.K28Z004.datum706.root
  root2 := Elkies28.K28Z004.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52122, by decide⟩ ⟨52123, by decide⟩ ⟨52124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142344) = [(52122, 2), (52123, 2), (52124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum705 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum706 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum707 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum705 (mem260 Elkies28.K28Z004.datum705 hm0) ⟨52122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum706 (mem260 Elkies28.K28Z004.datum706 hm1) ⟨52123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum707 (mem260 Elkies28.K28Z004.datum707 hm2) ⟨52124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142344

namespace Row142345
local instance : Fact (Nat.Prime 642701) := ⟨Elkies28.K28Z004.datum711.prime⟩
noncomputable def split : SplitData 642701 where
  t0 := Elkies28.K28Z004.datum711.translatedRoot
  t1 := Elkies28.K28Z004.datum712.translatedRoot
  t2 := Elkies28.K28Z004.datum713.translatedRoot
  exponent := Elkies28.K28Z004.datum711.exponent
  root0 := Elkies28.K28Z004.datum711.root
  root1 := Elkies28.K28Z004.datum712.root
  root2 := Elkies28.K28Z004.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52128, by decide⟩ ⟨52129, by decide⟩ ⟨52130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142345) = [(52128, 2), (52129, 2), (52130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum711 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum712 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum713 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum711 (mem260 Elkies28.K28Z004.datum711 hm0) ⟨52128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum712 (mem260 Elkies28.K28Z004.datum712 hm1) ⟨52129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum713 (mem260 Elkies28.K28Z004.datum713 hm2) ⟨52130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142345

namespace Row142346
local instance : Fact (Nat.Prime 642737) := ⟨Elkies28.K28Z004.datum714.prime⟩
noncomputable def split : SplitData 642737 where
  t0 := Elkies28.K28Z004.datum714.translatedRoot
  t1 := Elkies28.K28Z004.datum715.translatedRoot
  t2 := Elkies28.K28Z004.datum716.translatedRoot
  exponent := Elkies28.K28Z004.datum714.exponent
  root0 := Elkies28.K28Z004.datum714.root
  root1 := Elkies28.K28Z004.datum715.root
  root2 := Elkies28.K28Z004.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52131, by decide⟩ ⟨52132, by decide⟩ ⟨52133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142346) = [(52131, 2), (52132, 2), (52133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum714 (mem260 Elkies28.K28Z004.datum714 hm0) ⟨52131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum715 (mem260 Elkies28.K28Z004.datum715 hm1) ⟨52132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum716 (mem260 Elkies28.K28Z004.datum716 hm2) ⟨52133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142346

namespace Row142347
local instance : Fact (Nat.Prime 642997) := ⟨Elkies28.K28Z004.datum731.prime⟩
noncomputable def split : SplitData 642997 where
  t0 := Elkies28.K28Z004.datum731.translatedRoot
  t1 := Elkies28.K28Z004.datum732.translatedRoot
  t2 := Elkies28.K28Z004.datum733.translatedRoot
  exponent := Elkies28.K28Z004.datum731.exponent
  root0 := Elkies28.K28Z004.datum731.root
  root1 := Elkies28.K28Z004.datum732.root
  root2 := Elkies28.K28Z004.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52148, by decide⟩ ⟨52149, by decide⟩ ⟨52150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142347) = [(52148, 2), (52149, 2), (52150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum731 (mem260 Elkies28.K28Z004.datum731 hm0) ⟨52148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum732 (mem260 Elkies28.K28Z004.datum732 hm1) ⟨52149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum733 (mem260 Elkies28.K28Z004.datum733 hm2) ⟨52150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142347

def part000 : List (Fin 149155) := [rowFin 142248, rowFin 142249, rowFin 142250, rowFin 142251, rowFin 142252, rowFin 142253, rowFin 142254, rowFin 142255, rowFin 142256, rowFin 142257]

def part001 : List (Fin 149155) := [rowFin 142258, rowFin 142259, rowFin 142260, rowFin 142261, rowFin 142262, rowFin 142263, rowFin 142264, rowFin 142265, rowFin 142266, rowFin 142267]

def part002 : List (Fin 149155) := [rowFin 142268, rowFin 142269, rowFin 142270, rowFin 142271, rowFin 142272, rowFin 142273, rowFin 142274, rowFin 142275, rowFin 142276, rowFin 142277]

def part003 : List (Fin 149155) := [rowFin 142278, rowFin 142279, rowFin 142280, rowFin 142281, rowFin 142282, rowFin 142283, rowFin 142284, rowFin 142285, rowFin 142286, rowFin 142287]

def part004 : List (Fin 149155) := [rowFin 142288, rowFin 142289, rowFin 142290, rowFin 142291, rowFin 142292, rowFin 142293, rowFin 142294, rowFin 142295, rowFin 142296, rowFin 142297]

def part005 : List (Fin 149155) := [rowFin 142298, rowFin 142299, rowFin 142300, rowFin 142301, rowFin 142302, rowFin 142303, rowFin 142304, rowFin 142305, rowFin 142306, rowFin 142307]

def part006 : List (Fin 149155) := [rowFin 142308, rowFin 142309, rowFin 142310, rowFin 142311, rowFin 142312, rowFin 142313, rowFin 142314, rowFin 142315, rowFin 142316, rowFin 142317]

def part007 : List (Fin 149155) := [rowFin 142318, rowFin 142319, rowFin 142320, rowFin 142321, rowFin 142322, rowFin 142323, rowFin 142324, rowFin 142325, rowFin 142326, rowFin 142327]

def part008 : List (Fin 149155) := [rowFin 142328, rowFin 142329, rowFin 142330, rowFin 142331, rowFin 142332, rowFin 142333, rowFin 142334, rowFin 142335, rowFin 142336, rowFin 142337]

def part009 : List (Fin 149155) := [rowFin 142338, rowFin 142339, rowFin 142340, rowFin 142341, rowFin 142342, rowFin 142343, rowFin 142344, rowFin 142345, rowFin 142346, rowFin 142347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142248.done (And.intro Row142249.done (And.intro Row142250.done (And.intro Row142251.done (And.intro Row142252.done (And.intro Row142253.done (And.intro Row142254.done (And.intro Row142255.done (And.intro Row142256.done (Row142257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142258.done (And.intro Row142259.done (And.intro Row142260.done (And.intro Row142261.done (And.intro Row142262.done (And.intro Row142263.done (And.intro Row142264.done (And.intro Row142265.done (And.intro Row142266.done (Row142267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142268.done (And.intro Row142269.done (And.intro Row142270.done (And.intro Row142271.done (And.intro Row142272.done (And.intro Row142273.done (And.intro Row142274.done (And.intro Row142275.done (And.intro Row142276.done (Row142277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142278.done (And.intro Row142279.done (And.intro Row142280.done (And.intro Row142281.done (And.intro Row142282.done (And.intro Row142283.done (And.intro Row142284.done (And.intro Row142285.done (And.intro Row142286.done (Row142287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142288.done (And.intro Row142289.done (And.intro Row142290.done (And.intro Row142291.done (And.intro Row142292.done (And.intro Row142293.done (And.intro Row142294.done (And.intro Row142295.done (And.intro Row142296.done (Row142297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142298.done (And.intro Row142299.done (And.intro Row142300.done (And.intro Row142301.done (And.intro Row142302.done (And.intro Row142303.done (And.intro Row142304.done (And.intro Row142305.done (And.intro Row142306.done (Row142307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142308.done (And.intro Row142309.done (And.intro Row142310.done (And.intro Row142311.done (And.intro Row142312.done (And.intro Row142313.done (And.intro Row142314.done (And.intro Row142315.done (And.intro Row142316.done (Row142317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142318.done (And.intro Row142319.done (And.intro Row142320.done (And.intro Row142321.done (And.intro Row142322.done (And.intro Row142323.done (And.intro Row142324.done (And.intro Row142325.done (And.intro Row142326.done (Row142327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142328.done (And.intro Row142329.done (And.intro Row142330.done (And.intro Row142331.done (And.intro Row142332.done (And.intro Row142333.done (And.intro Row142334.done (And.intro Row142335.done (And.intro Row142336.done (Row142337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142338.done (And.intro Row142339.done (And.intro Row142340.done (And.intro Row142341.done (And.intro Row142342.done (And.intro Row142343.done (And.intro Row142344.done (And.intro Row142345.done (And.intro Row142346.done (Row142347.done)))))))))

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
end Elkies28.ScalarShards.G087
