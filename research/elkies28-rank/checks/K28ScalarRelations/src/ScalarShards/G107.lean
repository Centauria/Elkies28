import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z016

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G107
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem317 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C317.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem318 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C318.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem319 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C319.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))

private lemma mem320 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C320.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem321 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C321.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row144248
local instance : Fact (Nat.Prime 797131) := ⟨Elkies28.K28Z016.datum178.prime⟩
noncomputable def split : SplitData 797131 where
  t0 := Elkies28.K28Z016.datum178.translatedRoot
  t1 := Elkies28.K28Z016.datum179.translatedRoot
  t2 := Elkies28.K28Z016.datum180.translatedRoot
  exponent := Elkies28.K28Z016.datum178.exponent
  root0 := Elkies28.K28Z016.datum178.root
  root1 := Elkies28.K28Z016.datum179.root
  root2 := Elkies28.K28Z016.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63595, by decide⟩ ⟨63596, by decide⟩ ⟨63597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144248) = [(63595, 2), (63596, 2), (63597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum178 (mem317 Elkies28.K28Z016.datum178 hm0) ⟨63595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum179 (mem317 Elkies28.K28Z016.datum179 hm1) ⟨63596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum180 (mem317 Elkies28.K28Z016.datum180 hm2) ⟨63597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144248

namespace Row144249
local instance : Fact (Nat.Prime 797551) := ⟨Elkies28.K28Z016.datum194.prime⟩
noncomputable def split : SplitData 797551 where
  t0 := Elkies28.K28Z016.datum194.translatedRoot
  t1 := Elkies28.K28Z016.datum195.translatedRoot
  t2 := Elkies28.K28Z016.datum196.translatedRoot
  exponent := Elkies28.K28Z016.datum194.exponent
  root0 := Elkies28.K28Z016.datum194.root
  root1 := Elkies28.K28Z016.datum195.root
  root2 := Elkies28.K28Z016.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63611, by decide⟩ ⟨63612, by decide⟩ ⟨63613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144249) = [(63611, 2), (63612, 2), (63613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum194 (mem318 Elkies28.K28Z016.datum194 hm0) ⟨63611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum195 (mem318 Elkies28.K28Z016.datum195 hm1) ⟨63612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum196 (mem318 Elkies28.K28Z016.datum196 hm2) ⟨63613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144249

namespace Row144250
local instance : Fact (Nat.Prime 797627) := ⟨Elkies28.K28Z016.datum201.prime⟩
noncomputable def split : SplitData 797627 where
  t0 := Elkies28.K28Z016.datum201.translatedRoot
  t1 := Elkies28.K28Z016.datum202.translatedRoot
  t2 := Elkies28.K28Z016.datum203.translatedRoot
  exponent := Elkies28.K28Z016.datum201.exponent
  root0 := Elkies28.K28Z016.datum201.root
  root1 := Elkies28.K28Z016.datum202.root
  root2 := Elkies28.K28Z016.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63618, by decide⟩ ⟨63619, by decide⟩ ⟨63620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144250) = [(63618, 2), (63619, 2), (63620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum201 (mem318 Elkies28.K28Z016.datum201 hm0) ⟨63618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum202 (mem318 Elkies28.K28Z016.datum202 hm1) ⟨63619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum203 (mem318 Elkies28.K28Z016.datum203 hm2) ⟨63620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144250

namespace Row144251
local instance : Fact (Nat.Prime 797729) := ⟨Elkies28.K28Z016.datum206.prime⟩
noncomputable def split : SplitData 797729 where
  t0 := Elkies28.K28Z016.datum206.translatedRoot
  t1 := Elkies28.K28Z016.datum207.translatedRoot
  t2 := Elkies28.K28Z016.datum208.translatedRoot
  exponent := Elkies28.K28Z016.datum206.exponent
  root0 := Elkies28.K28Z016.datum206.root
  root1 := Elkies28.K28Z016.datum207.root
  root2 := Elkies28.K28Z016.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63623, by decide⟩ ⟨63624, by decide⟩ ⟨63625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144251) = [(63623, 2), (63624, 2), (63625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum206 (mem318 Elkies28.K28Z016.datum206 hm0) ⟨63623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum207 (mem318 Elkies28.K28Z016.datum207 hm1) ⟨63624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum208 (mem318 Elkies28.K28Z016.datum208 hm2) ⟨63625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144251

namespace Row144252
local instance : Fact (Nat.Prime 797869) := ⟨Elkies28.K28Z016.datum211.prime⟩
noncomputable def split : SplitData 797869 where
  t0 := Elkies28.K28Z016.datum211.translatedRoot
  t1 := Elkies28.K28Z016.datum212.translatedRoot
  t2 := Elkies28.K28Z016.datum213.translatedRoot
  exponent := Elkies28.K28Z016.datum211.exponent
  root0 := Elkies28.K28Z016.datum211.root
  root1 := Elkies28.K28Z016.datum212.root
  root2 := Elkies28.K28Z016.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63628, by decide⟩ ⟨63629, by decide⟩ ⟨63630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144252) = [(63628, 2), (63629, 2), (63630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum211 (mem318 Elkies28.K28Z016.datum211 hm0) ⟨63628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum212 (mem318 Elkies28.K28Z016.datum212 hm1) ⟨63629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum213 (mem318 Elkies28.K28Z016.datum213 hm2) ⟨63630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144252

namespace Row144253
local instance : Fact (Nat.Prime 797897) := ⟨Elkies28.K28Z016.datum215.prime⟩
noncomputable def split : SplitData 797897 where
  t0 := Elkies28.K28Z016.datum215.translatedRoot
  t1 := Elkies28.K28Z016.datum216.translatedRoot
  t2 := Elkies28.K28Z016.datum217.translatedRoot
  exponent := Elkies28.K28Z016.datum215.exponent
  root0 := Elkies28.K28Z016.datum215.root
  root1 := Elkies28.K28Z016.datum216.root
  root2 := Elkies28.K28Z016.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63632, by decide⟩ ⟨63633, by decide⟩ ⟨63634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144253) = [(63632, 2), (63633, 2), (63634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum215 (mem318 Elkies28.K28Z016.datum215 hm0) ⟨63632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum216 (mem318 Elkies28.K28Z016.datum216 hm1) ⟨63633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum217 (mem318 Elkies28.K28Z016.datum217 hm2) ⟨63634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144253

namespace Row144254
local instance : Fact (Nat.Prime 797933) := ⟨Elkies28.K28Z016.datum218.prime⟩
noncomputable def split : SplitData 797933 where
  t0 := Elkies28.K28Z016.datum218.translatedRoot
  t1 := Elkies28.K28Z016.datum219.translatedRoot
  t2 := Elkies28.K28Z016.datum220.translatedRoot
  exponent := Elkies28.K28Z016.datum218.exponent
  root0 := Elkies28.K28Z016.datum218.root
  root1 := Elkies28.K28Z016.datum219.root
  root2 := Elkies28.K28Z016.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63635, by decide⟩ ⟨63636, by decide⟩ ⟨63637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144254) = [(63635, 2), (63636, 2), (63637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum218 (mem318 Elkies28.K28Z016.datum218 hm0) ⟨63635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum219 (mem318 Elkies28.K28Z016.datum219 hm1) ⟨63636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum220 (mem318 Elkies28.K28Z016.datum220 hm2) ⟨63637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144254

namespace Row144255
local instance : Fact (Nat.Prime 797947) := ⟨Elkies28.K28Z016.datum221.prime⟩
noncomputable def split : SplitData 797947 where
  t0 := Elkies28.K28Z016.datum221.translatedRoot
  t1 := Elkies28.K28Z016.datum222.translatedRoot
  t2 := Elkies28.K28Z016.datum223.translatedRoot
  exponent := Elkies28.K28Z016.datum221.exponent
  root0 := Elkies28.K28Z016.datum221.root
  root1 := Elkies28.K28Z016.datum222.root
  root2 := Elkies28.K28Z016.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63638, by decide⟩ ⟨63639, by decide⟩ ⟨63640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144255) = [(63638, 2), (63639, 2), (63640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum221 (mem318 Elkies28.K28Z016.datum221 hm0) ⟨63638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum222 (mem318 Elkies28.K28Z016.datum222 hm1) ⟨63639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum223 (mem318 Elkies28.K28Z016.datum223 hm2) ⟨63640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144255

namespace Row144256
local instance : Fact (Nat.Prime 798067) := ⟨Elkies28.K28Z016.datum227.prime⟩
noncomputable def split : SplitData 798067 where
  t0 := Elkies28.K28Z016.datum227.translatedRoot
  t1 := Elkies28.K28Z016.datum228.translatedRoot
  t2 := Elkies28.K28Z016.datum229.translatedRoot
  exponent := Elkies28.K28Z016.datum227.exponent
  root0 := Elkies28.K28Z016.datum227.root
  root1 := Elkies28.K28Z016.datum228.root
  root2 := Elkies28.K28Z016.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63644, by decide⟩ ⟨63645, by decide⟩ ⟨63646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144256) = [(63644, 2), (63645, 2), (63646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum227 (mem318 Elkies28.K28Z016.datum227 hm0) ⟨63644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum228 (mem318 Elkies28.K28Z016.datum228 hm1) ⟨63645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum229 (mem318 Elkies28.K28Z016.datum229 hm2) ⟨63646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144256

namespace Row144257
local instance : Fact (Nat.Prime 798079) := ⟨Elkies28.K28Z016.datum231.prime⟩
noncomputable def split : SplitData 798079 where
  t0 := Elkies28.K28Z016.datum231.translatedRoot
  t1 := Elkies28.K28Z016.datum232.translatedRoot
  t2 := Elkies28.K28Z016.datum233.translatedRoot
  exponent := Elkies28.K28Z016.datum231.exponent
  root0 := Elkies28.K28Z016.datum231.root
  root1 := Elkies28.K28Z016.datum232.root
  root2 := Elkies28.K28Z016.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63648, by decide⟩ ⟨63649, by decide⟩ ⟨63650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144257) = [(63648, 2), (63649, 2), (63650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum231 (mem318 Elkies28.K28Z016.datum231 hm0) ⟨63648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum232 (mem318 Elkies28.K28Z016.datum232 hm1) ⟨63649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum233 (mem318 Elkies28.K28Z016.datum233 hm2) ⟨63650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144257

namespace Row144258
local instance : Fact (Nat.Prime 798179) := ⟨Elkies28.K28Z016.datum239.prime⟩
noncomputable def split : SplitData 798179 where
  t0 := Elkies28.K28Z016.datum239.translatedRoot
  t1 := Elkies28.K28Z016.datum240.translatedRoot
  t2 := Elkies28.K28Z016.datum241.translatedRoot
  exponent := Elkies28.K28Z016.datum239.exponent
  root0 := Elkies28.K28Z016.datum239.root
  root1 := Elkies28.K28Z016.datum240.root
  root2 := Elkies28.K28Z016.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63656, by decide⟩ ⟨63657, by decide⟩ ⟨63658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144258) = [(63656, 2), (63657, 2), (63658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum239 (mem318 Elkies28.K28Z016.datum239 hm0) ⟨63656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum240 (mem318 Elkies28.K28Z016.datum240 hm1) ⟨63657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum241 (mem318 Elkies28.K28Z016.datum241 hm2) ⟨63658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144258

namespace Row144259
local instance : Fact (Nat.Prime 798221) := ⟨Elkies28.K28Z016.datum244.prime⟩
noncomputable def split : SplitData 798221 where
  t0 := Elkies28.K28Z016.datum244.translatedRoot
  t1 := Elkies28.K28Z016.datum245.translatedRoot
  t2 := Elkies28.K28Z016.datum246.translatedRoot
  exponent := Elkies28.K28Z016.datum244.exponent
  root0 := Elkies28.K28Z016.datum244.root
  root1 := Elkies28.K28Z016.datum245.root
  root2 := Elkies28.K28Z016.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63661, by decide⟩ ⟨63662, by decide⟩ ⟨63663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144259) = [(63661, 2), (63662, 2), (63663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum244 (mem318 Elkies28.K28Z016.datum244 hm0) ⟨63661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum245 (mem318 Elkies28.K28Z016.datum245 hm1) ⟨63662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum246 (mem318 Elkies28.K28Z016.datum246 hm2) ⟨63663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144259

namespace Row144260
local instance : Fact (Nat.Prime 798503) := ⟨Elkies28.K28Z016.datum255.prime⟩
noncomputable def split : SplitData 798503 where
  t0 := Elkies28.K28Z016.datum255.translatedRoot
  t1 := Elkies28.K28Z016.datum256.translatedRoot
  t2 := Elkies28.K28Z016.datum257.translatedRoot
  exponent := Elkies28.K28Z016.datum255.exponent
  root0 := Elkies28.K28Z016.datum255.root
  root1 := Elkies28.K28Z016.datum256.root
  root2 := Elkies28.K28Z016.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63672, by decide⟩ ⟨63673, by decide⟩ ⟨63674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144260) = [(63672, 2), (63673, 2), (63674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum255 (mem318 Elkies28.K28Z016.datum255 hm0) ⟨63672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum256 (mem318 Elkies28.K28Z016.datum256 hm1) ⟨63673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum257 (mem318 Elkies28.K28Z016.datum257 hm2) ⟨63674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144260

namespace Row144261
local instance : Fact (Nat.Prime 798667) := ⟨Elkies28.K28Z016.datum264.prime⟩
noncomputable def split : SplitData 798667 where
  t0 := Elkies28.K28Z016.datum264.translatedRoot
  t1 := Elkies28.K28Z016.datum265.translatedRoot
  t2 := Elkies28.K28Z016.datum266.translatedRoot
  exponent := Elkies28.K28Z016.datum264.exponent
  root0 := Elkies28.K28Z016.datum264.root
  root1 := Elkies28.K28Z016.datum265.root
  root2 := Elkies28.K28Z016.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63681, by decide⟩ ⟨63682, by decide⟩ ⟨63683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144261) = [(63681, 2), (63682, 2), (63683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum264 (mem318 Elkies28.K28Z016.datum264 hm0) ⟨63681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum265 (mem318 Elkies28.K28Z016.datum265 hm1) ⟨63682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum266 (mem318 Elkies28.K28Z016.datum266 hm2) ⟨63683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144261

namespace Row144262
local instance : Fact (Nat.Prime 798799) := ⟨Elkies28.K28Z016.datum272.prime⟩
noncomputable def split : SplitData 798799 where
  t0 := Elkies28.K28Z016.datum272.translatedRoot
  t1 := Elkies28.K28Z016.datum273.translatedRoot
  t2 := Elkies28.K28Z016.datum274.translatedRoot
  exponent := Elkies28.K28Z016.datum272.exponent
  root0 := Elkies28.K28Z016.datum272.root
  root1 := Elkies28.K28Z016.datum273.root
  root2 := Elkies28.K28Z016.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63689, by decide⟩ ⟨63690, by decide⟩ ⟨63691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144262) = [(63689, 2), (63690, 2), (63691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum272 (mem318 Elkies28.K28Z016.datum272 hm0) ⟨63689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum273 (mem318 Elkies28.K28Z016.datum273 hm1) ⟨63690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum274 (mem318 Elkies28.K28Z016.datum274 hm2) ⟨63691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144262

namespace Row144263
local instance : Fact (Nat.Prime 798929) := ⟨Elkies28.K28Z016.datum278.prime⟩
noncomputable def split : SplitData 798929 where
  t0 := Elkies28.K28Z016.datum278.translatedRoot
  t1 := Elkies28.K28Z016.datum279.translatedRoot
  t2 := Elkies28.K28Z016.datum280.translatedRoot
  exponent := Elkies28.K28Z016.datum278.exponent
  root0 := Elkies28.K28Z016.datum278.root
  root1 := Elkies28.K28Z016.datum279.root
  root2 := Elkies28.K28Z016.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63695, by decide⟩ ⟨63696, by decide⟩ ⟨63697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144263) = [(63695, 2), (63696, 2), (63697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum278 (mem318 Elkies28.K28Z016.datum278 hm0) ⟨63695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum279 (mem318 Elkies28.K28Z016.datum279 hm1) ⟨63696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum280 (mem318 Elkies28.K28Z016.datum280 hm2) ⟨63697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144263

namespace Row144264
local instance : Fact (Nat.Prime 798961) := ⟨Elkies28.K28Z016.datum282.prime⟩
noncomputable def split : SplitData 798961 where
  t0 := Elkies28.K28Z016.datum282.translatedRoot
  t1 := Elkies28.K28Z016.datum283.translatedRoot
  t2 := Elkies28.K28Z016.datum284.translatedRoot
  exponent := Elkies28.K28Z016.datum282.exponent
  root0 := Elkies28.K28Z016.datum282.root
  root1 := Elkies28.K28Z016.datum283.root
  root2 := Elkies28.K28Z016.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63699, by decide⟩ ⟨63700, by decide⟩ ⟨63701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144264) = [(63699, 2), (63700, 2), (63701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum282 (mem318 Elkies28.K28Z016.datum282 hm0) ⟨63699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum283 (mem318 Elkies28.K28Z016.datum283 hm1) ⟨63700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum284 (mem318 Elkies28.K28Z016.datum284 hm2) ⟨63701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144264

namespace Row144265
local instance : Fact (Nat.Prime 799003) := ⟨Elkies28.K28Z016.datum285.prime⟩
noncomputable def split : SplitData 799003 where
  t0 := Elkies28.K28Z016.datum285.translatedRoot
  t1 := Elkies28.K28Z016.datum286.translatedRoot
  t2 := Elkies28.K28Z016.datum287.translatedRoot
  exponent := Elkies28.K28Z016.datum285.exponent
  root0 := Elkies28.K28Z016.datum285.root
  root1 := Elkies28.K28Z016.datum286.root
  root2 := Elkies28.K28Z016.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63702, by decide⟩ ⟨63703, by decide⟩ ⟨63704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144265) = [(63702, 2), (63703, 2), (63704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum285 (mem318 Elkies28.K28Z016.datum285 hm0) ⟨63702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum286 (mem318 Elkies28.K28Z016.datum286 hm1) ⟨63703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum287 (mem318 Elkies28.K28Z016.datum287 hm2) ⟨63704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144265

namespace Row144266
local instance : Fact (Nat.Prime 799021) := ⟨Elkies28.K28Z016.datum288.prime⟩
noncomputable def split : SplitData 799021 where
  t0 := Elkies28.K28Z016.datum288.translatedRoot
  t1 := Elkies28.K28Z016.datum289.translatedRoot
  t2 := Elkies28.K28Z016.datum290.translatedRoot
  exponent := Elkies28.K28Z016.datum288.exponent
  root0 := Elkies28.K28Z016.datum288.root
  root1 := Elkies28.K28Z016.datum289.root
  root2 := Elkies28.K28Z016.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63705, by decide⟩ ⟨63706, by decide⟩ ⟨63707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144266) = [(63705, 2), (63706, 2), (63707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum288 (mem318 Elkies28.K28Z016.datum288 hm0) ⟨63705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum289 (mem318 Elkies28.K28Z016.datum289 hm1) ⟨63706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum290 (mem318 Elkies28.K28Z016.datum290 hm2) ⟨63707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144266

namespace Row144267
local instance : Fact (Nat.Prime 799061) := ⟨Elkies28.K28Z016.datum292.prime⟩
noncomputable def split : SplitData 799061 where
  t0 := Elkies28.K28Z016.datum292.translatedRoot
  t1 := Elkies28.K28Z016.datum293.translatedRoot
  t2 := Elkies28.K28Z016.datum294.translatedRoot
  exponent := Elkies28.K28Z016.datum292.exponent
  root0 := Elkies28.K28Z016.datum292.root
  root1 := Elkies28.K28Z016.datum293.root
  root2 := Elkies28.K28Z016.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63709, by decide⟩ ⟨63710, by decide⟩ ⟨63711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144267) = [(63709, 2), (63710, 2), (63711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum292 (mem318 Elkies28.K28Z016.datum292 hm0) ⟨63709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum293 (mem318 Elkies28.K28Z016.datum293 hm1) ⟨63710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum294 (mem318 Elkies28.K28Z016.datum294 hm2) ⟨63711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144267

namespace Row144268
local instance : Fact (Nat.Prime 799151) := ⟨Elkies28.K28Z016.datum300.prime⟩
noncomputable def split : SplitData 799151 where
  t0 := Elkies28.K28Z016.datum300.translatedRoot
  t1 := Elkies28.K28Z016.datum301.translatedRoot
  t2 := Elkies28.K28Z016.datum302.translatedRoot
  exponent := Elkies28.K28Z016.datum300.exponent
  root0 := Elkies28.K28Z016.datum300.root
  root1 := Elkies28.K28Z016.datum301.root
  root2 := Elkies28.K28Z016.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63717, by decide⟩ ⟨63718, by decide⟩ ⟨63719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144268) = [(63717, 2), (63718, 2), (63719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum300 (mem318 Elkies28.K28Z016.datum300 hm0) ⟨63717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum301 (mem318 Elkies28.K28Z016.datum301 hm1) ⟨63718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum302 (mem318 Elkies28.K28Z016.datum302 hm2) ⟨63719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144268

namespace Row144269
local instance : Fact (Nat.Prime 799259) := ⟨Elkies28.K28Z016.datum305.prime⟩
noncomputable def split : SplitData 799259 where
  t0 := Elkies28.K28Z016.datum305.translatedRoot
  t1 := Elkies28.K28Z016.datum306.translatedRoot
  t2 := Elkies28.K28Z016.datum307.translatedRoot
  exponent := Elkies28.K28Z016.datum305.exponent
  root0 := Elkies28.K28Z016.datum305.root
  root1 := Elkies28.K28Z016.datum306.root
  root2 := Elkies28.K28Z016.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63722, by decide⟩ ⟨63723, by decide⟩ ⟨63724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144269) = [(63722, 2), (63723, 2), (63724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum305 (mem318 Elkies28.K28Z016.datum305 hm0) ⟨63722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum306 (mem318 Elkies28.K28Z016.datum306 hm1) ⟨63723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum307 (mem318 Elkies28.K28Z016.datum307 hm2) ⟨63724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144269

namespace Row144270
local instance : Fact (Nat.Prime 799307) := ⟨Elkies28.K28Z016.datum310.prime⟩
noncomputable def split : SplitData 799307 where
  t0 := Elkies28.K28Z016.datum310.translatedRoot
  t1 := Elkies28.K28Z016.datum311.translatedRoot
  t2 := Elkies28.K28Z016.datum312.translatedRoot
  exponent := Elkies28.K28Z016.datum310.exponent
  root0 := Elkies28.K28Z016.datum310.root
  root1 := Elkies28.K28Z016.datum311.root
  root2 := Elkies28.K28Z016.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63727, by decide⟩ ⟨63728, by decide⟩ ⟨63729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144270) = [(63727, 2), (63728, 2), (63729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum310 (mem318 Elkies28.K28Z016.datum310 hm0) ⟨63727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum311 (mem318 Elkies28.K28Z016.datum311 hm1) ⟨63728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum312 (mem318 Elkies28.K28Z016.datum312 hm2) ⟨63729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144270

namespace Row144271
local instance : Fact (Nat.Prime 799343) := ⟨Elkies28.K28Z016.datum313.prime⟩
noncomputable def split : SplitData 799343 where
  t0 := Elkies28.K28Z016.datum313.translatedRoot
  t1 := Elkies28.K28Z016.datum314.translatedRoot
  t2 := Elkies28.K28Z016.datum315.translatedRoot
  exponent := Elkies28.K28Z016.datum313.exponent
  root0 := Elkies28.K28Z016.datum313.root
  root1 := Elkies28.K28Z016.datum314.root
  root2 := Elkies28.K28Z016.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63730, by decide⟩ ⟨63731, by decide⟩ ⟨63732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144271) = [(63730, 2), (63731, 2), (63732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum313 (mem318 Elkies28.K28Z016.datum313 hm0) ⟨63730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum314 (mem318 Elkies28.K28Z016.datum314 hm1) ⟨63731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum315 (mem318 Elkies28.K28Z016.datum315 hm2) ⟨63732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144271

namespace Row144272
local instance : Fact (Nat.Prime 799361) := ⟨Elkies28.K28Z016.datum316.prime⟩
noncomputable def split : SplitData 799361 where
  t0 := Elkies28.K28Z016.datum316.translatedRoot
  t1 := Elkies28.K28Z016.datum317.translatedRoot
  t2 := Elkies28.K28Z016.datum318.translatedRoot
  exponent := Elkies28.K28Z016.datum316.exponent
  root0 := Elkies28.K28Z016.datum316.root
  root1 := Elkies28.K28Z016.datum317.root
  root2 := Elkies28.K28Z016.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63733, by decide⟩ ⟨63734, by decide⟩ ⟨63735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144272) = [(63733, 2), (63734, 2), (63735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum316 (mem318 Elkies28.K28Z016.datum316 hm0) ⟨63733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum317 (mem318 Elkies28.K28Z016.datum317 hm1) ⟨63734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum318 (mem318 Elkies28.K28Z016.datum318 hm2) ⟨63735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144272

namespace Row144273
local instance : Fact (Nat.Prime 799543) := ⟨Elkies28.K28Z016.datum330.prime⟩
noncomputable def split : SplitData 799543 where
  t0 := Elkies28.K28Z016.datum330.translatedRoot
  t1 := Elkies28.K28Z016.datum331.translatedRoot
  t2 := Elkies28.K28Z016.datum332.translatedRoot
  exponent := Elkies28.K28Z016.datum330.exponent
  root0 := Elkies28.K28Z016.datum330.root
  root1 := Elkies28.K28Z016.datum331.root
  root2 := Elkies28.K28Z016.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63747, by decide⟩ ⟨63748, by decide⟩ ⟨63749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144273) = [(63747, 2), (63748, 2), (63749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum330 (mem318 Elkies28.K28Z016.datum330 hm0) ⟨63747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum331 (mem318 Elkies28.K28Z016.datum331 hm1) ⟨63748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum332 (mem318 Elkies28.K28Z016.datum332 hm2) ⟨63749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144273

namespace Row144274
local instance : Fact (Nat.Prime 800119) := ⟨Elkies28.K28Z016.datum361.prime⟩
noncomputable def split : SplitData 800119 where
  t0 := Elkies28.K28Z016.datum361.translatedRoot
  t1 := Elkies28.K28Z016.datum362.translatedRoot
  t2 := Elkies28.K28Z016.datum363.translatedRoot
  exponent := Elkies28.K28Z016.datum361.exponent
  root0 := Elkies28.K28Z016.datum361.root
  root1 := Elkies28.K28Z016.datum362.root
  root2 := Elkies28.K28Z016.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63778, by decide⟩ ⟨63779, by decide⟩ ⟨63780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144274) = [(63778, 2), (63779, 2), (63780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum361 (mem318 Elkies28.K28Z016.datum361 hm0) ⟨63778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum362 (mem318 Elkies28.K28Z016.datum362 hm1) ⟨63779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum363 (mem318 Elkies28.K28Z016.datum363 hm2) ⟨63780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144274

namespace Row144275
local instance : Fact (Nat.Prime 800237) := ⟨Elkies28.K28Z016.datum371.prime⟩
noncomputable def split : SplitData 800237 where
  t0 := Elkies28.K28Z016.datum371.translatedRoot
  t1 := Elkies28.K28Z016.datum372.translatedRoot
  t2 := Elkies28.K28Z016.datum373.translatedRoot
  exponent := Elkies28.K28Z016.datum371.exponent
  root0 := Elkies28.K28Z016.datum371.root
  root1 := Elkies28.K28Z016.datum372.root
  root2 := Elkies28.K28Z016.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63788, by decide⟩ ⟨63789, by decide⟩ ⟨63790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144275) = [(63788, 2), (63789, 2), (63790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum371 (mem318 Elkies28.K28Z016.datum371 hm0) ⟨63788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum372 (mem318 Elkies28.K28Z016.datum372 hm1) ⟨63789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum373 (mem318 Elkies28.K28Z016.datum373 hm2) ⟨63790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144275

namespace Row144276
local instance : Fact (Nat.Prime 800291) := ⟨Elkies28.K28Z016.datum376.prime⟩
noncomputable def split : SplitData 800291 where
  t0 := Elkies28.K28Z016.datum376.translatedRoot
  t1 := Elkies28.K28Z016.datum377.translatedRoot
  t2 := Elkies28.K28Z016.datum378.translatedRoot
  exponent := Elkies28.K28Z016.datum376.exponent
  root0 := Elkies28.K28Z016.datum376.root
  root1 := Elkies28.K28Z016.datum377.root
  root2 := Elkies28.K28Z016.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63793, by decide⟩ ⟨63794, by decide⟩ ⟨63795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144276) = [(63793, 2), (63794, 2), (63795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum376 (mem318 Elkies28.K28Z016.datum376 hm0) ⟨63793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum377 (mem318 Elkies28.K28Z016.datum377 hm1) ⟨63794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum378 (mem318 Elkies28.K28Z016.datum378 hm2) ⟨63795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144276

namespace Row144277
local instance : Fact (Nat.Prime 800311) := ⟨Elkies28.K28Z016.datum379.prime⟩
noncomputable def split : SplitData 800311 where
  t0 := Elkies28.K28Z016.datum379.translatedRoot
  t1 := Elkies28.K28Z016.datum380.translatedRoot
  t2 := Elkies28.K28Z016.datum381.translatedRoot
  exponent := Elkies28.K28Z016.datum379.exponent
  root0 := Elkies28.K28Z016.datum379.root
  root1 := Elkies28.K28Z016.datum380.root
  root2 := Elkies28.K28Z016.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63796, by decide⟩ ⟨63797, by decide⟩ ⟨63798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144277) = [(63796, 2), (63797, 2), (63798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ Elkies28.K28C318.rawData := by simp [Elkies28.K28C318.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum379 (mem318 Elkies28.K28Z016.datum379 hm0) ⟨63796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum380 (mem318 Elkies28.K28Z016.datum380 hm1) ⟨63797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum381 (mem318 Elkies28.K28Z016.datum381 hm2) ⟨63798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144277

namespace Row144278
local instance : Fact (Nat.Prime 800351) := ⟨Elkies28.K28Z016.datum383.prime⟩
noncomputable def split : SplitData 800351 where
  t0 := Elkies28.K28Z016.datum383.translatedRoot
  t1 := Elkies28.K28Z016.datum384.translatedRoot
  t2 := Elkies28.K28Z016.datum385.translatedRoot
  exponent := Elkies28.K28Z016.datum383.exponent
  root0 := Elkies28.K28Z016.datum383.root
  root1 := Elkies28.K28Z016.datum384.root
  root2 := Elkies28.K28Z016.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63800, by decide⟩ ⟨63801, by decide⟩ ⟨63802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144278) = [(63800, 2), (63801, 2), (63802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum383 (mem319 Elkies28.K28Z016.datum383 hm0) ⟨63800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum384 (mem319 Elkies28.K28Z016.datum384 hm1) ⟨63801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum385 (mem319 Elkies28.K28Z016.datum385 hm2) ⟨63802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144278

namespace Row144279
local instance : Fact (Nat.Prime 800419) := ⟨Elkies28.K28Z016.datum388.prime⟩
noncomputable def split : SplitData 800419 where
  t0 := Elkies28.K28Z016.datum388.translatedRoot
  t1 := Elkies28.K28Z016.datum389.translatedRoot
  t2 := Elkies28.K28Z016.datum390.translatedRoot
  exponent := Elkies28.K28Z016.datum388.exponent
  root0 := Elkies28.K28Z016.datum388.root
  root1 := Elkies28.K28Z016.datum389.root
  root2 := Elkies28.K28Z016.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63805, by decide⟩ ⟨63806, by decide⟩ ⟨63807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144279) = [(63805, 2), (63806, 2), (63807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum388 (mem319 Elkies28.K28Z016.datum388 hm0) ⟨63805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum389 (mem319 Elkies28.K28Z016.datum389 hm1) ⟨63806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum390 (mem319 Elkies28.K28Z016.datum390 hm2) ⟨63807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144279

namespace Row144280
local instance : Fact (Nat.Prime 800441) := ⟨Elkies28.K28Z016.datum391.prime⟩
noncomputable def split : SplitData 800441 where
  t0 := Elkies28.K28Z016.datum391.translatedRoot
  t1 := Elkies28.K28Z016.datum392.translatedRoot
  t2 := Elkies28.K28Z016.datum393.translatedRoot
  exponent := Elkies28.K28Z016.datum391.exponent
  root0 := Elkies28.K28Z016.datum391.root
  root1 := Elkies28.K28Z016.datum392.root
  root2 := Elkies28.K28Z016.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63808, by decide⟩ ⟨63809, by decide⟩ ⟨63810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144280) = [(63808, 2), (63809, 2), (63810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum391 (mem319 Elkies28.K28Z016.datum391 hm0) ⟨63808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum392 (mem319 Elkies28.K28Z016.datum392 hm1) ⟨63809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum393 (mem319 Elkies28.K28Z016.datum393 hm2) ⟨63810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144280

namespace Row144281
local instance : Fact (Nat.Prime 800483) := ⟨Elkies28.K28Z016.datum396.prime⟩
noncomputable def split : SplitData 800483 where
  t0 := Elkies28.K28Z016.datum396.translatedRoot
  t1 := Elkies28.K28Z016.datum397.translatedRoot
  t2 := Elkies28.K28Z016.datum398.translatedRoot
  exponent := Elkies28.K28Z016.datum396.exponent
  root0 := Elkies28.K28Z016.datum396.root
  root1 := Elkies28.K28Z016.datum397.root
  root2 := Elkies28.K28Z016.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63813, by decide⟩ ⟨63814, by decide⟩ ⟨63815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144281) = [(63813, 2), (63814, 2), (63815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum396 (mem319 Elkies28.K28Z016.datum396 hm0) ⟨63813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum397 (mem319 Elkies28.K28Z016.datum397 hm1) ⟨63814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum398 (mem319 Elkies28.K28Z016.datum398 hm2) ⟨63815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144281

namespace Row144282
local instance : Fact (Nat.Prime 800599) := ⟨Elkies28.K28Z016.datum407.prime⟩
noncomputable def split : SplitData 800599 where
  t0 := Elkies28.K28Z016.datum407.translatedRoot
  t1 := Elkies28.K28Z016.datum408.translatedRoot
  t2 := Elkies28.K28Z016.datum409.translatedRoot
  exponent := Elkies28.K28Z016.datum407.exponent
  root0 := Elkies28.K28Z016.datum407.root
  root1 := Elkies28.K28Z016.datum408.root
  root2 := Elkies28.K28Z016.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63824, by decide⟩ ⟨63825, by decide⟩ ⟨63826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144282) = [(63824, 2), (63825, 2), (63826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum407 (mem319 Elkies28.K28Z016.datum407 hm0) ⟨63824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum408 (mem319 Elkies28.K28Z016.datum408 hm1) ⟨63825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum409 (mem319 Elkies28.K28Z016.datum409 hm2) ⟨63826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144282

namespace Row144283
local instance : Fact (Nat.Prime 800687) := ⟨Elkies28.K28Z016.datum415.prime⟩
noncomputable def split : SplitData 800687 where
  t0 := Elkies28.K28Z016.datum415.translatedRoot
  t1 := Elkies28.K28Z016.datum416.translatedRoot
  t2 := Elkies28.K28Z016.datum417.translatedRoot
  exponent := Elkies28.K28Z016.datum415.exponent
  root0 := Elkies28.K28Z016.datum415.root
  root1 := Elkies28.K28Z016.datum416.root
  root2 := Elkies28.K28Z016.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63832, by decide⟩ ⟨63833, by decide⟩ ⟨63834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144283) = [(63832, 2), (63833, 2), (63834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum415 (mem319 Elkies28.K28Z016.datum415 hm0) ⟨63832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum416 (mem319 Elkies28.K28Z016.datum416 hm1) ⟨63833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum417 (mem319 Elkies28.K28Z016.datum417 hm2) ⟨63834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144283

namespace Row144284
local instance : Fact (Nat.Prime 800759) := ⟨Elkies28.K28Z016.datum423.prime⟩
noncomputable def split : SplitData 800759 where
  t0 := Elkies28.K28Z016.datum423.translatedRoot
  t1 := Elkies28.K28Z016.datum424.translatedRoot
  t2 := Elkies28.K28Z016.datum425.translatedRoot
  exponent := Elkies28.K28Z016.datum423.exponent
  root0 := Elkies28.K28Z016.datum423.root
  root1 := Elkies28.K28Z016.datum424.root
  root2 := Elkies28.K28Z016.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63840, by decide⟩ ⟨63841, by decide⟩ ⟨63842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144284) = [(63840, 2), (63841, 2), (63842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum423 (mem319 Elkies28.K28Z016.datum423 hm0) ⟨63840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum424 (mem319 Elkies28.K28Z016.datum424 hm1) ⟨63841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum425 (mem319 Elkies28.K28Z016.datum425 hm2) ⟨63842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144284

namespace Row144285
local instance : Fact (Nat.Prime 800903) := ⟨Elkies28.K28Z016.datum429.prime⟩
noncomputable def split : SplitData 800903 where
  t0 := Elkies28.K28Z016.datum429.translatedRoot
  t1 := Elkies28.K28Z016.datum430.translatedRoot
  t2 := Elkies28.K28Z016.datum431.translatedRoot
  exponent := Elkies28.K28Z016.datum429.exponent
  root0 := Elkies28.K28Z016.datum429.root
  root1 := Elkies28.K28Z016.datum430.root
  root2 := Elkies28.K28Z016.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63846, by decide⟩ ⟨63847, by decide⟩ ⟨63848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144285) = [(63846, 2), (63847, 2), (63848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum429 (mem319 Elkies28.K28Z016.datum429 hm0) ⟨63846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum430 (mem319 Elkies28.K28Z016.datum430 hm1) ⟨63847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum431 (mem319 Elkies28.K28Z016.datum431 hm2) ⟨63848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144285

namespace Row144286
local instance : Fact (Nat.Prime 800959) := ⟨Elkies28.K28Z016.datum434.prime⟩
noncomputable def split : SplitData 800959 where
  t0 := Elkies28.K28Z016.datum434.translatedRoot
  t1 := Elkies28.K28Z016.datum435.translatedRoot
  t2 := Elkies28.K28Z016.datum436.translatedRoot
  exponent := Elkies28.K28Z016.datum434.exponent
  root0 := Elkies28.K28Z016.datum434.root
  root1 := Elkies28.K28Z016.datum435.root
  root2 := Elkies28.K28Z016.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63851, by decide⟩ ⟨63852, by decide⟩ ⟨63853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144286) = [(63851, 2), (63852, 2), (63853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum434 (mem319 Elkies28.K28Z016.datum434 hm0) ⟨63851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum435 (mem319 Elkies28.K28Z016.datum435 hm1) ⟨63852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum436 (mem319 Elkies28.K28Z016.datum436 hm2) ⟨63853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144286

namespace Row144287
local instance : Fact (Nat.Prime 800971) := ⟨Elkies28.K28Z016.datum437.prime⟩
noncomputable def split : SplitData 800971 where
  t0 := Elkies28.K28Z016.datum437.translatedRoot
  t1 := Elkies28.K28Z016.datum438.translatedRoot
  t2 := Elkies28.K28Z016.datum439.translatedRoot
  exponent := Elkies28.K28Z016.datum437.exponent
  root0 := Elkies28.K28Z016.datum437.root
  root1 := Elkies28.K28Z016.datum438.root
  root2 := Elkies28.K28Z016.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63854, by decide⟩ ⟨63855, by decide⟩ ⟨63856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144287) = [(63854, 2), (63855, 2), (63856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum437 (mem319 Elkies28.K28Z016.datum437 hm0) ⟨63854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum438 (mem319 Elkies28.K28Z016.datum438 hm1) ⟨63855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum439 (mem319 Elkies28.K28Z016.datum439 hm2) ⟨63856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144287

namespace Row144288
local instance : Fact (Nat.Prime 801001) := ⟨Elkies28.K28Z016.datum443.prime⟩
noncomputable def split : SplitData 801001 where
  t0 := Elkies28.K28Z016.datum443.translatedRoot
  t1 := Elkies28.K28Z016.datum444.translatedRoot
  t2 := Elkies28.K28Z016.datum445.translatedRoot
  exponent := Elkies28.K28Z016.datum443.exponent
  root0 := Elkies28.K28Z016.datum443.root
  root1 := Elkies28.K28Z016.datum444.root
  root2 := Elkies28.K28Z016.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63860, by decide⟩ ⟨63861, by decide⟩ ⟨63862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144288) = [(63860, 2), (63861, 2), (63862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum443 (mem319 Elkies28.K28Z016.datum443 hm0) ⟨63860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum444 (mem319 Elkies28.K28Z016.datum444 hm1) ⟨63861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum445 (mem319 Elkies28.K28Z016.datum445 hm2) ⟨63862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144288

namespace Row144289
local instance : Fact (Nat.Prime 801077) := ⟨Elkies28.K28Z016.datum448.prime⟩
noncomputable def split : SplitData 801077 where
  t0 := Elkies28.K28Z016.datum448.translatedRoot
  t1 := Elkies28.K28Z016.datum449.translatedRoot
  t2 := Elkies28.K28Z016.datum450.translatedRoot
  exponent := Elkies28.K28Z016.datum448.exponent
  root0 := Elkies28.K28Z016.datum448.root
  root1 := Elkies28.K28Z016.datum449.root
  root2 := Elkies28.K28Z016.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63865, by decide⟩ ⟨63866, by decide⟩ ⟨63867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144289) = [(63865, 2), (63866, 2), (63867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum448 (mem319 Elkies28.K28Z016.datum448 hm0) ⟨63865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum449 (mem319 Elkies28.K28Z016.datum449 hm1) ⟨63866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum450 (mem319 Elkies28.K28Z016.datum450 hm2) ⟨63867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144289

namespace Row144290
local instance : Fact (Nat.Prime 801289) := ⟨Elkies28.K28Z016.datum457.prime⟩
noncomputable def split : SplitData 801289 where
  t0 := Elkies28.K28Z016.datum457.translatedRoot
  t1 := Elkies28.K28Z016.datum458.translatedRoot
  t2 := Elkies28.K28Z016.datum459.translatedRoot
  exponent := Elkies28.K28Z016.datum457.exponent
  root0 := Elkies28.K28Z016.datum457.root
  root1 := Elkies28.K28Z016.datum458.root
  root2 := Elkies28.K28Z016.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63874, by decide⟩ ⟨63875, by decide⟩ ⟨63876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144290) = [(63874, 2), (63875, 2), (63876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum457 (mem319 Elkies28.K28Z016.datum457 hm0) ⟨63874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum458 (mem319 Elkies28.K28Z016.datum458 hm1) ⟨63875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum459 (mem319 Elkies28.K28Z016.datum459 hm2) ⟨63876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144290

namespace Row144291
local instance : Fact (Nat.Prime 801301) := ⟨Elkies28.K28Z016.datum461.prime⟩
noncomputable def split : SplitData 801301 where
  t0 := Elkies28.K28Z016.datum461.translatedRoot
  t1 := Elkies28.K28Z016.datum462.translatedRoot
  t2 := Elkies28.K28Z016.datum463.translatedRoot
  exponent := Elkies28.K28Z016.datum461.exponent
  root0 := Elkies28.K28Z016.datum461.root
  root1 := Elkies28.K28Z016.datum462.root
  root2 := Elkies28.K28Z016.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63878, by decide⟩ ⟨63879, by decide⟩ ⟨63880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144291) = [(63878, 2), (63879, 2), (63880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum461 (mem319 Elkies28.K28Z016.datum461 hm0) ⟨63878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum462 (mem319 Elkies28.K28Z016.datum462 hm1) ⟨63879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum463 (mem319 Elkies28.K28Z016.datum463 hm2) ⟨63880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144291

namespace Row144292
local instance : Fact (Nat.Prime 801349) := ⟨Elkies28.K28Z016.datum467.prime⟩
noncomputable def split : SplitData 801349 where
  t0 := Elkies28.K28Z016.datum467.translatedRoot
  t1 := Elkies28.K28Z016.datum468.translatedRoot
  t2 := Elkies28.K28Z016.datum469.translatedRoot
  exponent := Elkies28.K28Z016.datum467.exponent
  root0 := Elkies28.K28Z016.datum467.root
  root1 := Elkies28.K28Z016.datum468.root
  root2 := Elkies28.K28Z016.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63884, by decide⟩ ⟨63885, by decide⟩ ⟨63886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144292) = [(63884, 2), (63885, 2), (63886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum467 (mem319 Elkies28.K28Z016.datum467 hm0) ⟨63884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum468 (mem319 Elkies28.K28Z016.datum468 hm1) ⟨63885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum469 (mem319 Elkies28.K28Z016.datum469 hm2) ⟨63886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144292

namespace Row144293
local instance : Fact (Nat.Prime 802031) := ⟨Elkies28.K28Z016.datum492.prime⟩
noncomputable def split : SplitData 802031 where
  t0 := Elkies28.K28Z016.datum492.translatedRoot
  t1 := Elkies28.K28Z016.datum493.translatedRoot
  t2 := Elkies28.K28Z016.datum494.translatedRoot
  exponent := Elkies28.K28Z016.datum492.exponent
  root0 := Elkies28.K28Z016.datum492.root
  root1 := Elkies28.K28Z016.datum493.root
  root2 := Elkies28.K28Z016.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63909, by decide⟩ ⟨63910, by decide⟩ ⟨63911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144293) = [(63909, 2), (63910, 2), (63911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum492 (mem319 Elkies28.K28Z016.datum492 hm0) ⟨63909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum493 (mem319 Elkies28.K28Z016.datum493 hm1) ⟨63910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum494 (mem319 Elkies28.K28Z016.datum494 hm2) ⟨63911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144293

namespace Row144294
local instance : Fact (Nat.Prime 802037) := ⟨Elkies28.K28Z016.datum495.prime⟩
noncomputable def split : SplitData 802037 where
  t0 := Elkies28.K28Z016.datum495.translatedRoot
  t1 := Elkies28.K28Z016.datum496.translatedRoot
  t2 := Elkies28.K28Z016.datum497.translatedRoot
  exponent := Elkies28.K28Z016.datum495.exponent
  root0 := Elkies28.K28Z016.datum495.root
  root1 := Elkies28.K28Z016.datum496.root
  root2 := Elkies28.K28Z016.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63912, by decide⟩ ⟨63913, by decide⟩ ⟨63914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144294) = [(63912, 2), (63913, 2), (63914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum495 (mem319 Elkies28.K28Z016.datum495 hm0) ⟨63912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum496 (mem319 Elkies28.K28Z016.datum496 hm1) ⟨63913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum497 (mem319 Elkies28.K28Z016.datum497 hm2) ⟨63914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144294

namespace Row144295
local instance : Fact (Nat.Prime 802163) := ⟨Elkies28.K28Z016.datum505.prime⟩
noncomputable def split : SplitData 802163 where
  t0 := Elkies28.K28Z016.datum505.translatedRoot
  t1 := Elkies28.K28Z016.datum506.translatedRoot
  t2 := Elkies28.K28Z016.datum507.translatedRoot
  exponent := Elkies28.K28Z016.datum505.exponent
  root0 := Elkies28.K28Z016.datum505.root
  root1 := Elkies28.K28Z016.datum506.root
  root2 := Elkies28.K28Z016.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63922, by decide⟩ ⟨63923, by decide⟩ ⟨63924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144295) = [(63922, 2), (63923, 2), (63924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum505 (mem319 Elkies28.K28Z016.datum505 hm0) ⟨63922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum506 (mem319 Elkies28.K28Z016.datum506 hm1) ⟨63923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum507 (mem319 Elkies28.K28Z016.datum507 hm2) ⟨63924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144295

namespace Row144296
local instance : Fact (Nat.Prime 802181) := ⟨Elkies28.K28Z016.datum508.prime⟩
noncomputable def split : SplitData 802181 where
  t0 := Elkies28.K28Z016.datum508.translatedRoot
  t1 := Elkies28.K28Z016.datum509.translatedRoot
  t2 := Elkies28.K28Z016.datum510.translatedRoot
  exponent := Elkies28.K28Z016.datum508.exponent
  root0 := Elkies28.K28Z016.datum508.root
  root1 := Elkies28.K28Z016.datum509.root
  root2 := Elkies28.K28Z016.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63925, by decide⟩ ⟨63926, by decide⟩ ⟨63927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144296) = [(63925, 2), (63926, 2), (63927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum508 (mem319 Elkies28.K28Z016.datum508 hm0) ⟨63925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum509 (mem319 Elkies28.K28Z016.datum509 hm1) ⟨63926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum510 (mem319 Elkies28.K28Z016.datum510 hm2) ⟨63927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144296

namespace Row144297
local instance : Fact (Nat.Prime 802499) := ⟨Elkies28.K28Z016.datum519.prime⟩
noncomputable def split : SplitData 802499 where
  t0 := Elkies28.K28Z016.datum519.translatedRoot
  t1 := Elkies28.K28Z016.datum520.translatedRoot
  t2 := Elkies28.K28Z016.datum521.translatedRoot
  exponent := Elkies28.K28Z016.datum519.exponent
  root0 := Elkies28.K28Z016.datum519.root
  root1 := Elkies28.K28Z016.datum520.root
  root2 := Elkies28.K28Z016.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63936, by decide⟩ ⟨63937, by decide⟩ ⟨63938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144297) = [(63936, 2), (63937, 2), (63938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum519 (mem319 Elkies28.K28Z016.datum519 hm0) ⟨63936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum520 (mem319 Elkies28.K28Z016.datum520 hm1) ⟨63937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum521 (mem319 Elkies28.K28Z016.datum521 hm2) ⟨63938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144297

namespace Row144298
local instance : Fact (Nat.Prime 802979) := ⟨Elkies28.K28Z016.datum539.prime⟩
noncomputable def split : SplitData 802979 where
  t0 := Elkies28.K28Z016.datum539.translatedRoot
  t1 := Elkies28.K28Z016.datum540.translatedRoot
  t2 := Elkies28.K28Z016.datum541.translatedRoot
  exponent := Elkies28.K28Z016.datum539.exponent
  root0 := Elkies28.K28Z016.datum539.root
  root1 := Elkies28.K28Z016.datum540.root
  root2 := Elkies28.K28Z016.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63956, by decide⟩ ⟨63957, by decide⟩ ⟨63958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144298) = [(63956, 2), (63957, 2), (63958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum539 (mem319 Elkies28.K28Z016.datum539 hm0) ⟨63956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum540 (mem319 Elkies28.K28Z016.datum540 hm1) ⟨63957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum541 (mem319 Elkies28.K28Z016.datum541 hm2) ⟨63958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144298

namespace Row144299
local instance : Fact (Nat.Prime 803027) := ⟨Elkies28.K28Z016.datum542.prime⟩
noncomputable def split : SplitData 803027 where
  t0 := Elkies28.K28Z016.datum542.translatedRoot
  t1 := Elkies28.K28Z016.datum543.translatedRoot
  t2 := Elkies28.K28Z016.datum544.translatedRoot
  exponent := Elkies28.K28Z016.datum542.exponent
  root0 := Elkies28.K28Z016.datum542.root
  root1 := Elkies28.K28Z016.datum543.root
  root2 := Elkies28.K28Z016.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63959, by decide⟩ ⟨63960, by decide⟩ ⟨63961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144299) = [(63959, 2), (63960, 2), (63961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum542 (mem319 Elkies28.K28Z016.datum542 hm0) ⟨63959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum543 (mem319 Elkies28.K28Z016.datum543 hm1) ⟨63960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum544 (mem319 Elkies28.K28Z016.datum544 hm2) ⟨63961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144299

namespace Row144300
local instance : Fact (Nat.Prime 803119) := ⟨Elkies28.K28Z016.datum548.prime⟩
noncomputable def split : SplitData 803119 where
  t0 := Elkies28.K28Z016.datum548.translatedRoot
  t1 := Elkies28.K28Z016.datum549.translatedRoot
  t2 := Elkies28.K28Z016.datum550.translatedRoot
  exponent := Elkies28.K28Z016.datum548.exponent
  root0 := Elkies28.K28Z016.datum548.root
  root1 := Elkies28.K28Z016.datum549.root
  root2 := Elkies28.K28Z016.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63965, by decide⟩ ⟨63966, by decide⟩ ⟨63967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144300) = [(63965, 2), (63966, 2), (63967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum548 (mem319 Elkies28.K28Z016.datum548 hm0) ⟨63965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum549 (mem319 Elkies28.K28Z016.datum549 hm1) ⟨63966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum550 (mem319 Elkies28.K28Z016.datum550 hm2) ⟨63967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144300

namespace Row144301
local instance : Fact (Nat.Prime 803207) := ⟨Elkies28.K28Z016.datum553.prime⟩
noncomputable def split : SplitData 803207 where
  t0 := Elkies28.K28Z016.datum553.translatedRoot
  t1 := Elkies28.K28Z016.datum554.translatedRoot
  t2 := Elkies28.K28Z016.datum555.translatedRoot
  exponent := Elkies28.K28Z016.datum553.exponent
  root0 := Elkies28.K28Z016.datum553.root
  root1 := Elkies28.K28Z016.datum554.root
  root2 := Elkies28.K28Z016.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63970, by decide⟩ ⟨63971, by decide⟩ ⟨63972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144301) = [(63970, 2), (63971, 2), (63972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum553 (mem319 Elkies28.K28Z016.datum553 hm0) ⟨63970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum554 (mem319 Elkies28.K28Z016.datum554 hm1) ⟨63971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum555 (mem319 Elkies28.K28Z016.datum555 hm2) ⟨63972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144301

namespace Row144302
local instance : Fact (Nat.Prime 803323) := ⟨Elkies28.K28Z016.datum560.prime⟩
noncomputable def split : SplitData 803323 where
  t0 := Elkies28.K28Z016.datum560.translatedRoot
  t1 := Elkies28.K28Z016.datum561.translatedRoot
  t2 := Elkies28.K28Z016.datum562.translatedRoot
  exponent := Elkies28.K28Z016.datum560.exponent
  root0 := Elkies28.K28Z016.datum560.root
  root1 := Elkies28.K28Z016.datum561.root
  root2 := Elkies28.K28Z016.datum562.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63977, by decide⟩ ⟨63978, by decide⟩ ⟨63979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144302) = [(63977, 2), (63978, 2), (63979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum560 (mem319 Elkies28.K28Z016.datum560 hm0) ⟨63977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum561 (mem319 Elkies28.K28Z016.datum561 hm1) ⟨63978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum562 (mem319 Elkies28.K28Z016.datum562 hm2) ⟨63979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144302

namespace Row144303
local instance : Fact (Nat.Prime 803333) := ⟨Elkies28.K28Z016.datum563.prime⟩
noncomputable def split : SplitData 803333 where
  t0 := Elkies28.K28Z016.datum563.translatedRoot
  t1 := Elkies28.K28Z016.datum564.translatedRoot
  t2 := Elkies28.K28Z016.datum565.translatedRoot
  exponent := Elkies28.K28Z016.datum563.exponent
  root0 := Elkies28.K28Z016.datum563.root
  root1 := Elkies28.K28Z016.datum564.root
  root2 := Elkies28.K28Z016.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63980, by decide⟩ ⟨63981, by decide⟩ ⟨63982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144303) = [(63980, 2), (63981, 2), (63982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum563 (mem319 Elkies28.K28Z016.datum563 hm0) ⟨63980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum564 (mem319 Elkies28.K28Z016.datum564 hm1) ⟨63981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum565 (mem319 Elkies28.K28Z016.datum565 hm2) ⟨63982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144303

namespace Row144304
local instance : Fact (Nat.Prime 803449) := ⟨Elkies28.K28Z016.datum572.prime⟩
noncomputable def split : SplitData 803449 where
  t0 := Elkies28.K28Z016.datum572.translatedRoot
  t1 := Elkies28.K28Z016.datum573.translatedRoot
  t2 := Elkies28.K28Z016.datum574.translatedRoot
  exponent := Elkies28.K28Z016.datum572.exponent
  root0 := Elkies28.K28Z016.datum572.root
  root1 := Elkies28.K28Z016.datum573.root
  root2 := Elkies28.K28Z016.datum574.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63989, by decide⟩ ⟨63990, by decide⟩ ⟨63991, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144304) = [(63989, 2), (63990, 2), (63991, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum572 (mem319 Elkies28.K28Z016.datum572 hm0) ⟨63989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum573 (mem319 Elkies28.K28Z016.datum573 hm1) ⟨63990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum574 (mem319 Elkies28.K28Z016.datum574 hm2) ⟨63991, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144304

namespace Row144305
local instance : Fact (Nat.Prime 803519) := ⟨Elkies28.K28Z016.datum579.prime⟩
noncomputable def split : SplitData 803519 where
  t0 := Elkies28.K28Z016.datum579.translatedRoot
  t1 := Elkies28.K28Z016.datum580.translatedRoot
  t2 := Elkies28.K28Z016.datum581.translatedRoot
  exponent := Elkies28.K28Z016.datum579.exponent
  root0 := Elkies28.K28Z016.datum579.root
  root1 := Elkies28.K28Z016.datum580.root
  root2 := Elkies28.K28Z016.datum581.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63996, by decide⟩ ⟨63997, by decide⟩ ⟨63998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144305) = [(63996, 2), (63997, 2), (63998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ Elkies28.K28C319.rawData := by simp [Elkies28.K28C319.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum579 (mem319 Elkies28.K28Z016.datum579 hm0) ⟨63996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum580 (mem319 Elkies28.K28Z016.datum580 hm1) ⟨63997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum581 (mem319 Elkies28.K28Z016.datum581 hm2) ⟨63998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144305

namespace Row144306
local instance : Fact (Nat.Prime 803591) := ⟨Elkies28.K28Z016.datum584.prime⟩
noncomputable def split : SplitData 803591 where
  t0 := Elkies28.K28Z016.datum584.translatedRoot
  t1 := Elkies28.K28Z016.datum585.translatedRoot
  t2 := Elkies28.K28Z016.datum586.translatedRoot
  exponent := Elkies28.K28Z016.datum584.exponent
  root0 := Elkies28.K28Z016.datum584.root
  root1 := Elkies28.K28Z016.datum585.root
  root2 := Elkies28.K28Z016.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64001, by decide⟩ ⟨64002, by decide⟩ ⟨64003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144306) = [(64001, 2), (64002, 2), (64003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum584 (mem320 Elkies28.K28Z016.datum584 hm0) ⟨64001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum585 (mem320 Elkies28.K28Z016.datum585 hm1) ⟨64002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum586 (mem320 Elkies28.K28Z016.datum586 hm2) ⟨64003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144306

namespace Row144307
local instance : Fact (Nat.Prime 803611) := ⟨Elkies28.K28Z016.datum587.prime⟩
noncomputable def split : SplitData 803611 where
  t0 := Elkies28.K28Z016.datum587.translatedRoot
  t1 := Elkies28.K28Z016.datum588.translatedRoot
  t2 := Elkies28.K28Z016.datum589.translatedRoot
  exponent := Elkies28.K28Z016.datum587.exponent
  root0 := Elkies28.K28Z016.datum587.root
  root1 := Elkies28.K28Z016.datum588.root
  root2 := Elkies28.K28Z016.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64004, by decide⟩ ⟨64005, by decide⟩ ⟨64006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144307) = [(64004, 2), (64005, 2), (64006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum587 (mem320 Elkies28.K28Z016.datum587 hm0) ⟨64004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum588 (mem320 Elkies28.K28Z016.datum588 hm1) ⟨64005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum589 (mem320 Elkies28.K28Z016.datum589 hm2) ⟨64006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144307

namespace Row144308
local instance : Fact (Nat.Prime 803623) := ⟨Elkies28.K28Z016.datum590.prime⟩
noncomputable def split : SplitData 803623 where
  t0 := Elkies28.K28Z016.datum590.translatedRoot
  t1 := Elkies28.K28Z016.datum591.translatedRoot
  t2 := Elkies28.K28Z016.datum592.translatedRoot
  exponent := Elkies28.K28Z016.datum590.exponent
  root0 := Elkies28.K28Z016.datum590.root
  root1 := Elkies28.K28Z016.datum591.root
  root2 := Elkies28.K28Z016.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64007, by decide⟩ ⟨64008, by decide⟩ ⟨64009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144308) = [(64007, 2), (64008, 2), (64009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum590 (mem320 Elkies28.K28Z016.datum590 hm0) ⟨64007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum591 (mem320 Elkies28.K28Z016.datum591 hm1) ⟨64008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum592 (mem320 Elkies28.K28Z016.datum592 hm2) ⟨64009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144308

namespace Row144309
local instance : Fact (Nat.Prime 803651) := ⟨Elkies28.K28Z016.datum594.prime⟩
noncomputable def split : SplitData 803651 where
  t0 := Elkies28.K28Z016.datum594.translatedRoot
  t1 := Elkies28.K28Z016.datum595.translatedRoot
  t2 := Elkies28.K28Z016.datum596.translatedRoot
  exponent := Elkies28.K28Z016.datum594.exponent
  root0 := Elkies28.K28Z016.datum594.root
  root1 := Elkies28.K28Z016.datum595.root
  root2 := Elkies28.K28Z016.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64011, by decide⟩ ⟨64012, by decide⟩ ⟨64013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144309) = [(64011, 2), (64012, 2), (64013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum594 (mem320 Elkies28.K28Z016.datum594 hm0) ⟨64011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum595 (mem320 Elkies28.K28Z016.datum595 hm1) ⟨64012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum596 (mem320 Elkies28.K28Z016.datum596 hm2) ⟨64013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144309

namespace Row144310
local instance : Fact (Nat.Prime 803729) := ⟨Elkies28.K28Z016.datum601.prime⟩
noncomputable def split : SplitData 803729 where
  t0 := Elkies28.K28Z016.datum601.translatedRoot
  t1 := Elkies28.K28Z016.datum602.translatedRoot
  t2 := Elkies28.K28Z016.datum603.translatedRoot
  exponent := Elkies28.K28Z016.datum601.exponent
  root0 := Elkies28.K28Z016.datum601.root
  root1 := Elkies28.K28Z016.datum602.root
  root2 := Elkies28.K28Z016.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64018, by decide⟩ ⟨64019, by decide⟩ ⟨64020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144310) = [(64018, 2), (64019, 2), (64020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum601 (mem320 Elkies28.K28Z016.datum601 hm0) ⟨64018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum602 (mem320 Elkies28.K28Z016.datum602 hm1) ⟨64019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum603 (mem320 Elkies28.K28Z016.datum603 hm2) ⟨64020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144310

namespace Row144311
local instance : Fact (Nat.Prime 803977) := ⟨Elkies28.K28Z016.datum610.prime⟩
noncomputable def split : SplitData 803977 where
  t0 := Elkies28.K28Z016.datum610.translatedRoot
  t1 := Elkies28.K28Z016.datum611.translatedRoot
  t2 := Elkies28.K28Z016.datum612.translatedRoot
  exponent := Elkies28.K28Z016.datum610.exponent
  root0 := Elkies28.K28Z016.datum610.root
  root1 := Elkies28.K28Z016.datum611.root
  root2 := Elkies28.K28Z016.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64027, by decide⟩ ⟨64028, by decide⟩ ⟨64029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144311) = [(64027, 2), (64028, 2), (64029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum610 (mem320 Elkies28.K28Z016.datum610 hm0) ⟨64027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum611 (mem320 Elkies28.K28Z016.datum611 hm1) ⟨64028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum612 (mem320 Elkies28.K28Z016.datum612 hm2) ⟨64029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144311

namespace Row144312
local instance : Fact (Nat.Prime 804017) := ⟨Elkies28.K28Z016.datum615.prime⟩
noncomputable def split : SplitData 804017 where
  t0 := Elkies28.K28Z016.datum615.translatedRoot
  t1 := Elkies28.K28Z016.datum616.translatedRoot
  t2 := Elkies28.K28Z016.datum617.translatedRoot
  exponent := Elkies28.K28Z016.datum615.exponent
  root0 := Elkies28.K28Z016.datum615.root
  root1 := Elkies28.K28Z016.datum616.root
  root2 := Elkies28.K28Z016.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64032, by decide⟩ ⟨64033, by decide⟩ ⟨64034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144312) = [(64032, 2), (64033, 2), (64034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum615 (mem320 Elkies28.K28Z016.datum615 hm0) ⟨64032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum616 (mem320 Elkies28.K28Z016.datum616 hm1) ⟨64033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum617 (mem320 Elkies28.K28Z016.datum617 hm2) ⟨64034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144312

namespace Row144313
local instance : Fact (Nat.Prime 804077) := ⟨Elkies28.K28Z016.datum620.prime⟩
noncomputable def split : SplitData 804077 where
  t0 := Elkies28.K28Z016.datum620.translatedRoot
  t1 := Elkies28.K28Z016.datum621.translatedRoot
  t2 := Elkies28.K28Z016.datum622.translatedRoot
  exponent := Elkies28.K28Z016.datum620.exponent
  root0 := Elkies28.K28Z016.datum620.root
  root1 := Elkies28.K28Z016.datum621.root
  root2 := Elkies28.K28Z016.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64037, by decide⟩ ⟨64038, by decide⟩ ⟨64039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144313) = [(64037, 2), (64038, 2), (64039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum620 (mem320 Elkies28.K28Z016.datum620 hm0) ⟨64037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum621 (mem320 Elkies28.K28Z016.datum621 hm1) ⟨64038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum622 (mem320 Elkies28.K28Z016.datum622 hm2) ⟨64039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144313

namespace Row144314
local instance : Fact (Nat.Prime 804091) := ⟨Elkies28.K28Z016.datum623.prime⟩
noncomputable def split : SplitData 804091 where
  t0 := Elkies28.K28Z016.datum623.translatedRoot
  t1 := Elkies28.K28Z016.datum624.translatedRoot
  t2 := Elkies28.K28Z016.datum625.translatedRoot
  exponent := Elkies28.K28Z016.datum623.exponent
  root0 := Elkies28.K28Z016.datum623.root
  root1 := Elkies28.K28Z016.datum624.root
  root2 := Elkies28.K28Z016.datum625.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64040, by decide⟩ ⟨64041, by decide⟩ ⟨64042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144314) = [(64040, 2), (64041, 2), (64042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum623 (mem320 Elkies28.K28Z016.datum623 hm0) ⟨64040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum624 (mem320 Elkies28.K28Z016.datum624 hm1) ⟨64041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum625 (mem320 Elkies28.K28Z016.datum625 hm2) ⟨64042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144314

namespace Row144315
local instance : Fact (Nat.Prime 804367) := ⟨Elkies28.K28Z016.datum636.prime⟩
noncomputable def split : SplitData 804367 where
  t0 := Elkies28.K28Z016.datum636.translatedRoot
  t1 := Elkies28.K28Z016.datum637.translatedRoot
  t2 := Elkies28.K28Z016.datum638.translatedRoot
  exponent := Elkies28.K28Z016.datum636.exponent
  root0 := Elkies28.K28Z016.datum636.root
  root1 := Elkies28.K28Z016.datum637.root
  root2 := Elkies28.K28Z016.datum638.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64053, by decide⟩ ⟨64054, by decide⟩ ⟨64055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144315) = [(64053, 2), (64054, 2), (64055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum636 (mem320 Elkies28.K28Z016.datum636 hm0) ⟨64053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum637 (mem320 Elkies28.K28Z016.datum637 hm1) ⟨64054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum638 (mem320 Elkies28.K28Z016.datum638 hm2) ⟨64055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144315

namespace Row144316
local instance : Fact (Nat.Prime 804443) := ⟨Elkies28.K28Z016.datum642.prime⟩
noncomputable def split : SplitData 804443 where
  t0 := Elkies28.K28Z016.datum642.translatedRoot
  t1 := Elkies28.K28Z016.datum643.translatedRoot
  t2 := Elkies28.K28Z016.datum644.translatedRoot
  exponent := Elkies28.K28Z016.datum642.exponent
  root0 := Elkies28.K28Z016.datum642.root
  root1 := Elkies28.K28Z016.datum643.root
  root2 := Elkies28.K28Z016.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64059, by decide⟩ ⟨64060, by decide⟩ ⟨64061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144316) = [(64059, 2), (64060, 2), (64061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum642 (mem320 Elkies28.K28Z016.datum642 hm0) ⟨64059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum643 (mem320 Elkies28.K28Z016.datum643 hm1) ⟨64060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum644 (mem320 Elkies28.K28Z016.datum644 hm2) ⟨64061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144316

namespace Row144317
local instance : Fact (Nat.Prime 804449) := ⟨Elkies28.K28Z016.datum645.prime⟩
noncomputable def split : SplitData 804449 where
  t0 := Elkies28.K28Z016.datum645.translatedRoot
  t1 := Elkies28.K28Z016.datum646.translatedRoot
  t2 := Elkies28.K28Z016.datum647.translatedRoot
  exponent := Elkies28.K28Z016.datum645.exponent
  root0 := Elkies28.K28Z016.datum645.root
  root1 := Elkies28.K28Z016.datum646.root
  root2 := Elkies28.K28Z016.datum647.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64062, by decide⟩ ⟨64063, by decide⟩ ⟨64064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144317) = [(64062, 2), (64063, 2), (64064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum645 (mem320 Elkies28.K28Z016.datum645 hm0) ⟨64062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum646 (mem320 Elkies28.K28Z016.datum646 hm1) ⟨64063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum647 (mem320 Elkies28.K28Z016.datum647 hm2) ⟨64064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144317

namespace Row144318
local instance : Fact (Nat.Prime 804497) := ⟨Elkies28.K28Z016.datum648.prime⟩
noncomputable def split : SplitData 804497 where
  t0 := Elkies28.K28Z016.datum648.translatedRoot
  t1 := Elkies28.K28Z016.datum649.translatedRoot
  t2 := Elkies28.K28Z016.datum650.translatedRoot
  exponent := Elkies28.K28Z016.datum648.exponent
  root0 := Elkies28.K28Z016.datum648.root
  root1 := Elkies28.K28Z016.datum649.root
  root2 := Elkies28.K28Z016.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64065, by decide⟩ ⟨64066, by decide⟩ ⟨64067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144318) = [(64065, 2), (64066, 2), (64067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum648 (mem320 Elkies28.K28Z016.datum648 hm0) ⟨64065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum649 (mem320 Elkies28.K28Z016.datum649 hm1) ⟨64066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum650 (mem320 Elkies28.K28Z016.datum650 hm2) ⟨64067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144318

namespace Row144319
local instance : Fact (Nat.Prime 804523) := ⟨Elkies28.K28Z016.datum653.prime⟩
noncomputable def split : SplitData 804523 where
  t0 := Elkies28.K28Z016.datum653.translatedRoot
  t1 := Elkies28.K28Z016.datum654.translatedRoot
  t2 := Elkies28.K28Z016.datum655.translatedRoot
  exponent := Elkies28.K28Z016.datum653.exponent
  root0 := Elkies28.K28Z016.datum653.root
  root1 := Elkies28.K28Z016.datum654.root
  root2 := Elkies28.K28Z016.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64070, by decide⟩ ⟨64071, by decide⟩ ⟨64072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144319) = [(64070, 2), (64071, 2), (64072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum653 (mem320 Elkies28.K28Z016.datum653 hm0) ⟨64070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum654 (mem320 Elkies28.K28Z016.datum654 hm1) ⟨64071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum655 (mem320 Elkies28.K28Z016.datum655 hm2) ⟨64072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144319

namespace Row144320
local instance : Fact (Nat.Prime 804553) := ⟨Elkies28.K28Z016.datum657.prime⟩
noncomputable def split : SplitData 804553 where
  t0 := Elkies28.K28Z016.datum657.translatedRoot
  t1 := Elkies28.K28Z016.datum658.translatedRoot
  t2 := Elkies28.K28Z016.datum659.translatedRoot
  exponent := Elkies28.K28Z016.datum657.exponent
  root0 := Elkies28.K28Z016.datum657.root
  root1 := Elkies28.K28Z016.datum658.root
  root2 := Elkies28.K28Z016.datum659.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64074, by decide⟩ ⟨64075, by decide⟩ ⟨64076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144320) = [(64074, 2), (64075, 2), (64076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum657 (mem320 Elkies28.K28Z016.datum657 hm0) ⟨64074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum658 (mem320 Elkies28.K28Z016.datum658 hm1) ⟨64075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum659 (mem320 Elkies28.K28Z016.datum659 hm2) ⟨64076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144320

namespace Row144321
local instance : Fact (Nat.Prime 804581) := ⟨Elkies28.K28Z016.datum661.prime⟩
noncomputable def split : SplitData 804581 where
  t0 := Elkies28.K28Z016.datum661.translatedRoot
  t1 := Elkies28.K28Z016.datum662.translatedRoot
  t2 := Elkies28.K28Z016.datum663.translatedRoot
  exponent := Elkies28.K28Z016.datum661.exponent
  root0 := Elkies28.K28Z016.datum661.root
  root1 := Elkies28.K28Z016.datum662.root
  root2 := Elkies28.K28Z016.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64078, by decide⟩ ⟨64079, by decide⟩ ⟨64080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144321) = [(64078, 2), (64079, 2), (64080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum661 (mem320 Elkies28.K28Z016.datum661 hm0) ⟨64078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum662 (mem320 Elkies28.K28Z016.datum662 hm1) ⟨64079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum663 (mem320 Elkies28.K28Z016.datum663 hm2) ⟨64080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144321

namespace Row144322
local instance : Fact (Nat.Prime 804613) := ⟨Elkies28.K28Z016.datum665.prime⟩
noncomputable def split : SplitData 804613 where
  t0 := Elkies28.K28Z016.datum665.translatedRoot
  t1 := Elkies28.K28Z016.datum666.translatedRoot
  t2 := Elkies28.K28Z016.datum667.translatedRoot
  exponent := Elkies28.K28Z016.datum665.exponent
  root0 := Elkies28.K28Z016.datum665.root
  root1 := Elkies28.K28Z016.datum666.root
  root2 := Elkies28.K28Z016.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64082, by decide⟩ ⟨64083, by decide⟩ ⟨64084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144322) = [(64082, 2), (64083, 2), (64084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum665 (mem320 Elkies28.K28Z016.datum665 hm0) ⟨64082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum666 (mem320 Elkies28.K28Z016.datum666 hm1) ⟨64083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum667 (mem320 Elkies28.K28Z016.datum667 hm2) ⟨64084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144322

namespace Row144323
local instance : Fact (Nat.Prime 804703) := ⟨Elkies28.K28Z016.datum671.prime⟩
noncomputable def split : SplitData 804703 where
  t0 := Elkies28.K28Z016.datum671.translatedRoot
  t1 := Elkies28.K28Z016.datum672.translatedRoot
  t2 := Elkies28.K28Z016.datum673.translatedRoot
  exponent := Elkies28.K28Z016.datum671.exponent
  root0 := Elkies28.K28Z016.datum671.root
  root1 := Elkies28.K28Z016.datum672.root
  root2 := Elkies28.K28Z016.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64088, by decide⟩ ⟨64089, by decide⟩ ⟨64090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144323) = [(64088, 2), (64089, 2), (64090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum671 (mem320 Elkies28.K28Z016.datum671 hm0) ⟨64088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum672 (mem320 Elkies28.K28Z016.datum672 hm1) ⟨64089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum673 (mem320 Elkies28.K28Z016.datum673 hm2) ⟨64090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144323

namespace Row144324
local instance : Fact (Nat.Prime 804743) := ⟨Elkies28.K28Z016.datum675.prime⟩
noncomputable def split : SplitData 804743 where
  t0 := Elkies28.K28Z016.datum675.translatedRoot
  t1 := Elkies28.K28Z016.datum676.translatedRoot
  t2 := Elkies28.K28Z016.datum677.translatedRoot
  exponent := Elkies28.K28Z016.datum675.exponent
  root0 := Elkies28.K28Z016.datum675.root
  root1 := Elkies28.K28Z016.datum676.root
  root2 := Elkies28.K28Z016.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64092, by decide⟩ ⟨64093, by decide⟩ ⟨64094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144324) = [(64092, 2), (64093, 2), (64094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum675 (mem320 Elkies28.K28Z016.datum675 hm0) ⟨64092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum676 (mem320 Elkies28.K28Z016.datum676 hm1) ⟨64093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum677 (mem320 Elkies28.K28Z016.datum677 hm2) ⟨64094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144324

namespace Row144325
local instance : Fact (Nat.Prime 804943) := ⟨Elkies28.K28Z016.datum688.prime⟩
noncomputable def split : SplitData 804943 where
  t0 := Elkies28.K28Z016.datum688.translatedRoot
  t1 := Elkies28.K28Z016.datum689.translatedRoot
  t2 := Elkies28.K28Z016.datum690.translatedRoot
  exponent := Elkies28.K28Z016.datum688.exponent
  root0 := Elkies28.K28Z016.datum688.root
  root1 := Elkies28.K28Z016.datum689.root
  root2 := Elkies28.K28Z016.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64105, by decide⟩ ⟨64106, by decide⟩ ⟨64107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144325) = [(64105, 2), (64106, 2), (64107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum688 (mem320 Elkies28.K28Z016.datum688 hm0) ⟨64105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum689 (mem320 Elkies28.K28Z016.datum689 hm1) ⟨64106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum690 (mem320 Elkies28.K28Z016.datum690 hm2) ⟨64107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144325

namespace Row144326
local instance : Fact (Nat.Prime 804983) := ⟨Elkies28.K28Z016.datum691.prime⟩
noncomputable def split : SplitData 804983 where
  t0 := Elkies28.K28Z016.datum691.translatedRoot
  t1 := Elkies28.K28Z016.datum692.translatedRoot
  t2 := Elkies28.K28Z016.datum693.translatedRoot
  exponent := Elkies28.K28Z016.datum691.exponent
  root0 := Elkies28.K28Z016.datum691.root
  root1 := Elkies28.K28Z016.datum692.root
  root2 := Elkies28.K28Z016.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64108, by decide⟩ ⟨64109, by decide⟩ ⟨64110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144326) = [(64108, 2), (64109, 2), (64110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum691 (mem320 Elkies28.K28Z016.datum691 hm0) ⟨64108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum692 (mem320 Elkies28.K28Z016.datum692 hm1) ⟨64109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum693 (mem320 Elkies28.K28Z016.datum693 hm2) ⟨64110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144326

namespace Row144327
local instance : Fact (Nat.Prime 804997) := ⟨Elkies28.K28Z016.datum695.prime⟩
noncomputable def split : SplitData 804997 where
  t0 := Elkies28.K28Z016.datum695.translatedRoot
  t1 := Elkies28.K28Z016.datum696.translatedRoot
  t2 := Elkies28.K28Z016.datum697.translatedRoot
  exponent := Elkies28.K28Z016.datum695.exponent
  root0 := Elkies28.K28Z016.datum695.root
  root1 := Elkies28.K28Z016.datum696.root
  root2 := Elkies28.K28Z016.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64112, by decide⟩ ⟨64113, by decide⟩ ⟨64114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144327) = [(64112, 2), (64113, 2), (64114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum695 (mem320 Elkies28.K28Z016.datum695 hm0) ⟨64112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum696 (mem320 Elkies28.K28Z016.datum696 hm1) ⟨64113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum697 (mem320 Elkies28.K28Z016.datum697 hm2) ⟨64114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144327

namespace Row144328
local instance : Fact (Nat.Prime 805019) := ⟨Elkies28.K28Z016.datum698.prime⟩
noncomputable def split : SplitData 805019 where
  t0 := Elkies28.K28Z016.datum698.translatedRoot
  t1 := Elkies28.K28Z016.datum699.translatedRoot
  t2 := Elkies28.K28Z016.datum700.translatedRoot
  exponent := Elkies28.K28Z016.datum698.exponent
  root0 := Elkies28.K28Z016.datum698.root
  root1 := Elkies28.K28Z016.datum699.root
  root2 := Elkies28.K28Z016.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64115, by decide⟩ ⟨64116, by decide⟩ ⟨64117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144328) = [(64115, 2), (64116, 2), (64117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum698 (mem320 Elkies28.K28Z016.datum698 hm0) ⟨64115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum699 (mem320 Elkies28.K28Z016.datum699 hm1) ⟨64116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum700 (mem320 Elkies28.K28Z016.datum700 hm2) ⟨64117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144328

namespace Row144329
local instance : Fact (Nat.Prime 805027) := ⟨Elkies28.K28Z016.datum701.prime⟩
noncomputable def split : SplitData 805027 where
  t0 := Elkies28.K28Z016.datum701.translatedRoot
  t1 := Elkies28.K28Z016.datum702.translatedRoot
  t2 := Elkies28.K28Z016.datum703.translatedRoot
  exponent := Elkies28.K28Z016.datum701.exponent
  root0 := Elkies28.K28Z016.datum701.root
  root1 := Elkies28.K28Z016.datum702.root
  root2 := Elkies28.K28Z016.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64118, by decide⟩ ⟨64119, by decide⟩ ⟨64120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144329) = [(64118, 2), (64119, 2), (64120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum701 (mem320 Elkies28.K28Z016.datum701 hm0) ⟨64118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum702 (mem320 Elkies28.K28Z016.datum702 hm1) ⟨64119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum703 (mem320 Elkies28.K28Z016.datum703 hm2) ⟨64120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144329

namespace Row144330
local instance : Fact (Nat.Prime 805033) := ⟨Elkies28.K28Z016.datum704.prime⟩
noncomputable def split : SplitData 805033 where
  t0 := Elkies28.K28Z016.datum704.translatedRoot
  t1 := Elkies28.K28Z016.datum705.translatedRoot
  t2 := Elkies28.K28Z016.datum706.translatedRoot
  exponent := Elkies28.K28Z016.datum704.exponent
  root0 := Elkies28.K28Z016.datum704.root
  root1 := Elkies28.K28Z016.datum705.root
  root2 := Elkies28.K28Z016.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64121, by decide⟩ ⟨64122, by decide⟩ ⟨64123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144330) = [(64121, 2), (64122, 2), (64123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum704 (mem320 Elkies28.K28Z016.datum704 hm0) ⟨64121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum705 (mem320 Elkies28.K28Z016.datum705 hm1) ⟨64122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum706 (mem320 Elkies28.K28Z016.datum706 hm2) ⟨64123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144330

namespace Row144331
local instance : Fact (Nat.Prime 805109) := ⟨Elkies28.K28Z016.datum712.prime⟩
noncomputable def split : SplitData 805109 where
  t0 := Elkies28.K28Z016.datum712.translatedRoot
  t1 := Elkies28.K28Z016.datum713.translatedRoot
  t2 := Elkies28.K28Z016.datum714.translatedRoot
  exponent := Elkies28.K28Z016.datum712.exponent
  root0 := Elkies28.K28Z016.datum712.root
  root1 := Elkies28.K28Z016.datum713.root
  root2 := Elkies28.K28Z016.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64129, by decide⟩ ⟨64130, by decide⟩ ⟨64131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144331) = [(64129, 2), (64130, 2), (64131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum712 (mem320 Elkies28.K28Z016.datum712 hm0) ⟨64129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum713 (mem320 Elkies28.K28Z016.datum713 hm1) ⟨64130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum714 (mem320 Elkies28.K28Z016.datum714 hm2) ⟨64131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144331

namespace Row144332
local instance : Fact (Nat.Prime 805177) := ⟨Elkies28.K28Z016.datum718.prime⟩
noncomputable def split : SplitData 805177 where
  t0 := Elkies28.K28Z016.datum718.translatedRoot
  t1 := Elkies28.K28Z016.datum719.translatedRoot
  t2 := Elkies28.K28Z016.datum720.translatedRoot
  exponent := Elkies28.K28Z016.datum718.exponent
  root0 := Elkies28.K28Z016.datum718.root
  root1 := Elkies28.K28Z016.datum719.root
  root2 := Elkies28.K28Z016.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64135, by decide⟩ ⟨64136, by decide⟩ ⟨64137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144332) = [(64135, 2), (64136, 2), (64137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum718 (mem320 Elkies28.K28Z016.datum718 hm0) ⟨64135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum719 (mem320 Elkies28.K28Z016.datum719 hm1) ⟨64136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum720 (mem320 Elkies28.K28Z016.datum720 hm2) ⟨64137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144332

namespace Row144333
local instance : Fact (Nat.Prime 805241) := ⟨Elkies28.K28Z016.datum722.prime⟩
noncomputable def split : SplitData 805241 where
  t0 := Elkies28.K28Z016.datum722.translatedRoot
  t1 := Elkies28.K28Z016.datum723.translatedRoot
  t2 := Elkies28.K28Z016.datum724.translatedRoot
  exponent := Elkies28.K28Z016.datum722.exponent
  root0 := Elkies28.K28Z016.datum722.root
  root1 := Elkies28.K28Z016.datum723.root
  root2 := Elkies28.K28Z016.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64139, by decide⟩ ⟨64140, by decide⟩ ⟨64141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144333) = [(64139, 2), (64140, 2), (64141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum722 (mem320 Elkies28.K28Z016.datum722 hm0) ⟨64139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum723 (mem320 Elkies28.K28Z016.datum723 hm1) ⟨64140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum724 (mem320 Elkies28.K28Z016.datum724 hm2) ⟨64141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144333

namespace Row144334
local instance : Fact (Nat.Prime 805249) := ⟨Elkies28.K28Z016.datum725.prime⟩
noncomputable def split : SplitData 805249 where
  t0 := Elkies28.K28Z016.datum725.translatedRoot
  t1 := Elkies28.K28Z016.datum726.translatedRoot
  t2 := Elkies28.K28Z016.datum727.translatedRoot
  exponent := Elkies28.K28Z016.datum725.exponent
  root0 := Elkies28.K28Z016.datum725.root
  root1 := Elkies28.K28Z016.datum726.root
  root2 := Elkies28.K28Z016.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64142, by decide⟩ ⟨64143, by decide⟩ ⟨64144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144334) = [(64142, 2), (64143, 2), (64144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum725 (mem320 Elkies28.K28Z016.datum725 hm0) ⟨64142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum726 (mem320 Elkies28.K28Z016.datum726 hm1) ⟨64143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum727 (mem320 Elkies28.K28Z016.datum727 hm2) ⟨64144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144334

namespace Row144335
local instance : Fact (Nat.Prime 805403) := ⟨Elkies28.K28Z016.datum736.prime⟩
noncomputable def split : SplitData 805403 where
  t0 := Elkies28.K28Z016.datum736.translatedRoot
  t1 := Elkies28.K28Z016.datum737.translatedRoot
  t2 := Elkies28.K28Z016.datum738.translatedRoot
  exponent := Elkies28.K28Z016.datum736.exponent
  root0 := Elkies28.K28Z016.datum736.root
  root1 := Elkies28.K28Z016.datum737.root
  root2 := Elkies28.K28Z016.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64153, by decide⟩ ⟨64154, by decide⟩ ⟨64155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144335) = [(64153, 2), (64154, 2), (64155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum736 (mem320 Elkies28.K28Z016.datum736 hm0) ⟨64153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum737 (mem320 Elkies28.K28Z016.datum737 hm1) ⟨64154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum738 (mem320 Elkies28.K28Z016.datum738 hm2) ⟨64155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144335

namespace Row144336
local instance : Fact (Nat.Prime 805499) := ⟨Elkies28.K28Z016.datum740.prime⟩
noncomputable def split : SplitData 805499 where
  t0 := Elkies28.K28Z016.datum740.translatedRoot
  t1 := Elkies28.K28Z016.datum741.translatedRoot
  t2 := Elkies28.K28Z016.datum742.translatedRoot
  exponent := Elkies28.K28Z016.datum740.exponent
  root0 := Elkies28.K28Z016.datum740.root
  root1 := Elkies28.K28Z016.datum741.root
  root2 := Elkies28.K28Z016.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64157, by decide⟩ ⟨64158, by decide⟩ ⟨64159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144336) = [(64157, 2), (64158, 2), (64159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum740 (mem320 Elkies28.K28Z016.datum740 hm0) ⟨64157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum741 (mem320 Elkies28.K28Z016.datum741 hm1) ⟨64158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum742 (mem320 Elkies28.K28Z016.datum742 hm2) ⟨64159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144336

namespace Row144337
local instance : Fact (Nat.Prime 805573) := ⟨Elkies28.K28Z016.datum746.prime⟩
noncomputable def split : SplitData 805573 where
  t0 := Elkies28.K28Z016.datum746.translatedRoot
  t1 := Elkies28.K28Z016.datum747.translatedRoot
  t2 := Elkies28.K28Z016.datum748.translatedRoot
  exponent := Elkies28.K28Z016.datum746.exponent
  root0 := Elkies28.K28Z016.datum746.root
  root1 := Elkies28.K28Z016.datum747.root
  root2 := Elkies28.K28Z016.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64163, by decide⟩ ⟨64164, by decide⟩ ⟨64165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144337) = [(64163, 2), (64164, 2), (64165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum746 (mem320 Elkies28.K28Z016.datum746 hm0) ⟨64163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum747 (mem320 Elkies28.K28Z016.datum747 hm1) ⟨64164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum748 (mem320 Elkies28.K28Z016.datum748 hm2) ⟨64165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144337

namespace Row144338
local instance : Fact (Nat.Prime 805687) := ⟨Elkies28.K28Z016.datum752.prime⟩
noncomputable def split : SplitData 805687 where
  t0 := Elkies28.K28Z016.datum752.translatedRoot
  t1 := Elkies28.K28Z016.datum753.translatedRoot
  t2 := Elkies28.K28Z016.datum754.translatedRoot
  exponent := Elkies28.K28Z016.datum752.exponent
  root0 := Elkies28.K28Z016.datum752.root
  root1 := Elkies28.K28Z016.datum753.root
  root2 := Elkies28.K28Z016.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64169, by decide⟩ ⟨64170, by decide⟩ ⟨64171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144338) = [(64169, 2), (64170, 2), (64171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum752 (mem320 Elkies28.K28Z016.datum752 hm0) ⟨64169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum753 (mem320 Elkies28.K28Z016.datum753 hm1) ⟨64170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum754 (mem320 Elkies28.K28Z016.datum754 hm2) ⟨64171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144338

namespace Row144339
local instance : Fact (Nat.Prime 805799) := ⟨Elkies28.K28Z016.datum760.prime⟩
noncomputable def split : SplitData 805799 where
  t0 := Elkies28.K28Z016.datum760.translatedRoot
  t1 := Elkies28.K28Z016.datum761.translatedRoot
  t2 := Elkies28.K28Z016.datum762.translatedRoot
  exponent := Elkies28.K28Z016.datum760.exponent
  root0 := Elkies28.K28Z016.datum760.root
  root1 := Elkies28.K28Z016.datum761.root
  root2 := Elkies28.K28Z016.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64177, by decide⟩ ⟨64178, by decide⟩ ⟨64179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144339) = [(64177, 2), (64178, 2), (64179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum760 (mem320 Elkies28.K28Z016.datum760 hm0) ⟨64177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum761 (mem320 Elkies28.K28Z016.datum761 hm1) ⟨64178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum762 (mem320 Elkies28.K28Z016.datum762 hm2) ⟨64179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144339

namespace Row144340
local instance : Fact (Nat.Prime 805877) := ⟨Elkies28.K28Z016.datum768.prime⟩
noncomputable def split : SplitData 805877 where
  t0 := Elkies28.K28Z016.datum768.translatedRoot
  t1 := Elkies28.K28Z016.datum769.translatedRoot
  t2 := Elkies28.K28Z016.datum770.translatedRoot
  exponent := Elkies28.K28Z016.datum768.exponent
  root0 := Elkies28.K28Z016.datum768.root
  root1 := Elkies28.K28Z016.datum769.root
  root2 := Elkies28.K28Z016.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64185, by decide⟩ ⟨64186, by decide⟩ ⟨64187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144340) = [(64185, 2), (64186, 2), (64187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum768 (mem320 Elkies28.K28Z016.datum768 hm0) ⟨64185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum769 (mem320 Elkies28.K28Z016.datum769 hm1) ⟨64186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum770 (mem320 Elkies28.K28Z016.datum770 hm2) ⟨64187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144340

namespace Row144341
local instance : Fact (Nat.Prime 805967) := ⟨Elkies28.K28Z016.datum773.prime⟩
noncomputable def split : SplitData 805967 where
  t0 := Elkies28.K28Z016.datum773.translatedRoot
  t1 := Elkies28.K28Z016.datum774.translatedRoot
  t2 := Elkies28.K28Z016.datum775.translatedRoot
  exponent := Elkies28.K28Z016.datum773.exponent
  root0 := Elkies28.K28Z016.datum773.root
  root1 := Elkies28.K28Z016.datum774.root
  root2 := Elkies28.K28Z016.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64190, by decide⟩ ⟨64191, by decide⟩ ⟨64192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144341) = [(64190, 2), (64191, 2), (64192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum773 (mem320 Elkies28.K28Z016.datum773 hm0) ⟨64190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum774 (mem320 Elkies28.K28Z016.datum774 hm1) ⟨64191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum775 (mem320 Elkies28.K28Z016.datum775 hm2) ⟨64192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144341

namespace Row144342
local instance : Fact (Nat.Prime 806023) := ⟨Elkies28.K28Z016.datum778.prime⟩
noncomputable def split : SplitData 806023 where
  t0 := Elkies28.K28Z016.datum778.translatedRoot
  t1 := Elkies28.K28Z016.datum779.translatedRoot
  t2 := Elkies28.K28Z016.datum780.translatedRoot
  exponent := Elkies28.K28Z016.datum778.exponent
  root0 := Elkies28.K28Z016.datum778.root
  root1 := Elkies28.K28Z016.datum779.root
  root2 := Elkies28.K28Z016.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64195, by decide⟩ ⟨64196, by decide⟩ ⟨64197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144342) = [(64195, 2), (64196, 2), (64197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum778 (mem320 Elkies28.K28Z016.datum778 hm0) ⟨64195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum779 (mem320 Elkies28.K28Z016.datum779 hm1) ⟨64196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum780 (mem320 Elkies28.K28Z016.datum780 hm2) ⟨64197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144342

namespace Row144343
local instance : Fact (Nat.Prime 806027) := ⟨Elkies28.K28Z016.datum781.prime⟩
noncomputable def split : SplitData 806027 where
  t0 := Elkies28.K28Z016.datum781.translatedRoot
  t1 := Elkies28.K28Z016.datum782.translatedRoot
  t2 := Elkies28.K28Z016.datum783.translatedRoot
  exponent := Elkies28.K28Z016.datum781.exponent
  root0 := Elkies28.K28Z016.datum781.root
  root1 := Elkies28.K28Z016.datum782.root
  root2 := Elkies28.K28Z016.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64198, by decide⟩ ⟨64199, by decide⟩ ⟨64200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144343) = [(64198, 2), (64199, 2), (64200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ Elkies28.K28C320.rawData := by simp [Elkies28.K28C320.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum781 (mem320 Elkies28.K28Z016.datum781 hm0) ⟨64198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum782 (mem320 Elkies28.K28Z016.datum782 hm1) ⟨64199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum783 (mem321 Elkies28.K28Z016.datum783 hm2) ⟨64200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144343

namespace Row144344
local instance : Fact (Nat.Prime 806051) := ⟨Elkies28.K28Z016.datum784.prime⟩
noncomputable def split : SplitData 806051 where
  t0 := Elkies28.K28Z016.datum784.translatedRoot
  t1 := Elkies28.K28Z016.datum785.translatedRoot
  t2 := Elkies28.K28Z016.datum786.translatedRoot
  exponent := Elkies28.K28Z016.datum784.exponent
  root0 := Elkies28.K28Z016.datum784.root
  root1 := Elkies28.K28Z016.datum785.root
  root2 := Elkies28.K28Z016.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64201, by decide⟩ ⟨64202, by decide⟩ ⟨64203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144344) = [(64201, 2), (64202, 2), (64203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum784 (mem321 Elkies28.K28Z016.datum784 hm0) ⟨64201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum785 (mem321 Elkies28.K28Z016.datum785 hm1) ⟨64202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum786 (mem321 Elkies28.K28Z016.datum786 hm2) ⟨64203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144344

namespace Row144345
local instance : Fact (Nat.Prime 806137) := ⟨Elkies28.K28Z016.datum791.prime⟩
noncomputable def split : SplitData 806137 where
  t0 := Elkies28.K28Z016.datum791.translatedRoot
  t1 := Elkies28.K28Z016.datum792.translatedRoot
  t2 := Elkies28.K28Z016.datum793.translatedRoot
  exponent := Elkies28.K28Z016.datum791.exponent
  root0 := Elkies28.K28Z016.datum791.root
  root1 := Elkies28.K28Z016.datum792.root
  root2 := Elkies28.K28Z016.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64208, by decide⟩ ⟨64209, by decide⟩ ⟨64210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144345) = [(64208, 2), (64209, 2), (64210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum791 (mem321 Elkies28.K28Z016.datum791 hm0) ⟨64208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum792 (mem321 Elkies28.K28Z016.datum792 hm1) ⟨64209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum793 (mem321 Elkies28.K28Z016.datum793 hm2) ⟨64210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144345

namespace Row144346
local instance : Fact (Nat.Prime 806369) := ⟨Elkies28.K28Z016.datum803.prime⟩
noncomputable def split : SplitData 806369 where
  t0 := Elkies28.K28Z016.datum803.translatedRoot
  t1 := Elkies28.K28Z016.datum804.translatedRoot
  t2 := Elkies28.K28Z016.datum805.translatedRoot
  exponent := Elkies28.K28Z016.datum803.exponent
  root0 := Elkies28.K28Z016.datum803.root
  root1 := Elkies28.K28Z016.datum804.root
  root2 := Elkies28.K28Z016.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64220, by decide⟩ ⟨64221, by decide⟩ ⟨64222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144346) = [(64220, 2), (64221, 2), (64222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum803 (mem321 Elkies28.K28Z016.datum803 hm0) ⟨64220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum804 (mem321 Elkies28.K28Z016.datum804 hm1) ⟨64221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum805 (mem321 Elkies28.K28Z016.datum805 hm2) ⟨64222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144346

namespace Row144347
local instance : Fact (Nat.Prime 806543) := ⟨Elkies28.K28Z016.datum814.prime⟩
noncomputable def split : SplitData 806543 where
  t0 := Elkies28.K28Z016.datum814.translatedRoot
  t1 := Elkies28.K28Z016.datum815.translatedRoot
  t2 := Elkies28.K28Z016.datum816.translatedRoot
  exponent := Elkies28.K28Z016.datum814.exponent
  root0 := Elkies28.K28Z016.datum814.root
  root1 := Elkies28.K28Z016.datum815.root
  root2 := Elkies28.K28Z016.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64231, by decide⟩ ⟨64232, by decide⟩ ⟨64233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144347) = [(64231, 2), (64232, 2), (64233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum814 (mem321 Elkies28.K28Z016.datum814 hm0) ⟨64231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum815 (mem321 Elkies28.K28Z016.datum815 hm1) ⟨64232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum816 (mem321 Elkies28.K28Z016.datum816 hm2) ⟨64233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144347

def part000 : List (Fin 149155) := [rowFin 144248, rowFin 144249, rowFin 144250, rowFin 144251, rowFin 144252, rowFin 144253, rowFin 144254, rowFin 144255, rowFin 144256, rowFin 144257]

def part001 : List (Fin 149155) := [rowFin 144258, rowFin 144259, rowFin 144260, rowFin 144261, rowFin 144262, rowFin 144263, rowFin 144264, rowFin 144265, rowFin 144266, rowFin 144267]

def part002 : List (Fin 149155) := [rowFin 144268, rowFin 144269, rowFin 144270, rowFin 144271, rowFin 144272, rowFin 144273, rowFin 144274, rowFin 144275, rowFin 144276, rowFin 144277]

def part003 : List (Fin 149155) := [rowFin 144278, rowFin 144279, rowFin 144280, rowFin 144281, rowFin 144282, rowFin 144283, rowFin 144284, rowFin 144285, rowFin 144286, rowFin 144287]

def part004 : List (Fin 149155) := [rowFin 144288, rowFin 144289, rowFin 144290, rowFin 144291, rowFin 144292, rowFin 144293, rowFin 144294, rowFin 144295, rowFin 144296, rowFin 144297]

def part005 : List (Fin 149155) := [rowFin 144298, rowFin 144299, rowFin 144300, rowFin 144301, rowFin 144302, rowFin 144303, rowFin 144304, rowFin 144305, rowFin 144306, rowFin 144307]

def part006 : List (Fin 149155) := [rowFin 144308, rowFin 144309, rowFin 144310, rowFin 144311, rowFin 144312, rowFin 144313, rowFin 144314, rowFin 144315, rowFin 144316, rowFin 144317]

def part007 : List (Fin 149155) := [rowFin 144318, rowFin 144319, rowFin 144320, rowFin 144321, rowFin 144322, rowFin 144323, rowFin 144324, rowFin 144325, rowFin 144326, rowFin 144327]

def part008 : List (Fin 149155) := [rowFin 144328, rowFin 144329, rowFin 144330, rowFin 144331, rowFin 144332, rowFin 144333, rowFin 144334, rowFin 144335, rowFin 144336, rowFin 144337]

def part009 : List (Fin 149155) := [rowFin 144338, rowFin 144339, rowFin 144340, rowFin 144341, rowFin 144342, rowFin 144343, rowFin 144344, rowFin 144345, rowFin 144346, rowFin 144347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144248.done (And.intro Row144249.done (And.intro Row144250.done (And.intro Row144251.done (And.intro Row144252.done (And.intro Row144253.done (And.intro Row144254.done (And.intro Row144255.done (And.intro Row144256.done (Row144257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144258.done (And.intro Row144259.done (And.intro Row144260.done (And.intro Row144261.done (And.intro Row144262.done (And.intro Row144263.done (And.intro Row144264.done (And.intro Row144265.done (And.intro Row144266.done (Row144267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144268.done (And.intro Row144269.done (And.intro Row144270.done (And.intro Row144271.done (And.intro Row144272.done (And.intro Row144273.done (And.intro Row144274.done (And.intro Row144275.done (And.intro Row144276.done (Row144277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144278.done (And.intro Row144279.done (And.intro Row144280.done (And.intro Row144281.done (And.intro Row144282.done (And.intro Row144283.done (And.intro Row144284.done (And.intro Row144285.done (And.intro Row144286.done (Row144287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144288.done (And.intro Row144289.done (And.intro Row144290.done (And.intro Row144291.done (And.intro Row144292.done (And.intro Row144293.done (And.intro Row144294.done (And.intro Row144295.done (And.intro Row144296.done (Row144297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144298.done (And.intro Row144299.done (And.intro Row144300.done (And.intro Row144301.done (And.intro Row144302.done (And.intro Row144303.done (And.intro Row144304.done (And.intro Row144305.done (And.intro Row144306.done (Row144307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144308.done (And.intro Row144309.done (And.intro Row144310.done (And.intro Row144311.done (And.intro Row144312.done (And.intro Row144313.done (And.intro Row144314.done (And.intro Row144315.done (And.intro Row144316.done (Row144317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144318.done (And.intro Row144319.done (And.intro Row144320.done (And.intro Row144321.done (And.intro Row144322.done (And.intro Row144323.done (And.intro Row144324.done (And.intro Row144325.done (And.intro Row144326.done (Row144327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144328.done (And.intro Row144329.done (And.intro Row144330.done (And.intro Row144331.done (And.intro Row144332.done (And.intro Row144333.done (And.intro Row144334.done (And.intro Row144335.done (And.intro Row144336.done (Row144337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144338.done (And.intro Row144339.done (And.intro Row144340.done (And.intro Row144341.done (And.intro Row144342.done (And.intro Row144343.done (And.intro Row144344.done (And.intro Row144345.done (And.intro Row144346.done (Row144347.done)))))))))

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
end Elkies28.ScalarShards.G107
