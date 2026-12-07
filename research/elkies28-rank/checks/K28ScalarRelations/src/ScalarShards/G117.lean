import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z022

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G117
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem348 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C348.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem349 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C349.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem350 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C350.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row145248
local instance : Fact (Nat.Prime 879331) := ⟨Elkies28.K28Z022.datum193.prime⟩
noncomputable def split : SplitData 879331 where
  t0 := Elkies28.K28Z022.datum193.translatedRoot
  t1 := Elkies28.K28Z022.datum194.translatedRoot
  t2 := Elkies28.K28Z022.datum195.translatedRoot
  exponent := Elkies28.K28Z022.datum193.exponent
  root0 := Elkies28.K28Z022.datum193.root
  root1 := Elkies28.K28Z022.datum194.root
  root2 := Elkies28.K28Z022.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69610, by decide⟩ ⟨69611, by decide⟩ ⟨69612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145248) = [(69610, 2), (69611, 2), (69612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum193 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum194 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum195 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum193 (mem348 Elkies28.K28Z022.datum193 hm0) ⟨69610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum194 (mem348 Elkies28.K28Z022.datum194 hm1) ⟨69611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum195 (mem348 Elkies28.K28Z022.datum195 hm2) ⟨69612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145248

namespace Row145249
local instance : Fact (Nat.Prime 879523) := ⟨Elkies28.K28Z022.datum199.prime⟩
noncomputable def split : SplitData 879523 where
  t0 := Elkies28.K28Z022.datum199.translatedRoot
  t1 := Elkies28.K28Z022.datum200.translatedRoot
  t2 := Elkies28.K28Z022.datum201.translatedRoot
  exponent := Elkies28.K28Z022.datum199.exponent
  root0 := Elkies28.K28Z022.datum199.root
  root1 := Elkies28.K28Z022.datum200.root
  root2 := Elkies28.K28Z022.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69616, by decide⟩ ⟨69617, by decide⟩ ⟨69618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145249) = [(69616, 2), (69617, 2), (69618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum199 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum200 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum201 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum199 (mem348 Elkies28.K28Z022.datum199 hm0) ⟨69616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum200 (mem348 Elkies28.K28Z022.datum200 hm1) ⟨69617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum201 (mem348 Elkies28.K28Z022.datum201 hm2) ⟨69618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145249

namespace Row145250
local instance : Fact (Nat.Prime 879581) := ⟨Elkies28.K28Z022.datum204.prime⟩
noncomputable def split : SplitData 879581 where
  t0 := Elkies28.K28Z022.datum204.translatedRoot
  t1 := Elkies28.K28Z022.datum205.translatedRoot
  t2 := Elkies28.K28Z022.datum206.translatedRoot
  exponent := Elkies28.K28Z022.datum204.exponent
  root0 := Elkies28.K28Z022.datum204.root
  root1 := Elkies28.K28Z022.datum205.root
  root2 := Elkies28.K28Z022.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69621, by decide⟩ ⟨69622, by decide⟩ ⟨69623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145250) = [(69621, 2), (69622, 2), (69623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum204 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum205 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum206 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum204 (mem348 Elkies28.K28Z022.datum204 hm0) ⟨69621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum205 (mem348 Elkies28.K28Z022.datum205 hm1) ⟨69622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum206 (mem348 Elkies28.K28Z022.datum206 hm2) ⟨69623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145250

namespace Row145251
local instance : Fact (Nat.Prime 879623) := ⟨Elkies28.K28Z022.datum208.prime⟩
noncomputable def split : SplitData 879623 where
  t0 := Elkies28.K28Z022.datum208.translatedRoot
  t1 := Elkies28.K28Z022.datum209.translatedRoot
  t2 := Elkies28.K28Z022.datum210.translatedRoot
  exponent := Elkies28.K28Z022.datum208.exponent
  root0 := Elkies28.K28Z022.datum208.root
  root1 := Elkies28.K28Z022.datum209.root
  root2 := Elkies28.K28Z022.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69625, by decide⟩ ⟨69626, by decide⟩ ⟨69627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145251) = [(69625, 2), (69626, 2), (69627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum208 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum209 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum210 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum208 (mem348 Elkies28.K28Z022.datum208 hm0) ⟨69625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum209 (mem348 Elkies28.K28Z022.datum209 hm1) ⟨69626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum210 (mem348 Elkies28.K28Z022.datum210 hm2) ⟨69627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145251

namespace Row145252
local instance : Fact (Nat.Prime 879667) := ⟨Elkies28.K28Z022.datum212.prime⟩
noncomputable def split : SplitData 879667 where
  t0 := Elkies28.K28Z022.datum212.translatedRoot
  t1 := Elkies28.K28Z022.datum213.translatedRoot
  t2 := Elkies28.K28Z022.datum214.translatedRoot
  exponent := Elkies28.K28Z022.datum212.exponent
  root0 := Elkies28.K28Z022.datum212.root
  root1 := Elkies28.K28Z022.datum213.root
  root2 := Elkies28.K28Z022.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69629, by decide⟩ ⟨69630, by decide⟩ ⟨69631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145252) = [(69629, 2), (69630, 2), (69631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum212 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum213 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum214 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum212 (mem348 Elkies28.K28Z022.datum212 hm0) ⟨69629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum213 (mem348 Elkies28.K28Z022.datum213 hm1) ⟨69630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum214 (mem348 Elkies28.K28Z022.datum214 hm2) ⟨69631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145252

namespace Row145253
local instance : Fact (Nat.Prime 879679) := ⟨Elkies28.K28Z022.datum216.prime⟩
noncomputable def split : SplitData 879679 where
  t0 := Elkies28.K28Z022.datum216.translatedRoot
  t1 := Elkies28.K28Z022.datum217.translatedRoot
  t2 := Elkies28.K28Z022.datum218.translatedRoot
  exponent := Elkies28.K28Z022.datum216.exponent
  root0 := Elkies28.K28Z022.datum216.root
  root1 := Elkies28.K28Z022.datum217.root
  root2 := Elkies28.K28Z022.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69633, by decide⟩ ⟨69634, by decide⟩ ⟨69635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145253) = [(69633, 2), (69634, 2), (69635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum216 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum217 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum218 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum216 (mem348 Elkies28.K28Z022.datum216 hm0) ⟨69633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum217 (mem348 Elkies28.K28Z022.datum217 hm1) ⟨69634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum218 (mem348 Elkies28.K28Z022.datum218 hm2) ⟨69635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145253

namespace Row145254
local instance : Fact (Nat.Prime 879799) := ⟨Elkies28.K28Z022.datum224.prime⟩
noncomputable def split : SplitData 879799 where
  t0 := Elkies28.K28Z022.datum224.translatedRoot
  t1 := Elkies28.K28Z022.datum225.translatedRoot
  t2 := Elkies28.K28Z022.datum226.translatedRoot
  exponent := Elkies28.K28Z022.datum224.exponent
  root0 := Elkies28.K28Z022.datum224.root
  root1 := Elkies28.K28Z022.datum225.root
  root2 := Elkies28.K28Z022.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69641, by decide⟩ ⟨69642, by decide⟩ ⟨69643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145254) = [(69641, 2), (69642, 2), (69643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum224 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum225 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum226 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum224 (mem348 Elkies28.K28Z022.datum224 hm0) ⟨69641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum225 (mem348 Elkies28.K28Z022.datum225 hm1) ⟨69642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum226 (mem348 Elkies28.K28Z022.datum226 hm2) ⟨69643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145254

namespace Row145255
local instance : Fact (Nat.Prime 879817) := ⟨Elkies28.K28Z022.datum227.prime⟩
noncomputable def split : SplitData 879817 where
  t0 := Elkies28.K28Z022.datum227.translatedRoot
  t1 := Elkies28.K28Z022.datum228.translatedRoot
  t2 := Elkies28.K28Z022.datum229.translatedRoot
  exponent := Elkies28.K28Z022.datum227.exponent
  root0 := Elkies28.K28Z022.datum227.root
  root1 := Elkies28.K28Z022.datum228.root
  root2 := Elkies28.K28Z022.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69644, by decide⟩ ⟨69645, by decide⟩ ⟨69646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145255) = [(69644, 2), (69645, 2), (69646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum227 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum228 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum229 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum227 (mem348 Elkies28.K28Z022.datum227 hm0) ⟨69644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum228 (mem348 Elkies28.K28Z022.datum228 hm1) ⟨69645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum229 (mem348 Elkies28.K28Z022.datum229 hm2) ⟨69646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145255

namespace Row145256
local instance : Fact (Nat.Prime 879821) := ⟨Elkies28.K28Z022.datum230.prime⟩
noncomputable def split : SplitData 879821 where
  t0 := Elkies28.K28Z022.datum230.translatedRoot
  t1 := Elkies28.K28Z022.datum231.translatedRoot
  t2 := Elkies28.K28Z022.datum232.translatedRoot
  exponent := Elkies28.K28Z022.datum230.exponent
  root0 := Elkies28.K28Z022.datum230.root
  root1 := Elkies28.K28Z022.datum231.root
  root2 := Elkies28.K28Z022.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69647, by decide⟩ ⟨69648, by decide⟩ ⟨69649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145256) = [(69647, 2), (69648, 2), (69649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum230 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum231 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum232 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum230 (mem348 Elkies28.K28Z022.datum230 hm0) ⟨69647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum231 (mem348 Elkies28.K28Z022.datum231 hm1) ⟨69648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum232 (mem348 Elkies28.K28Z022.datum232 hm2) ⟨69649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145256

namespace Row145257
local instance : Fact (Nat.Prime 879917) := ⟨Elkies28.K28Z022.datum237.prime⟩
noncomputable def split : SplitData 879917 where
  t0 := Elkies28.K28Z022.datum237.translatedRoot
  t1 := Elkies28.K28Z022.datum238.translatedRoot
  t2 := Elkies28.K28Z022.datum239.translatedRoot
  exponent := Elkies28.K28Z022.datum237.exponent
  root0 := Elkies28.K28Z022.datum237.root
  root1 := Elkies28.K28Z022.datum238.root
  root2 := Elkies28.K28Z022.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69654, by decide⟩ ⟨69655, by decide⟩ ⟨69656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145257) = [(69654, 2), (69655, 2), (69656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum237 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum238 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum239 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum237 (mem348 Elkies28.K28Z022.datum237 hm0) ⟨69654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum238 (mem348 Elkies28.K28Z022.datum238 hm1) ⟨69655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum239 (mem348 Elkies28.K28Z022.datum239 hm2) ⟨69656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145257

namespace Row145258
local instance : Fact (Nat.Prime 879941) := ⟨Elkies28.K28Z022.datum241.prime⟩
noncomputable def split : SplitData 879941 where
  t0 := Elkies28.K28Z022.datum241.translatedRoot
  t1 := Elkies28.K28Z022.datum242.translatedRoot
  t2 := Elkies28.K28Z022.datum243.translatedRoot
  exponent := Elkies28.K28Z022.datum241.exponent
  root0 := Elkies28.K28Z022.datum241.root
  root1 := Elkies28.K28Z022.datum242.root
  root2 := Elkies28.K28Z022.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69658, by decide⟩ ⟨69659, by decide⟩ ⟨69660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145258) = [(69658, 2), (69659, 2), (69660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum241 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum242 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum243 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum241 (mem348 Elkies28.K28Z022.datum241 hm0) ⟨69658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum242 (mem348 Elkies28.K28Z022.datum242 hm1) ⟨69659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum243 (mem348 Elkies28.K28Z022.datum243 hm2) ⟨69660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145258

namespace Row145259
local instance : Fact (Nat.Prime 879953) := ⟨Elkies28.K28Z022.datum244.prime⟩
noncomputable def split : SplitData 879953 where
  t0 := Elkies28.K28Z022.datum244.translatedRoot
  t1 := Elkies28.K28Z022.datum245.translatedRoot
  t2 := Elkies28.K28Z022.datum246.translatedRoot
  exponent := Elkies28.K28Z022.datum244.exponent
  root0 := Elkies28.K28Z022.datum244.root
  root1 := Elkies28.K28Z022.datum245.root
  root2 := Elkies28.K28Z022.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69661, by decide⟩ ⟨69662, by decide⟩ ⟨69663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145259) = [(69661, 2), (69662, 2), (69663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum244 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum245 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum246 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum244 (mem348 Elkies28.K28Z022.datum244 hm0) ⟨69661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum245 (mem348 Elkies28.K28Z022.datum245 hm1) ⟨69662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum246 (mem348 Elkies28.K28Z022.datum246 hm2) ⟨69663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145259

namespace Row145260
local instance : Fact (Nat.Prime 880067) := ⟨Elkies28.K28Z022.datum252.prime⟩
noncomputable def split : SplitData 880067 where
  t0 := Elkies28.K28Z022.datum252.translatedRoot
  t1 := Elkies28.K28Z022.datum253.translatedRoot
  t2 := Elkies28.K28Z022.datum254.translatedRoot
  exponent := Elkies28.K28Z022.datum252.exponent
  root0 := Elkies28.K28Z022.datum252.root
  root1 := Elkies28.K28Z022.datum253.root
  root2 := Elkies28.K28Z022.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69669, by decide⟩ ⟨69670, by decide⟩ ⟨69671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145260) = [(69669, 2), (69670, 2), (69671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum252 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum253 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum254 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum252 (mem348 Elkies28.K28Z022.datum252 hm0) ⟨69669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum253 (mem348 Elkies28.K28Z022.datum253 hm1) ⟨69670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum254 (mem348 Elkies28.K28Z022.datum254 hm2) ⟨69671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145260

namespace Row145261
local instance : Fact (Nat.Prime 880109) := ⟨Elkies28.K28Z022.datum256.prime⟩
noncomputable def split : SplitData 880109 where
  t0 := Elkies28.K28Z022.datum256.translatedRoot
  t1 := Elkies28.K28Z022.datum257.translatedRoot
  t2 := Elkies28.K28Z022.datum258.translatedRoot
  exponent := Elkies28.K28Z022.datum256.exponent
  root0 := Elkies28.K28Z022.datum256.root
  root1 := Elkies28.K28Z022.datum257.root
  root2 := Elkies28.K28Z022.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69673, by decide⟩ ⟨69674, by decide⟩ ⟨69675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145261) = [(69673, 2), (69674, 2), (69675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum256 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum257 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum258 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum256 (mem348 Elkies28.K28Z022.datum256 hm0) ⟨69673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum257 (mem348 Elkies28.K28Z022.datum257 hm1) ⟨69674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum258 (mem348 Elkies28.K28Z022.datum258 hm2) ⟨69675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145261

namespace Row145262
local instance : Fact (Nat.Prime 880153) := ⟨Elkies28.K28Z022.datum260.prime⟩
noncomputable def split : SplitData 880153 where
  t0 := Elkies28.K28Z022.datum260.translatedRoot
  t1 := Elkies28.K28Z022.datum261.translatedRoot
  t2 := Elkies28.K28Z022.datum262.translatedRoot
  exponent := Elkies28.K28Z022.datum260.exponent
  root0 := Elkies28.K28Z022.datum260.root
  root1 := Elkies28.K28Z022.datum261.root
  root2 := Elkies28.K28Z022.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69677, by decide⟩ ⟨69678, by decide⟩ ⟨69679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145262) = [(69677, 2), (69678, 2), (69679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum260 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum261 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum262 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum260 (mem348 Elkies28.K28Z022.datum260 hm0) ⟨69677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum261 (mem348 Elkies28.K28Z022.datum261 hm1) ⟨69678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum262 (mem348 Elkies28.K28Z022.datum262 hm2) ⟨69679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145262

namespace Row145263
local instance : Fact (Nat.Prime 880219) := ⟨Elkies28.K28Z022.datum264.prime⟩
noncomputable def split : SplitData 880219 where
  t0 := Elkies28.K28Z022.datum264.translatedRoot
  t1 := Elkies28.K28Z022.datum265.translatedRoot
  t2 := Elkies28.K28Z022.datum266.translatedRoot
  exponent := Elkies28.K28Z022.datum264.exponent
  root0 := Elkies28.K28Z022.datum264.root
  root1 := Elkies28.K28Z022.datum265.root
  root2 := Elkies28.K28Z022.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69681, by decide⟩ ⟨69682, by decide⟩ ⟨69683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145263) = [(69681, 2), (69682, 2), (69683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum264 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum265 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum266 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum264 (mem348 Elkies28.K28Z022.datum264 hm0) ⟨69681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum265 (mem348 Elkies28.K28Z022.datum265 hm1) ⟨69682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum266 (mem348 Elkies28.K28Z022.datum266 hm2) ⟨69683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145263

namespace Row145264
local instance : Fact (Nat.Prime 880223) := ⟨Elkies28.K28Z022.datum267.prime⟩
noncomputable def split : SplitData 880223 where
  t0 := Elkies28.K28Z022.datum267.translatedRoot
  t1 := Elkies28.K28Z022.datum268.translatedRoot
  t2 := Elkies28.K28Z022.datum269.translatedRoot
  exponent := Elkies28.K28Z022.datum267.exponent
  root0 := Elkies28.K28Z022.datum267.root
  root1 := Elkies28.K28Z022.datum268.root
  root2 := Elkies28.K28Z022.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69684, by decide⟩ ⟨69685, by decide⟩ ⟨69686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145264) = [(69684, 2), (69685, 2), (69686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum267 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum268 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum269 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum267 (mem348 Elkies28.K28Z022.datum267 hm0) ⟨69684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum268 (mem348 Elkies28.K28Z022.datum268 hm1) ⟨69685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum269 (mem348 Elkies28.K28Z022.datum269 hm2) ⟨69686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145264

namespace Row145265
local instance : Fact (Nat.Prime 880283) := ⟨Elkies28.K28Z022.datum271.prime⟩
noncomputable def split : SplitData 880283 where
  t0 := Elkies28.K28Z022.datum271.translatedRoot
  t1 := Elkies28.K28Z022.datum272.translatedRoot
  t2 := Elkies28.K28Z022.datum273.translatedRoot
  exponent := Elkies28.K28Z022.datum271.exponent
  root0 := Elkies28.K28Z022.datum271.root
  root1 := Elkies28.K28Z022.datum272.root
  root2 := Elkies28.K28Z022.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69688, by decide⟩ ⟨69689, by decide⟩ ⟨69690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145265) = [(69688, 2), (69689, 2), (69690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum271 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum272 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum273 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum271 (mem348 Elkies28.K28Z022.datum271 hm0) ⟨69688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum272 (mem348 Elkies28.K28Z022.datum272 hm1) ⟨69689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum273 (mem348 Elkies28.K28Z022.datum273 hm2) ⟨69690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145265

namespace Row145266
local instance : Fact (Nat.Prime 880361) := ⟨Elkies28.K28Z022.datum278.prime⟩
noncomputable def split : SplitData 880361 where
  t0 := Elkies28.K28Z022.datum278.translatedRoot
  t1 := Elkies28.K28Z022.datum279.translatedRoot
  t2 := Elkies28.K28Z022.datum280.translatedRoot
  exponent := Elkies28.K28Z022.datum278.exponent
  root0 := Elkies28.K28Z022.datum278.root
  root1 := Elkies28.K28Z022.datum279.root
  root2 := Elkies28.K28Z022.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69695, by decide⟩ ⟨69696, by decide⟩ ⟨69697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145266) = [(69695, 2), (69696, 2), (69697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum278 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum279 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum280 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum278 (mem348 Elkies28.K28Z022.datum278 hm0) ⟨69695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum279 (mem348 Elkies28.K28Z022.datum279 hm1) ⟨69696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum280 (mem348 Elkies28.K28Z022.datum280 hm2) ⟨69697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145266

namespace Row145267
local instance : Fact (Nat.Prime 880513) := ⟨Elkies28.K28Z022.datum286.prime⟩
noncomputable def split : SplitData 880513 where
  t0 := Elkies28.K28Z022.datum286.translatedRoot
  t1 := Elkies28.K28Z022.datum287.translatedRoot
  t2 := Elkies28.K28Z022.datum288.translatedRoot
  exponent := Elkies28.K28Z022.datum286.exponent
  root0 := Elkies28.K28Z022.datum286.root
  root1 := Elkies28.K28Z022.datum287.root
  root2 := Elkies28.K28Z022.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69703, by decide⟩ ⟨69704, by decide⟩ ⟨69705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145267) = [(69703, 2), (69704, 2), (69705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum286 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum287 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum288 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum286 (mem348 Elkies28.K28Z022.datum286 hm0) ⟨69703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum287 (mem348 Elkies28.K28Z022.datum287 hm1) ⟨69704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum288 (mem348 Elkies28.K28Z022.datum288 hm2) ⟨69705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145267

namespace Row145268
local instance : Fact (Nat.Prime 880519) := ⟨Elkies28.K28Z022.datum289.prime⟩
noncomputable def split : SplitData 880519 where
  t0 := Elkies28.K28Z022.datum289.translatedRoot
  t1 := Elkies28.K28Z022.datum290.translatedRoot
  t2 := Elkies28.K28Z022.datum291.translatedRoot
  exponent := Elkies28.K28Z022.datum289.exponent
  root0 := Elkies28.K28Z022.datum289.root
  root1 := Elkies28.K28Z022.datum290.root
  root2 := Elkies28.K28Z022.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69706, by decide⟩ ⟨69707, by decide⟩ ⟨69708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145268) = [(69706, 2), (69707, 2), (69708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum289 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum290 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum291 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum289 (mem348 Elkies28.K28Z022.datum289 hm0) ⟨69706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum290 (mem348 Elkies28.K28Z022.datum290 hm1) ⟨69707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum291 (mem348 Elkies28.K28Z022.datum291 hm2) ⟨69708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145268

namespace Row145269
local instance : Fact (Nat.Prime 880541) := ⟨Elkies28.K28Z022.datum292.prime⟩
noncomputable def split : SplitData 880541 where
  t0 := Elkies28.K28Z022.datum292.translatedRoot
  t1 := Elkies28.K28Z022.datum293.translatedRoot
  t2 := Elkies28.K28Z022.datum294.translatedRoot
  exponent := Elkies28.K28Z022.datum292.exponent
  root0 := Elkies28.K28Z022.datum292.root
  root1 := Elkies28.K28Z022.datum293.root
  root2 := Elkies28.K28Z022.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69709, by decide⟩ ⟨69710, by decide⟩ ⟨69711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145269) = [(69709, 2), (69710, 2), (69711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum292 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum293 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum294 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum292 (mem348 Elkies28.K28Z022.datum292 hm0) ⟨69709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum293 (mem348 Elkies28.K28Z022.datum293 hm1) ⟨69710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum294 (mem348 Elkies28.K28Z022.datum294 hm2) ⟨69711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145269

namespace Row145270
local instance : Fact (Nat.Prime 880553) := ⟨Elkies28.K28Z022.datum296.prime⟩
noncomputable def split : SplitData 880553 where
  t0 := Elkies28.K28Z022.datum296.translatedRoot
  t1 := Elkies28.K28Z022.datum297.translatedRoot
  t2 := Elkies28.K28Z022.datum298.translatedRoot
  exponent := Elkies28.K28Z022.datum296.exponent
  root0 := Elkies28.K28Z022.datum296.root
  root1 := Elkies28.K28Z022.datum297.root
  root2 := Elkies28.K28Z022.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69713, by decide⟩ ⟨69714, by decide⟩ ⟨69715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145270) = [(69713, 2), (69714, 2), (69715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum296 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum297 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum298 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum296 (mem348 Elkies28.K28Z022.datum296 hm0) ⟨69713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum297 (mem348 Elkies28.K28Z022.datum297 hm1) ⟨69714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum298 (mem348 Elkies28.K28Z022.datum298 hm2) ⟨69715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145270

namespace Row145271
local instance : Fact (Nat.Prime 880559) := ⟨Elkies28.K28Z022.datum299.prime⟩
noncomputable def split : SplitData 880559 where
  t0 := Elkies28.K28Z022.datum299.translatedRoot
  t1 := Elkies28.K28Z022.datum300.translatedRoot
  t2 := Elkies28.K28Z022.datum301.translatedRoot
  exponent := Elkies28.K28Z022.datum299.exponent
  root0 := Elkies28.K28Z022.datum299.root
  root1 := Elkies28.K28Z022.datum300.root
  root2 := Elkies28.K28Z022.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69716, by decide⟩ ⟨69717, by decide⟩ ⟨69718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145271) = [(69716, 2), (69717, 2), (69718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum299 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum300 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum301 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum299 (mem348 Elkies28.K28Z022.datum299 hm0) ⟨69716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum300 (mem348 Elkies28.K28Z022.datum300 hm1) ⟨69717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum301 (mem348 Elkies28.K28Z022.datum301 hm2) ⟨69718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145271

namespace Row145272
local instance : Fact (Nat.Prime 880661) := ⟨Elkies28.K28Z022.datum303.prime⟩
noncomputable def split : SplitData 880661 where
  t0 := Elkies28.K28Z022.datum303.translatedRoot
  t1 := Elkies28.K28Z022.datum304.translatedRoot
  t2 := Elkies28.K28Z022.datum305.translatedRoot
  exponent := Elkies28.K28Z022.datum303.exponent
  root0 := Elkies28.K28Z022.datum303.root
  root1 := Elkies28.K28Z022.datum304.root
  root2 := Elkies28.K28Z022.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69720, by decide⟩ ⟨69721, by decide⟩ ⟨69722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145272) = [(69720, 2), (69721, 2), (69722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum303 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum304 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum305 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum303 (mem348 Elkies28.K28Z022.datum303 hm0) ⟨69720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum304 (mem348 Elkies28.K28Z022.datum304 hm1) ⟨69721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum305 (mem348 Elkies28.K28Z022.datum305 hm2) ⟨69722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145272

namespace Row145273
local instance : Fact (Nat.Prime 880673) := ⟨Elkies28.K28Z022.datum307.prime⟩
noncomputable def split : SplitData 880673 where
  t0 := Elkies28.K28Z022.datum307.translatedRoot
  t1 := Elkies28.K28Z022.datum308.translatedRoot
  t2 := Elkies28.K28Z022.datum309.translatedRoot
  exponent := Elkies28.K28Z022.datum307.exponent
  root0 := Elkies28.K28Z022.datum307.root
  root1 := Elkies28.K28Z022.datum308.root
  root2 := Elkies28.K28Z022.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69724, by decide⟩ ⟨69725, by decide⟩ ⟨69726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145273) = [(69724, 2), (69725, 2), (69726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum307 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum308 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum309 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum307 (mem348 Elkies28.K28Z022.datum307 hm0) ⟨69724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum308 (mem348 Elkies28.K28Z022.datum308 hm1) ⟨69725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum309 (mem348 Elkies28.K28Z022.datum309 hm2) ⟨69726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145273

namespace Row145274
local instance : Fact (Nat.Prime 880681) := ⟨Elkies28.K28Z022.datum310.prime⟩
noncomputable def split : SplitData 880681 where
  t0 := Elkies28.K28Z022.datum310.translatedRoot
  t1 := Elkies28.K28Z022.datum311.translatedRoot
  t2 := Elkies28.K28Z022.datum312.translatedRoot
  exponent := Elkies28.K28Z022.datum310.exponent
  root0 := Elkies28.K28Z022.datum310.root
  root1 := Elkies28.K28Z022.datum311.root
  root2 := Elkies28.K28Z022.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69727, by decide⟩ ⟨69728, by decide⟩ ⟨69729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145274) = [(69727, 2), (69728, 2), (69729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum310 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum311 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum312 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum310 (mem348 Elkies28.K28Z022.datum310 hm0) ⟨69727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum311 (mem348 Elkies28.K28Z022.datum311 hm1) ⟨69728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum312 (mem348 Elkies28.K28Z022.datum312 hm2) ⟨69729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145274

namespace Row145275
local instance : Fact (Nat.Prime 880723) := ⟨Elkies28.K28Z022.datum315.prime⟩
noncomputable def split : SplitData 880723 where
  t0 := Elkies28.K28Z022.datum315.translatedRoot
  t1 := Elkies28.K28Z022.datum316.translatedRoot
  t2 := Elkies28.K28Z022.datum317.translatedRoot
  exponent := Elkies28.K28Z022.datum315.exponent
  root0 := Elkies28.K28Z022.datum315.root
  root1 := Elkies28.K28Z022.datum316.root
  root2 := Elkies28.K28Z022.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69732, by decide⟩ ⟨69733, by decide⟩ ⟨69734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145275) = [(69732, 2), (69733, 2), (69734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum315 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum316 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum317 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum315 (mem348 Elkies28.K28Z022.datum315 hm0) ⟨69732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum316 (mem348 Elkies28.K28Z022.datum316 hm1) ⟨69733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum317 (mem348 Elkies28.K28Z022.datum317 hm2) ⟨69734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145275

namespace Row145276
local instance : Fact (Nat.Prime 880801) := ⟨Elkies28.K28Z022.datum321.prime⟩
noncomputable def split : SplitData 880801 where
  t0 := Elkies28.K28Z022.datum321.translatedRoot
  t1 := Elkies28.K28Z022.datum322.translatedRoot
  t2 := Elkies28.K28Z022.datum323.translatedRoot
  exponent := Elkies28.K28Z022.datum321.exponent
  root0 := Elkies28.K28Z022.datum321.root
  root1 := Elkies28.K28Z022.datum322.root
  root2 := Elkies28.K28Z022.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69738, by decide⟩ ⟨69739, by decide⟩ ⟨69740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145276) = [(69738, 2), (69739, 2), (69740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum321 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum322 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum323 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum321 (mem348 Elkies28.K28Z022.datum321 hm0) ⟨69738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum322 (mem348 Elkies28.K28Z022.datum322 hm1) ⟨69739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum323 (mem348 Elkies28.K28Z022.datum323 hm2) ⟨69740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145276

namespace Row145277
local instance : Fact (Nat.Prime 880871) := ⟨Elkies28.K28Z022.datum326.prime⟩
noncomputable def split : SplitData 880871 where
  t0 := Elkies28.K28Z022.datum326.translatedRoot
  t1 := Elkies28.K28Z022.datum327.translatedRoot
  t2 := Elkies28.K28Z022.datum328.translatedRoot
  exponent := Elkies28.K28Z022.datum326.exponent
  root0 := Elkies28.K28Z022.datum326.root
  root1 := Elkies28.K28Z022.datum327.root
  root2 := Elkies28.K28Z022.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69743, by decide⟩ ⟨69744, by decide⟩ ⟨69745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145277) = [(69743, 2), (69744, 2), (69745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum326 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum327 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum328 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum326 (mem348 Elkies28.K28Z022.datum326 hm0) ⟨69743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum327 (mem348 Elkies28.K28Z022.datum327 hm1) ⟨69744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum328 (mem348 Elkies28.K28Z022.datum328 hm2) ⟨69745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145277

namespace Row145278
local instance : Fact (Nat.Prime 880939) := ⟨Elkies28.K28Z022.datum333.prime⟩
noncomputable def split : SplitData 880939 where
  t0 := Elkies28.K28Z022.datum333.translatedRoot
  t1 := Elkies28.K28Z022.datum334.translatedRoot
  t2 := Elkies28.K28Z022.datum335.translatedRoot
  exponent := Elkies28.K28Z022.datum333.exponent
  root0 := Elkies28.K28Z022.datum333.root
  root1 := Elkies28.K28Z022.datum334.root
  root2 := Elkies28.K28Z022.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69750, by decide⟩ ⟨69751, by decide⟩ ⟨69752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145278) = [(69750, 2), (69751, 2), (69752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum333 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum334 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum335 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum333 (mem348 Elkies28.K28Z022.datum333 hm0) ⟨69750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum334 (mem348 Elkies28.K28Z022.datum334 hm1) ⟨69751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum335 (mem348 Elkies28.K28Z022.datum335 hm2) ⟨69752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145278

namespace Row145279
local instance : Fact (Nat.Prime 880993) := ⟨Elkies28.K28Z022.datum338.prime⟩
noncomputable def split : SplitData 880993 where
  t0 := Elkies28.K28Z022.datum338.translatedRoot
  t1 := Elkies28.K28Z022.datum339.translatedRoot
  t2 := Elkies28.K28Z022.datum340.translatedRoot
  exponent := Elkies28.K28Z022.datum338.exponent
  root0 := Elkies28.K28Z022.datum338.root
  root1 := Elkies28.K28Z022.datum339.root
  root2 := Elkies28.K28Z022.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69755, by decide⟩ ⟨69756, by decide⟩ ⟨69757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145279) = [(69755, 2), (69756, 2), (69757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum338 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum339 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum340 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum338 (mem348 Elkies28.K28Z022.datum338 hm0) ⟨69755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum339 (mem348 Elkies28.K28Z022.datum339 hm1) ⟨69756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum340 (mem348 Elkies28.K28Z022.datum340 hm2) ⟨69757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145279

namespace Row145280
local instance : Fact (Nat.Prime 881171) := ⟨Elkies28.K28Z022.datum348.prime⟩
noncomputable def split : SplitData 881171 where
  t0 := Elkies28.K28Z022.datum348.translatedRoot
  t1 := Elkies28.K28Z022.datum349.translatedRoot
  t2 := Elkies28.K28Z022.datum350.translatedRoot
  exponent := Elkies28.K28Z022.datum348.exponent
  root0 := Elkies28.K28Z022.datum348.root
  root1 := Elkies28.K28Z022.datum349.root
  root2 := Elkies28.K28Z022.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69765, by decide⟩ ⟨69766, by decide⟩ ⟨69767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145280) = [(69765, 2), (69766, 2), (69767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum348 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum349 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum350 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum348 (mem348 Elkies28.K28Z022.datum348 hm0) ⟨69765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum349 (mem348 Elkies28.K28Z022.datum349 hm1) ⟨69766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum350 (mem348 Elkies28.K28Z022.datum350 hm2) ⟨69767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145280

namespace Row145281
local instance : Fact (Nat.Prime 881249) := ⟨Elkies28.K28Z022.datum353.prime⟩
noncomputable def split : SplitData 881249 where
  t0 := Elkies28.K28Z022.datum353.translatedRoot
  t1 := Elkies28.K28Z022.datum354.translatedRoot
  t2 := Elkies28.K28Z022.datum355.translatedRoot
  exponent := Elkies28.K28Z022.datum353.exponent
  root0 := Elkies28.K28Z022.datum353.root
  root1 := Elkies28.K28Z022.datum354.root
  root2 := Elkies28.K28Z022.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69770, by decide⟩ ⟨69771, by decide⟩ ⟨69772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145281) = [(69770, 2), (69771, 2), (69772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum353 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum354 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum355 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum353 (mem348 Elkies28.K28Z022.datum353 hm0) ⟨69770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum354 (mem348 Elkies28.K28Z022.datum354 hm1) ⟨69771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum355 (mem348 Elkies28.K28Z022.datum355 hm2) ⟨69772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145281

namespace Row145282
local instance : Fact (Nat.Prime 881327) := ⟨Elkies28.K28Z022.datum359.prime⟩
noncomputable def split : SplitData 881327 where
  t0 := Elkies28.K28Z022.datum359.translatedRoot
  t1 := Elkies28.K28Z022.datum360.translatedRoot
  t2 := Elkies28.K28Z022.datum361.translatedRoot
  exponent := Elkies28.K28Z022.datum359.exponent
  root0 := Elkies28.K28Z022.datum359.root
  root1 := Elkies28.K28Z022.datum360.root
  root2 := Elkies28.K28Z022.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69776, by decide⟩ ⟨69777, by decide⟩ ⟨69778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145282) = [(69776, 2), (69777, 2), (69778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum359 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum360 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum361 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum359 (mem348 Elkies28.K28Z022.datum359 hm0) ⟨69776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum360 (mem348 Elkies28.K28Z022.datum360 hm1) ⟨69777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum361 (mem348 Elkies28.K28Z022.datum361 hm2) ⟨69778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145282

namespace Row145283
local instance : Fact (Nat.Prime 881333) := ⟨Elkies28.K28Z022.datum362.prime⟩
noncomputable def split : SplitData 881333 where
  t0 := Elkies28.K28Z022.datum362.translatedRoot
  t1 := Elkies28.K28Z022.datum363.translatedRoot
  t2 := Elkies28.K28Z022.datum364.translatedRoot
  exponent := Elkies28.K28Z022.datum362.exponent
  root0 := Elkies28.K28Z022.datum362.root
  root1 := Elkies28.K28Z022.datum363.root
  root2 := Elkies28.K28Z022.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69779, by decide⟩ ⟨69780, by decide⟩ ⟨69781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145283) = [(69779, 2), (69780, 2), (69781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum362 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum363 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum364 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum362 (mem348 Elkies28.K28Z022.datum362 hm0) ⟨69779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum363 (mem348 Elkies28.K28Z022.datum363 hm1) ⟨69780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum364 (mem348 Elkies28.K28Z022.datum364 hm2) ⟨69781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145283

namespace Row145284
local instance : Fact (Nat.Prime 881471) := ⟨Elkies28.K28Z022.datum371.prime⟩
noncomputable def split : SplitData 881471 where
  t0 := Elkies28.K28Z022.datum371.translatedRoot
  t1 := Elkies28.K28Z022.datum372.translatedRoot
  t2 := Elkies28.K28Z022.datum373.translatedRoot
  exponent := Elkies28.K28Z022.datum371.exponent
  root0 := Elkies28.K28Z022.datum371.root
  root1 := Elkies28.K28Z022.datum372.root
  root2 := Elkies28.K28Z022.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69788, by decide⟩ ⟨69789, by decide⟩ ⟨69790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145284) = [(69788, 2), (69789, 2), (69790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum371 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum372 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum373 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum371 (mem348 Elkies28.K28Z022.datum371 hm0) ⟨69788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum372 (mem348 Elkies28.K28Z022.datum372 hm1) ⟨69789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum373 (mem348 Elkies28.K28Z022.datum373 hm2) ⟨69790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145284

namespace Row145285
local instance : Fact (Nat.Prime 881539) := ⟨Elkies28.K28Z022.datum379.prime⟩
noncomputable def split : SplitData 881539 where
  t0 := Elkies28.K28Z022.datum379.translatedRoot
  t1 := Elkies28.K28Z022.datum380.translatedRoot
  t2 := Elkies28.K28Z022.datum381.translatedRoot
  exponent := Elkies28.K28Z022.datum379.exponent
  root0 := Elkies28.K28Z022.datum379.root
  root1 := Elkies28.K28Z022.datum380.root
  root2 := Elkies28.K28Z022.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69796, by decide⟩ ⟨69797, by decide⟩ ⟨69798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145285) = [(69796, 2), (69797, 2), (69798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum379 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum380 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum381 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum379 (mem348 Elkies28.K28Z022.datum379 hm0) ⟨69796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum380 (mem348 Elkies28.K28Z022.datum380 hm1) ⟨69797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum381 (mem348 Elkies28.K28Z022.datum381 hm2) ⟨69798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145285

namespace Row145286
local instance : Fact (Nat.Prime 881711) := ⟨Elkies28.K28Z022.datum389.prime⟩
noncomputable def split : SplitData 881711 where
  t0 := Elkies28.K28Z022.datum389.translatedRoot
  t1 := Elkies28.K28Z022.datum390.translatedRoot
  t2 := Elkies28.K28Z022.datum391.translatedRoot
  exponent := Elkies28.K28Z022.datum389.exponent
  root0 := Elkies28.K28Z022.datum389.root
  root1 := Elkies28.K28Z022.datum390.root
  root2 := Elkies28.K28Z022.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69806, by decide⟩ ⟨69807, by decide⟩ ⟨69808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145286) = [(69806, 2), (69807, 2), (69808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum389 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum390 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum391 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum389 (mem349 Elkies28.K28Z022.datum389 hm0) ⟨69806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum390 (mem349 Elkies28.K28Z022.datum390 hm1) ⟨69807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum391 (mem349 Elkies28.K28Z022.datum391 hm2) ⟨69808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145286

namespace Row145287
local instance : Fact (Nat.Prime 881743) := ⟨Elkies28.K28Z022.datum393.prime⟩
noncomputable def split : SplitData 881743 where
  t0 := Elkies28.K28Z022.datum393.translatedRoot
  t1 := Elkies28.K28Z022.datum394.translatedRoot
  t2 := Elkies28.K28Z022.datum395.translatedRoot
  exponent := Elkies28.K28Z022.datum393.exponent
  root0 := Elkies28.K28Z022.datum393.root
  root1 := Elkies28.K28Z022.datum394.root
  root2 := Elkies28.K28Z022.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69810, by decide⟩ ⟨69811, by decide⟩ ⟨69812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145287) = [(69810, 2), (69811, 2), (69812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum393 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum394 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum395 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum393 (mem349 Elkies28.K28Z022.datum393 hm0) ⟨69810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum394 (mem349 Elkies28.K28Z022.datum394 hm1) ⟨69811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum395 (mem349 Elkies28.K28Z022.datum395 hm2) ⟨69812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145287

namespace Row145288
local instance : Fact (Nat.Prime 881899) := ⟨Elkies28.K28Z022.datum399.prime⟩
noncomputable def split : SplitData 881899 where
  t0 := Elkies28.K28Z022.datum399.translatedRoot
  t1 := Elkies28.K28Z022.datum400.translatedRoot
  t2 := Elkies28.K28Z022.datum401.translatedRoot
  exponent := Elkies28.K28Z022.datum399.exponent
  root0 := Elkies28.K28Z022.datum399.root
  root1 := Elkies28.K28Z022.datum400.root
  root2 := Elkies28.K28Z022.datum401.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69816, by decide⟩ ⟨69817, by decide⟩ ⟨69818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145288) = [(69816, 2), (69817, 2), (69818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum399 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum400 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum401 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum399 (mem349 Elkies28.K28Z022.datum399 hm0) ⟨69816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum400 (mem349 Elkies28.K28Z022.datum400 hm1) ⟨69817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum401 (mem349 Elkies28.K28Z022.datum401 hm2) ⟨69818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145288

namespace Row145289
local instance : Fact (Nat.Prime 881911) := ⟨Elkies28.K28Z022.datum402.prime⟩
noncomputable def split : SplitData 881911 where
  t0 := Elkies28.K28Z022.datum402.translatedRoot
  t1 := Elkies28.K28Z022.datum403.translatedRoot
  t2 := Elkies28.K28Z022.datum404.translatedRoot
  exponent := Elkies28.K28Z022.datum402.exponent
  root0 := Elkies28.K28Z022.datum402.root
  root1 := Elkies28.K28Z022.datum403.root
  root2 := Elkies28.K28Z022.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69819, by decide⟩ ⟨69820, by decide⟩ ⟨69821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145289) = [(69819, 2), (69820, 2), (69821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum402 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum403 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum404 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum402 (mem349 Elkies28.K28Z022.datum402 hm0) ⟨69819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum403 (mem349 Elkies28.K28Z022.datum403 hm1) ⟨69820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum404 (mem349 Elkies28.K28Z022.datum404 hm2) ⟨69821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145289

namespace Row145290
local instance : Fact (Nat.Prime 882047) := ⟨Elkies28.K28Z022.datum412.prime⟩
noncomputable def split : SplitData 882047 where
  t0 := Elkies28.K28Z022.datum412.translatedRoot
  t1 := Elkies28.K28Z022.datum413.translatedRoot
  t2 := Elkies28.K28Z022.datum414.translatedRoot
  exponent := Elkies28.K28Z022.datum412.exponent
  root0 := Elkies28.K28Z022.datum412.root
  root1 := Elkies28.K28Z022.datum413.root
  root2 := Elkies28.K28Z022.datum414.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69829, by decide⟩ ⟨69830, by decide⟩ ⟨69831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145290) = [(69829, 2), (69830, 2), (69831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum412 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum413 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum414 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum412 (mem349 Elkies28.K28Z022.datum412 hm0) ⟨69829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum413 (mem349 Elkies28.K28Z022.datum413 hm1) ⟨69830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum414 (mem349 Elkies28.K28Z022.datum414 hm2) ⟨69831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145290

namespace Row145291
local instance : Fact (Nat.Prime 882103) := ⟨Elkies28.K28Z022.datum417.prime⟩
noncomputable def split : SplitData 882103 where
  t0 := Elkies28.K28Z022.datum417.translatedRoot
  t1 := Elkies28.K28Z022.datum418.translatedRoot
  t2 := Elkies28.K28Z022.datum419.translatedRoot
  exponent := Elkies28.K28Z022.datum417.exponent
  root0 := Elkies28.K28Z022.datum417.root
  root1 := Elkies28.K28Z022.datum418.root
  root2 := Elkies28.K28Z022.datum419.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69834, by decide⟩ ⟨69835, by decide⟩ ⟨69836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145291) = [(69834, 2), (69835, 2), (69836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum417 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum418 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum419 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum417 (mem349 Elkies28.K28Z022.datum417 hm0) ⟨69834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum418 (mem349 Elkies28.K28Z022.datum418 hm1) ⟨69835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum419 (mem349 Elkies28.K28Z022.datum419 hm2) ⟨69836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145291

namespace Row145292
local instance : Fact (Nat.Prime 882247) := ⟨Elkies28.K28Z022.datum425.prime⟩
noncomputable def split : SplitData 882247 where
  t0 := Elkies28.K28Z022.datum425.translatedRoot
  t1 := Elkies28.K28Z022.datum426.translatedRoot
  t2 := Elkies28.K28Z022.datum427.translatedRoot
  exponent := Elkies28.K28Z022.datum425.exponent
  root0 := Elkies28.K28Z022.datum425.root
  root1 := Elkies28.K28Z022.datum426.root
  root2 := Elkies28.K28Z022.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69842, by decide⟩ ⟨69843, by decide⟩ ⟨69844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145292) = [(69842, 2), (69843, 2), (69844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum425 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum426 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum427 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum425 (mem349 Elkies28.K28Z022.datum425 hm0) ⟨69842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum426 (mem349 Elkies28.K28Z022.datum426 hm1) ⟨69843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum427 (mem349 Elkies28.K28Z022.datum427 hm2) ⟨69844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145292

namespace Row145293
local instance : Fact (Nat.Prime 882491) := ⟨Elkies28.K28Z022.datum435.prime⟩
noncomputable def split : SplitData 882491 where
  t0 := Elkies28.K28Z022.datum435.translatedRoot
  t1 := Elkies28.K28Z022.datum436.translatedRoot
  t2 := Elkies28.K28Z022.datum437.translatedRoot
  exponent := Elkies28.K28Z022.datum435.exponent
  root0 := Elkies28.K28Z022.datum435.root
  root1 := Elkies28.K28Z022.datum436.root
  root2 := Elkies28.K28Z022.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69852, by decide⟩ ⟨69853, by decide⟩ ⟨69854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145293) = [(69852, 2), (69853, 2), (69854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum435 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum436 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum437 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum435 (mem349 Elkies28.K28Z022.datum435 hm0) ⟨69852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum436 (mem349 Elkies28.K28Z022.datum436 hm1) ⟨69853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum437 (mem349 Elkies28.K28Z022.datum437 hm2) ⟨69854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145293

namespace Row145294
local instance : Fact (Nat.Prime 882593) := ⟨Elkies28.K28Z022.datum441.prime⟩
noncomputable def split : SplitData 882593 where
  t0 := Elkies28.K28Z022.datum441.translatedRoot
  t1 := Elkies28.K28Z022.datum442.translatedRoot
  t2 := Elkies28.K28Z022.datum443.translatedRoot
  exponent := Elkies28.K28Z022.datum441.exponent
  root0 := Elkies28.K28Z022.datum441.root
  root1 := Elkies28.K28Z022.datum442.root
  root2 := Elkies28.K28Z022.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69858, by decide⟩ ⟨69859, by decide⟩ ⟨69860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145294) = [(69858, 2), (69859, 2), (69860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum441 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum442 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum443 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum441 (mem349 Elkies28.K28Z022.datum441 hm0) ⟨69858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum442 (mem349 Elkies28.K28Z022.datum442 hm1) ⟨69859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum443 (mem349 Elkies28.K28Z022.datum443 hm2) ⟨69860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145294

namespace Row145295
local instance : Fact (Nat.Prime 882727) := ⟨Elkies28.K28Z022.datum449.prime⟩
noncomputable def split : SplitData 882727 where
  t0 := Elkies28.K28Z022.datum449.translatedRoot
  t1 := Elkies28.K28Z022.datum450.translatedRoot
  t2 := Elkies28.K28Z022.datum451.translatedRoot
  exponent := Elkies28.K28Z022.datum449.exponent
  root0 := Elkies28.K28Z022.datum449.root
  root1 := Elkies28.K28Z022.datum450.root
  root2 := Elkies28.K28Z022.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69866, by decide⟩ ⟨69867, by decide⟩ ⟨69868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145295) = [(69866, 2), (69867, 2), (69868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum449 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum450 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum451 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum449 (mem349 Elkies28.K28Z022.datum449 hm0) ⟨69866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum450 (mem349 Elkies28.K28Z022.datum450 hm1) ⟨69867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum451 (mem349 Elkies28.K28Z022.datum451 hm2) ⟨69868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145295

namespace Row145296
local instance : Fact (Nat.Prime 882913) := ⟨Elkies28.K28Z022.datum460.prime⟩
noncomputable def split : SplitData 882913 where
  t0 := Elkies28.K28Z022.datum460.translatedRoot
  t1 := Elkies28.K28Z022.datum461.translatedRoot
  t2 := Elkies28.K28Z022.datum462.translatedRoot
  exponent := Elkies28.K28Z022.datum460.exponent
  root0 := Elkies28.K28Z022.datum460.root
  root1 := Elkies28.K28Z022.datum461.root
  root2 := Elkies28.K28Z022.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69877, by decide⟩ ⟨69878, by decide⟩ ⟨69879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145296) = [(69877, 2), (69878, 2), (69879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum460 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum461 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum462 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum460 (mem349 Elkies28.K28Z022.datum460 hm0) ⟨69877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum461 (mem349 Elkies28.K28Z022.datum461 hm1) ⟨69878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum462 (mem349 Elkies28.K28Z022.datum462 hm2) ⟨69879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145296

namespace Row145297
local instance : Fact (Nat.Prime 882961) := ⟨Elkies28.K28Z022.datum465.prime⟩
noncomputable def split : SplitData 882961 where
  t0 := Elkies28.K28Z022.datum465.translatedRoot
  t1 := Elkies28.K28Z022.datum466.translatedRoot
  t2 := Elkies28.K28Z022.datum467.translatedRoot
  exponent := Elkies28.K28Z022.datum465.exponent
  root0 := Elkies28.K28Z022.datum465.root
  root1 := Elkies28.K28Z022.datum466.root
  root2 := Elkies28.K28Z022.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69882, by decide⟩ ⟨69883, by decide⟩ ⟨69884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145297) = [(69882, 2), (69883, 2), (69884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum465 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum466 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum467 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum465 (mem349 Elkies28.K28Z022.datum465 hm0) ⟨69882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum466 (mem349 Elkies28.K28Z022.datum466 hm1) ⟨69883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum467 (mem349 Elkies28.K28Z022.datum467 hm2) ⟨69884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145297

namespace Row145298
local instance : Fact (Nat.Prime 882967) := ⟨Elkies28.K28Z022.datum468.prime⟩
noncomputable def split : SplitData 882967 where
  t0 := Elkies28.K28Z022.datum468.translatedRoot
  t1 := Elkies28.K28Z022.datum469.translatedRoot
  t2 := Elkies28.K28Z022.datum470.translatedRoot
  exponent := Elkies28.K28Z022.datum468.exponent
  root0 := Elkies28.K28Z022.datum468.root
  root1 := Elkies28.K28Z022.datum469.root
  root2 := Elkies28.K28Z022.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69885, by decide⟩ ⟨69886, by decide⟩ ⟨69887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145298) = [(69885, 2), (69886, 2), (69887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum468 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum469 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum470 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum468 (mem349 Elkies28.K28Z022.datum468 hm0) ⟨69885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum469 (mem349 Elkies28.K28Z022.datum469 hm1) ⟨69886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum470 (mem349 Elkies28.K28Z022.datum470 hm2) ⟨69887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145298

namespace Row145299
local instance : Fact (Nat.Prime 883093) := ⟨Elkies28.K28Z022.datum474.prime⟩
noncomputable def split : SplitData 883093 where
  t0 := Elkies28.K28Z022.datum474.translatedRoot
  t1 := Elkies28.K28Z022.datum475.translatedRoot
  t2 := Elkies28.K28Z022.datum476.translatedRoot
  exponent := Elkies28.K28Z022.datum474.exponent
  root0 := Elkies28.K28Z022.datum474.root
  root1 := Elkies28.K28Z022.datum475.root
  root2 := Elkies28.K28Z022.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69891, by decide⟩ ⟨69892, by decide⟩ ⟨69893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145299) = [(69891, 2), (69892, 2), (69893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum474 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum475 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum476 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum474 (mem349 Elkies28.K28Z022.datum474 hm0) ⟨69891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum475 (mem349 Elkies28.K28Z022.datum475 hm1) ⟨69892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum476 (mem349 Elkies28.K28Z022.datum476 hm2) ⟨69893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145299

namespace Row145300
local instance : Fact (Nat.Prime 883229) := ⟨Elkies28.K28Z022.datum482.prime⟩
noncomputable def split : SplitData 883229 where
  t0 := Elkies28.K28Z022.datum482.translatedRoot
  t1 := Elkies28.K28Z022.datum483.translatedRoot
  t2 := Elkies28.K28Z022.datum484.translatedRoot
  exponent := Elkies28.K28Z022.datum482.exponent
  root0 := Elkies28.K28Z022.datum482.root
  root1 := Elkies28.K28Z022.datum483.root
  root2 := Elkies28.K28Z022.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69899, by decide⟩ ⟨69900, by decide⟩ ⟨69901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145300) = [(69899, 2), (69900, 2), (69901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum482 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum483 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum484 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum482 (mem349 Elkies28.K28Z022.datum482 hm0) ⟨69899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum483 (mem349 Elkies28.K28Z022.datum483 hm1) ⟨69900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum484 (mem349 Elkies28.K28Z022.datum484 hm2) ⟨69901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145300

namespace Row145301
local instance : Fact (Nat.Prime 883241) := ⟨Elkies28.K28Z022.datum487.prime⟩
noncomputable def split : SplitData 883241 where
  t0 := Elkies28.K28Z022.datum487.translatedRoot
  t1 := Elkies28.K28Z022.datum488.translatedRoot
  t2 := Elkies28.K28Z022.datum489.translatedRoot
  exponent := Elkies28.K28Z022.datum487.exponent
  root0 := Elkies28.K28Z022.datum487.root
  root1 := Elkies28.K28Z022.datum488.root
  root2 := Elkies28.K28Z022.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69904, by decide⟩ ⟨69905, by decide⟩ ⟨69906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145301) = [(69904, 2), (69905, 2), (69906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum487 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum488 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum489 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum487 (mem349 Elkies28.K28Z022.datum487 hm0) ⟨69904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum488 (mem349 Elkies28.K28Z022.datum488 hm1) ⟨69905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum489 (mem349 Elkies28.K28Z022.datum489 hm2) ⟨69906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145301

namespace Row145302
local instance : Fact (Nat.Prime 883249) := ⟨Elkies28.K28Z022.datum490.prime⟩
noncomputable def split : SplitData 883249 where
  t0 := Elkies28.K28Z022.datum490.translatedRoot
  t1 := Elkies28.K28Z022.datum491.translatedRoot
  t2 := Elkies28.K28Z022.datum492.translatedRoot
  exponent := Elkies28.K28Z022.datum490.exponent
  root0 := Elkies28.K28Z022.datum490.root
  root1 := Elkies28.K28Z022.datum491.root
  root2 := Elkies28.K28Z022.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69907, by decide⟩ ⟨69908, by decide⟩ ⟨69909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145302) = [(69907, 2), (69908, 2), (69909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum490 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum491 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum492 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum490 (mem349 Elkies28.K28Z022.datum490 hm0) ⟨69907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum491 (mem349 Elkies28.K28Z022.datum491 hm1) ⟨69908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum492 (mem349 Elkies28.K28Z022.datum492 hm2) ⟨69909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145302

namespace Row145303
local instance : Fact (Nat.Prime 883273) := ⟨Elkies28.K28Z022.datum493.prime⟩
noncomputable def split : SplitData 883273 where
  t0 := Elkies28.K28Z022.datum493.translatedRoot
  t1 := Elkies28.K28Z022.datum494.translatedRoot
  t2 := Elkies28.K28Z022.datum495.translatedRoot
  exponent := Elkies28.K28Z022.datum493.exponent
  root0 := Elkies28.K28Z022.datum493.root
  root1 := Elkies28.K28Z022.datum494.root
  root2 := Elkies28.K28Z022.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69910, by decide⟩ ⟨69911, by decide⟩ ⟨69912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145303) = [(69910, 2), (69911, 2), (69912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum493 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum494 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum495 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum493 (mem349 Elkies28.K28Z022.datum493 hm0) ⟨69910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum494 (mem349 Elkies28.K28Z022.datum494 hm1) ⟨69911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum495 (mem349 Elkies28.K28Z022.datum495 hm2) ⟨69912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145303

namespace Row145304
local instance : Fact (Nat.Prime 883423) := ⟨Elkies28.K28Z022.datum501.prime⟩
noncomputable def split : SplitData 883423 where
  t0 := Elkies28.K28Z022.datum501.translatedRoot
  t1 := Elkies28.K28Z022.datum502.translatedRoot
  t2 := Elkies28.K28Z022.datum503.translatedRoot
  exponent := Elkies28.K28Z022.datum501.exponent
  root0 := Elkies28.K28Z022.datum501.root
  root1 := Elkies28.K28Z022.datum502.root
  root2 := Elkies28.K28Z022.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69918, by decide⟩ ⟨69919, by decide⟩ ⟨69920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145304) = [(69918, 2), (69919, 2), (69920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum501 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum502 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum503 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum501 (mem349 Elkies28.K28Z022.datum501 hm0) ⟨69918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum502 (mem349 Elkies28.K28Z022.datum502 hm1) ⟨69919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum503 (mem349 Elkies28.K28Z022.datum503 hm2) ⟨69920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145304

namespace Row145305
local instance : Fact (Nat.Prime 883433) := ⟨Elkies28.K28Z022.datum505.prime⟩
noncomputable def split : SplitData 883433 where
  t0 := Elkies28.K28Z022.datum505.translatedRoot
  t1 := Elkies28.K28Z022.datum506.translatedRoot
  t2 := Elkies28.K28Z022.datum507.translatedRoot
  exponent := Elkies28.K28Z022.datum505.exponent
  root0 := Elkies28.K28Z022.datum505.root
  root1 := Elkies28.K28Z022.datum506.root
  root2 := Elkies28.K28Z022.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69922, by decide⟩ ⟨69923, by decide⟩ ⟨69924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145305) = [(69922, 2), (69923, 2), (69924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum505 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum506 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum507 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum505 (mem349 Elkies28.K28Z022.datum505 hm0) ⟨69922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum506 (mem349 Elkies28.K28Z022.datum506 hm1) ⟨69923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum507 (mem349 Elkies28.K28Z022.datum507 hm2) ⟨69924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145305

namespace Row145306
local instance : Fact (Nat.Prime 883579) := ⟨Elkies28.K28Z022.datum513.prime⟩
noncomputable def split : SplitData 883579 where
  t0 := Elkies28.K28Z022.datum513.translatedRoot
  t1 := Elkies28.K28Z022.datum514.translatedRoot
  t2 := Elkies28.K28Z022.datum515.translatedRoot
  exponent := Elkies28.K28Z022.datum513.exponent
  root0 := Elkies28.K28Z022.datum513.root
  root1 := Elkies28.K28Z022.datum514.root
  root2 := Elkies28.K28Z022.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69930, by decide⟩ ⟨69931, by decide⟩ ⟨69932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145306) = [(69930, 2), (69931, 2), (69932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum513 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum514 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum515 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum513 (mem349 Elkies28.K28Z022.datum513 hm0) ⟨69930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum514 (mem349 Elkies28.K28Z022.datum514 hm1) ⟨69931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum515 (mem349 Elkies28.K28Z022.datum515 hm2) ⟨69932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145306

namespace Row145307
local instance : Fact (Nat.Prime 883639) := ⟨Elkies28.K28Z022.datum518.prime⟩
noncomputable def split : SplitData 883639 where
  t0 := Elkies28.K28Z022.datum518.translatedRoot
  t1 := Elkies28.K28Z022.datum519.translatedRoot
  t2 := Elkies28.K28Z022.datum520.translatedRoot
  exponent := Elkies28.K28Z022.datum518.exponent
  root0 := Elkies28.K28Z022.datum518.root
  root1 := Elkies28.K28Z022.datum519.root
  root2 := Elkies28.K28Z022.datum520.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69935, by decide⟩ ⟨69936, by decide⟩ ⟨69937, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145307) = [(69935, 2), (69936, 2), (69937, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum518 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum519 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum520 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum518 (mem349 Elkies28.K28Z022.datum518 hm0) ⟨69935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum519 (mem349 Elkies28.K28Z022.datum519 hm1) ⟨69936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum520 (mem349 Elkies28.K28Z022.datum520 hm2) ⟨69937, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145307

namespace Row145308
local instance : Fact (Nat.Prime 883703) := ⟨Elkies28.K28Z022.datum525.prime⟩
noncomputable def split : SplitData 883703 where
  t0 := Elkies28.K28Z022.datum525.translatedRoot
  t1 := Elkies28.K28Z022.datum526.translatedRoot
  t2 := Elkies28.K28Z022.datum527.translatedRoot
  exponent := Elkies28.K28Z022.datum525.exponent
  root0 := Elkies28.K28Z022.datum525.root
  root1 := Elkies28.K28Z022.datum526.root
  root2 := Elkies28.K28Z022.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69942, by decide⟩ ⟨69943, by decide⟩ ⟨69944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145308) = [(69942, 2), (69943, 2), (69944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum525 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum526 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum527 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum525 (mem349 Elkies28.K28Z022.datum525 hm0) ⟨69942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum526 (mem349 Elkies28.K28Z022.datum526 hm1) ⟨69943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum527 (mem349 Elkies28.K28Z022.datum527 hm2) ⟨69944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145308

namespace Row145309
local instance : Fact (Nat.Prime 883877) := ⟨Elkies28.K28Z022.datum535.prime⟩
noncomputable def split : SplitData 883877 where
  t0 := Elkies28.K28Z022.datum535.translatedRoot
  t1 := Elkies28.K28Z022.datum536.translatedRoot
  t2 := Elkies28.K28Z022.datum537.translatedRoot
  exponent := Elkies28.K28Z022.datum535.exponent
  root0 := Elkies28.K28Z022.datum535.root
  root1 := Elkies28.K28Z022.datum536.root
  root2 := Elkies28.K28Z022.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69952, by decide⟩ ⟨69953, by decide⟩ ⟨69954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145309) = [(69952, 2), (69953, 2), (69954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum535 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum536 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum537 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum535 (mem349 Elkies28.K28Z022.datum535 hm0) ⟨69952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum536 (mem349 Elkies28.K28Z022.datum536 hm1) ⟨69953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum537 (mem349 Elkies28.K28Z022.datum537 hm2) ⟨69954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145309

namespace Row145310
local instance : Fact (Nat.Prime 883973) := ⟨Elkies28.K28Z022.datum541.prime⟩
noncomputable def split : SplitData 883973 where
  t0 := Elkies28.K28Z022.datum541.translatedRoot
  t1 := Elkies28.K28Z022.datum542.translatedRoot
  t2 := Elkies28.K28Z022.datum543.translatedRoot
  exponent := Elkies28.K28Z022.datum541.exponent
  root0 := Elkies28.K28Z022.datum541.root
  root1 := Elkies28.K28Z022.datum542.root
  root2 := Elkies28.K28Z022.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69958, by decide⟩ ⟨69959, by decide⟩ ⟨69960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145310) = [(69958, 2), (69959, 2), (69960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum541 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum542 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum543 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum541 (mem349 Elkies28.K28Z022.datum541 hm0) ⟨69958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum542 (mem349 Elkies28.K28Z022.datum542 hm1) ⟨69959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum543 (mem349 Elkies28.K28Z022.datum543 hm2) ⟨69960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145310

namespace Row145311
local instance : Fact (Nat.Prime 884183) := ⟨Elkies28.K28Z022.datum552.prime⟩
noncomputable def split : SplitData 884183 where
  t0 := Elkies28.K28Z022.datum552.translatedRoot
  t1 := Elkies28.K28Z022.datum553.translatedRoot
  t2 := Elkies28.K28Z022.datum554.translatedRoot
  exponent := Elkies28.K28Z022.datum552.exponent
  root0 := Elkies28.K28Z022.datum552.root
  root1 := Elkies28.K28Z022.datum553.root
  root2 := Elkies28.K28Z022.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69969, by decide⟩ ⟨69970, by decide⟩ ⟨69971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145311) = [(69969, 2), (69970, 2), (69971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum552 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum553 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum554 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum552 (mem349 Elkies28.K28Z022.datum552 hm0) ⟨69969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum553 (mem349 Elkies28.K28Z022.datum553 hm1) ⟨69970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum554 (mem349 Elkies28.K28Z022.datum554 hm2) ⟨69971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145311

namespace Row145312
local instance : Fact (Nat.Prime 884293) := ⟨Elkies28.K28Z022.datum557.prime⟩
noncomputable def split : SplitData 884293 where
  t0 := Elkies28.K28Z022.datum557.translatedRoot
  t1 := Elkies28.K28Z022.datum558.translatedRoot
  t2 := Elkies28.K28Z022.datum559.translatedRoot
  exponent := Elkies28.K28Z022.datum557.exponent
  root0 := Elkies28.K28Z022.datum557.root
  root1 := Elkies28.K28Z022.datum558.root
  root2 := Elkies28.K28Z022.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69974, by decide⟩ ⟨69975, by decide⟩ ⟨69976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145312) = [(69974, 2), (69975, 2), (69976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum557 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum558 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum559 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum557 (mem349 Elkies28.K28Z022.datum557 hm0) ⟨69974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum558 (mem349 Elkies28.K28Z022.datum558 hm1) ⟨69975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum559 (mem349 Elkies28.K28Z022.datum559 hm2) ⟨69976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145312

namespace Row145313
local instance : Fact (Nat.Prime 884341) := ⟨Elkies28.K28Z022.datum563.prime⟩
noncomputable def split : SplitData 884341 where
  t0 := Elkies28.K28Z022.datum563.translatedRoot
  t1 := Elkies28.K28Z022.datum564.translatedRoot
  t2 := Elkies28.K28Z022.datum565.translatedRoot
  exponent := Elkies28.K28Z022.datum563.exponent
  root0 := Elkies28.K28Z022.datum563.root
  root1 := Elkies28.K28Z022.datum564.root
  root2 := Elkies28.K28Z022.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69980, by decide⟩ ⟨69981, by decide⟩ ⟨69982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145313) = [(69980, 2), (69981, 2), (69982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum563 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum564 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum565 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum563 (mem349 Elkies28.K28Z022.datum563 hm0) ⟨69980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum564 (mem349 Elkies28.K28Z022.datum564 hm1) ⟨69981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum565 (mem349 Elkies28.K28Z022.datum565 hm2) ⟨69982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145313

namespace Row145314
local instance : Fact (Nat.Prime 884423) := ⟨Elkies28.K28Z022.datum571.prime⟩
noncomputable def split : SplitData 884423 where
  t0 := Elkies28.K28Z022.datum571.translatedRoot
  t1 := Elkies28.K28Z022.datum572.translatedRoot
  t2 := Elkies28.K28Z022.datum573.translatedRoot
  exponent := Elkies28.K28Z022.datum571.exponent
  root0 := Elkies28.K28Z022.datum571.root
  root1 := Elkies28.K28Z022.datum572.root
  root2 := Elkies28.K28Z022.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69988, by decide⟩ ⟨69989, by decide⟩ ⟨69990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145314) = [(69988, 2), (69989, 2), (69990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum571 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum572 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum573 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum571 (mem349 Elkies28.K28Z022.datum571 hm0) ⟨69988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum572 (mem349 Elkies28.K28Z022.datum572 hm1) ⟨69989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum573 (mem349 Elkies28.K28Z022.datum573 hm2) ⟨69990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145314

namespace Row145315
local instance : Fact (Nat.Prime 884483) := ⟨Elkies28.K28Z022.datum576.prime⟩
noncomputable def split : SplitData 884483 where
  t0 := Elkies28.K28Z022.datum576.translatedRoot
  t1 := Elkies28.K28Z022.datum577.translatedRoot
  t2 := Elkies28.K28Z022.datum578.translatedRoot
  exponent := Elkies28.K28Z022.datum576.exponent
  root0 := Elkies28.K28Z022.datum576.root
  root1 := Elkies28.K28Z022.datum577.root
  root2 := Elkies28.K28Z022.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69993, by decide⟩ ⟨69994, by decide⟩ ⟨69995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145315) = [(69993, 2), (69994, 2), (69995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum576 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum577 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum578 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum576 (mem349 Elkies28.K28Z022.datum576 hm0) ⟨69993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum577 (mem349 Elkies28.K28Z022.datum577 hm1) ⟨69994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum578 (mem349 Elkies28.K28Z022.datum578 hm2) ⟨69995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145315

namespace Row145316
local instance : Fact (Nat.Prime 884579) := ⟨Elkies28.K28Z022.datum582.prime⟩
noncomputable def split : SplitData 884579 where
  t0 := Elkies28.K28Z022.datum582.translatedRoot
  t1 := Elkies28.K28Z022.datum583.translatedRoot
  t2 := Elkies28.K28Z022.datum584.translatedRoot
  exponent := Elkies28.K28Z022.datum582.exponent
  root0 := Elkies28.K28Z022.datum582.root
  root1 := Elkies28.K28Z022.datum583.root
  root2 := Elkies28.K28Z022.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69999, by decide⟩ ⟨70000, by decide⟩ ⟨70001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145316) = [(69999, 2), (70000, 2), (70001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum582 ∈ Elkies28.K28C349.rawData := by simp [Elkies28.K28C349.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum583 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum584 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum582 (mem349 Elkies28.K28Z022.datum582 hm0) ⟨69999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum583 (mem350 Elkies28.K28Z022.datum583 hm1) ⟨70000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum584 (mem350 Elkies28.K28Z022.datum584 hm2) ⟨70001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145316

namespace Row145317
local instance : Fact (Nat.Prime 884593) := ⟨Elkies28.K28Z022.datum586.prime⟩
noncomputable def split : SplitData 884593 where
  t0 := Elkies28.K28Z022.datum586.translatedRoot
  t1 := Elkies28.K28Z022.datum587.translatedRoot
  t2 := Elkies28.K28Z022.datum588.translatedRoot
  exponent := Elkies28.K28Z022.datum586.exponent
  root0 := Elkies28.K28Z022.datum586.root
  root1 := Elkies28.K28Z022.datum587.root
  root2 := Elkies28.K28Z022.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70003, by decide⟩ ⟨70004, by decide⟩ ⟨70005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145317) = [(70003, 2), (70004, 2), (70005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum586 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum587 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum588 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum586 (mem350 Elkies28.K28Z022.datum586 hm0) ⟨70003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum587 (mem350 Elkies28.K28Z022.datum587 hm1) ⟨70004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum588 (mem350 Elkies28.K28Z022.datum588 hm2) ⟨70005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145317

namespace Row145318
local instance : Fact (Nat.Prime 884827) := ⟨Elkies28.K28Z022.datum595.prime⟩
noncomputable def split : SplitData 884827 where
  t0 := Elkies28.K28Z022.datum595.translatedRoot
  t1 := Elkies28.K28Z022.datum596.translatedRoot
  t2 := Elkies28.K28Z022.datum597.translatedRoot
  exponent := Elkies28.K28Z022.datum595.exponent
  root0 := Elkies28.K28Z022.datum595.root
  root1 := Elkies28.K28Z022.datum596.root
  root2 := Elkies28.K28Z022.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70012, by decide⟩ ⟨70013, by decide⟩ ⟨70014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145318) = [(70012, 2), (70013, 2), (70014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum595 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum596 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum597 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum595 (mem350 Elkies28.K28Z022.datum595 hm0) ⟨70012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum596 (mem350 Elkies28.K28Z022.datum596 hm1) ⟨70013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum597 (mem350 Elkies28.K28Z022.datum597 hm2) ⟨70014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145318

namespace Row145319
local instance : Fact (Nat.Prime 884831) := ⟨Elkies28.K28Z022.datum598.prime⟩
noncomputable def split : SplitData 884831 where
  t0 := Elkies28.K28Z022.datum598.translatedRoot
  t1 := Elkies28.K28Z022.datum599.translatedRoot
  t2 := Elkies28.K28Z022.datum600.translatedRoot
  exponent := Elkies28.K28Z022.datum598.exponent
  root0 := Elkies28.K28Z022.datum598.root
  root1 := Elkies28.K28Z022.datum599.root
  root2 := Elkies28.K28Z022.datum600.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70015, by decide⟩ ⟨70016, by decide⟩ ⟨70017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145319) = [(70015, 2), (70016, 2), (70017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum598 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum599 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum600 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum598 (mem350 Elkies28.K28Z022.datum598 hm0) ⟨70015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum599 (mem350 Elkies28.K28Z022.datum599 hm1) ⟨70016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum600 (mem350 Elkies28.K28Z022.datum600 hm2) ⟨70017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145319

namespace Row145320
local instance : Fact (Nat.Prime 884899) := ⟨Elkies28.K28Z022.datum603.prime⟩
noncomputable def split : SplitData 884899 where
  t0 := Elkies28.K28Z022.datum603.translatedRoot
  t1 := Elkies28.K28Z022.datum604.translatedRoot
  t2 := Elkies28.K28Z022.datum605.translatedRoot
  exponent := Elkies28.K28Z022.datum603.exponent
  root0 := Elkies28.K28Z022.datum603.root
  root1 := Elkies28.K28Z022.datum604.root
  root2 := Elkies28.K28Z022.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70020, by decide⟩ ⟨70021, by decide⟩ ⟨70022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145320) = [(70020, 2), (70021, 2), (70022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum603 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum604 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum605 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum603 (mem350 Elkies28.K28Z022.datum603 hm0) ⟨70020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum604 (mem350 Elkies28.K28Z022.datum604 hm1) ⟨70021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum605 (mem350 Elkies28.K28Z022.datum605 hm2) ⟨70022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145320

namespace Row145321
local instance : Fact (Nat.Prime 884951) := ⟨Elkies28.K28Z022.datum607.prime⟩
noncomputable def split : SplitData 884951 where
  t0 := Elkies28.K28Z022.datum607.translatedRoot
  t1 := Elkies28.K28Z022.datum608.translatedRoot
  t2 := Elkies28.K28Z022.datum609.translatedRoot
  exponent := Elkies28.K28Z022.datum607.exponent
  root0 := Elkies28.K28Z022.datum607.root
  root1 := Elkies28.K28Z022.datum608.root
  root2 := Elkies28.K28Z022.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70024, by decide⟩ ⟨70025, by decide⟩ ⟨70026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145321) = [(70024, 2), (70025, 2), (70026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum607 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum608 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum609 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum607 (mem350 Elkies28.K28Z022.datum607 hm0) ⟨70024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum608 (mem350 Elkies28.K28Z022.datum608 hm1) ⟨70025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum609 (mem350 Elkies28.K28Z022.datum609 hm2) ⟨70026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145321

namespace Row145322
local instance : Fact (Nat.Prime 884959) := ⟨Elkies28.K28Z022.datum610.prime⟩
noncomputable def split : SplitData 884959 where
  t0 := Elkies28.K28Z022.datum610.translatedRoot
  t1 := Elkies28.K28Z022.datum611.translatedRoot
  t2 := Elkies28.K28Z022.datum612.translatedRoot
  exponent := Elkies28.K28Z022.datum610.exponent
  root0 := Elkies28.K28Z022.datum610.root
  root1 := Elkies28.K28Z022.datum611.root
  root2 := Elkies28.K28Z022.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70027, by decide⟩ ⟨70028, by decide⟩ ⟨70029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145322) = [(70027, 2), (70028, 2), (70029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum610 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum611 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum612 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum610 (mem350 Elkies28.K28Z022.datum610 hm0) ⟨70027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum611 (mem350 Elkies28.K28Z022.datum611 hm1) ⟨70028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum612 (mem350 Elkies28.K28Z022.datum612 hm2) ⟨70029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145322

namespace Row145323
local instance : Fact (Nat.Prime 885023) := ⟨Elkies28.K28Z022.datum616.prime⟩
noncomputable def split : SplitData 885023 where
  t0 := Elkies28.K28Z022.datum616.translatedRoot
  t1 := Elkies28.K28Z022.datum617.translatedRoot
  t2 := Elkies28.K28Z022.datum618.translatedRoot
  exponent := Elkies28.K28Z022.datum616.exponent
  root0 := Elkies28.K28Z022.datum616.root
  root1 := Elkies28.K28Z022.datum617.root
  root2 := Elkies28.K28Z022.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70033, by decide⟩ ⟨70034, by decide⟩ ⟨70035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145323) = [(70033, 2), (70034, 2), (70035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum616 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum617 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum618 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum616 (mem350 Elkies28.K28Z022.datum616 hm0) ⟨70033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum617 (mem350 Elkies28.K28Z022.datum617 hm1) ⟨70034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum618 (mem350 Elkies28.K28Z022.datum618 hm2) ⟨70035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145323

namespace Row145324
local instance : Fact (Nat.Prime 885083) := ⟨Elkies28.K28Z022.datum621.prime⟩
noncomputable def split : SplitData 885083 where
  t0 := Elkies28.K28Z022.datum621.translatedRoot
  t1 := Elkies28.K28Z022.datum622.translatedRoot
  t2 := Elkies28.K28Z022.datum623.translatedRoot
  exponent := Elkies28.K28Z022.datum621.exponent
  root0 := Elkies28.K28Z022.datum621.root
  root1 := Elkies28.K28Z022.datum622.root
  root2 := Elkies28.K28Z022.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70038, by decide⟩ ⟨70039, by decide⟩ ⟨70040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145324) = [(70038, 2), (70039, 2), (70040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum621 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum622 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum623 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum621 (mem350 Elkies28.K28Z022.datum621 hm0) ⟨70038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum622 (mem350 Elkies28.K28Z022.datum622 hm1) ⟨70039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum623 (mem350 Elkies28.K28Z022.datum623 hm2) ⟨70040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145324

namespace Row145325
local instance : Fact (Nat.Prime 885107) := ⟨Elkies28.K28Z022.datum626.prime⟩
noncomputable def split : SplitData 885107 where
  t0 := Elkies28.K28Z022.datum626.translatedRoot
  t1 := Elkies28.K28Z022.datum627.translatedRoot
  t2 := Elkies28.K28Z022.datum628.translatedRoot
  exponent := Elkies28.K28Z022.datum626.exponent
  root0 := Elkies28.K28Z022.datum626.root
  root1 := Elkies28.K28Z022.datum627.root
  root2 := Elkies28.K28Z022.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70043, by decide⟩ ⟨70044, by decide⟩ ⟨70045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145325) = [(70043, 2), (70044, 2), (70045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum626 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum627 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum628 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum626 (mem350 Elkies28.K28Z022.datum626 hm0) ⟨70043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum627 (mem350 Elkies28.K28Z022.datum627 hm1) ⟨70044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum628 (mem350 Elkies28.K28Z022.datum628 hm2) ⟨70045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145325

namespace Row145326
local instance : Fact (Nat.Prime 885127) := ⟨Elkies28.K28Z022.datum629.prime⟩
noncomputable def split : SplitData 885127 where
  t0 := Elkies28.K28Z022.datum629.translatedRoot
  t1 := Elkies28.K28Z022.datum630.translatedRoot
  t2 := Elkies28.K28Z022.datum631.translatedRoot
  exponent := Elkies28.K28Z022.datum629.exponent
  root0 := Elkies28.K28Z022.datum629.root
  root1 := Elkies28.K28Z022.datum630.root
  root2 := Elkies28.K28Z022.datum631.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70046, by decide⟩ ⟨70047, by decide⟩ ⟨70048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145326) = [(70046, 2), (70047, 2), (70048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum629 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum630 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum631 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum629 (mem350 Elkies28.K28Z022.datum629 hm0) ⟨70046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum630 (mem350 Elkies28.K28Z022.datum630 hm1) ⟨70047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum631 (mem350 Elkies28.K28Z022.datum631 hm2) ⟨70048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145326

namespace Row145327
local instance : Fact (Nat.Prime 885161) := ⟨Elkies28.K28Z022.datum633.prime⟩
noncomputable def split : SplitData 885161 where
  t0 := Elkies28.K28Z022.datum633.translatedRoot
  t1 := Elkies28.K28Z022.datum634.translatedRoot
  t2 := Elkies28.K28Z022.datum635.translatedRoot
  exponent := Elkies28.K28Z022.datum633.exponent
  root0 := Elkies28.K28Z022.datum633.root
  root1 := Elkies28.K28Z022.datum634.root
  root2 := Elkies28.K28Z022.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70050, by decide⟩ ⟨70051, by decide⟩ ⟨70052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145327) = [(70050, 2), (70051, 2), (70052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum633 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum634 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum635 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum633 (mem350 Elkies28.K28Z022.datum633 hm0) ⟨70050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum634 (mem350 Elkies28.K28Z022.datum634 hm1) ⟨70051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum635 (mem350 Elkies28.K28Z022.datum635 hm2) ⟨70052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145327

namespace Row145328
local instance : Fact (Nat.Prime 885223) := ⟨Elkies28.K28Z022.datum638.prime⟩
noncomputable def split : SplitData 885223 where
  t0 := Elkies28.K28Z022.datum638.translatedRoot
  t1 := Elkies28.K28Z022.datum639.translatedRoot
  t2 := Elkies28.K28Z022.datum640.translatedRoot
  exponent := Elkies28.K28Z022.datum638.exponent
  root0 := Elkies28.K28Z022.datum638.root
  root1 := Elkies28.K28Z022.datum639.root
  root2 := Elkies28.K28Z022.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70055, by decide⟩ ⟨70056, by decide⟩ ⟨70057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145328) = [(70055, 2), (70056, 2), (70057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum638 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum639 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum640 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum638 (mem350 Elkies28.K28Z022.datum638 hm0) ⟨70055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum639 (mem350 Elkies28.K28Z022.datum639 hm1) ⟨70056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum640 (mem350 Elkies28.K28Z022.datum640 hm2) ⟨70057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145328

namespace Row145329
local instance : Fact (Nat.Prime 885233) := ⟨Elkies28.K28Z022.datum641.prime⟩
noncomputable def split : SplitData 885233 where
  t0 := Elkies28.K28Z022.datum641.translatedRoot
  t1 := Elkies28.K28Z022.datum642.translatedRoot
  t2 := Elkies28.K28Z022.datum643.translatedRoot
  exponent := Elkies28.K28Z022.datum641.exponent
  root0 := Elkies28.K28Z022.datum641.root
  root1 := Elkies28.K28Z022.datum642.root
  root2 := Elkies28.K28Z022.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70058, by decide⟩ ⟨70059, by decide⟩ ⟨70060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145329) = [(70058, 2), (70059, 2), (70060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum641 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum642 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum643 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum641 (mem350 Elkies28.K28Z022.datum641 hm0) ⟨70058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum642 (mem350 Elkies28.K28Z022.datum642 hm1) ⟨70059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum643 (mem350 Elkies28.K28Z022.datum643 hm2) ⟨70060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145329

namespace Row145330
local instance : Fact (Nat.Prime 885239) := ⟨Elkies28.K28Z022.datum644.prime⟩
noncomputable def split : SplitData 885239 where
  t0 := Elkies28.K28Z022.datum644.translatedRoot
  t1 := Elkies28.K28Z022.datum645.translatedRoot
  t2 := Elkies28.K28Z022.datum646.translatedRoot
  exponent := Elkies28.K28Z022.datum644.exponent
  root0 := Elkies28.K28Z022.datum644.root
  root1 := Elkies28.K28Z022.datum645.root
  root2 := Elkies28.K28Z022.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70061, by decide⟩ ⟨70062, by decide⟩ ⟨70063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145330) = [(70061, 2), (70062, 2), (70063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum644 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum645 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum646 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum644 (mem350 Elkies28.K28Z022.datum644 hm0) ⟨70061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum645 (mem350 Elkies28.K28Z022.datum645 hm1) ⟨70062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum646 (mem350 Elkies28.K28Z022.datum646 hm2) ⟨70063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145330

namespace Row145331
local instance : Fact (Nat.Prime 885359) := ⟨Elkies28.K28Z022.datum652.prime⟩
noncomputable def split : SplitData 885359 where
  t0 := Elkies28.K28Z022.datum652.translatedRoot
  t1 := Elkies28.K28Z022.datum653.translatedRoot
  t2 := Elkies28.K28Z022.datum654.translatedRoot
  exponent := Elkies28.K28Z022.datum652.exponent
  root0 := Elkies28.K28Z022.datum652.root
  root1 := Elkies28.K28Z022.datum653.root
  root2 := Elkies28.K28Z022.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70069, by decide⟩ ⟨70070, by decide⟩ ⟨70071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145331) = [(70069, 2), (70070, 2), (70071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum652 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum653 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum654 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum652 (mem350 Elkies28.K28Z022.datum652 hm0) ⟨70069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum653 (mem350 Elkies28.K28Z022.datum653 hm1) ⟨70070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum654 (mem350 Elkies28.K28Z022.datum654 hm2) ⟨70071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145331

namespace Row145332
local instance : Fact (Nat.Prime 885383) := ⟨Elkies28.K28Z022.datum655.prime⟩
noncomputable def split : SplitData 885383 where
  t0 := Elkies28.K28Z022.datum655.translatedRoot
  t1 := Elkies28.K28Z022.datum656.translatedRoot
  t2 := Elkies28.K28Z022.datum657.translatedRoot
  exponent := Elkies28.K28Z022.datum655.exponent
  root0 := Elkies28.K28Z022.datum655.root
  root1 := Elkies28.K28Z022.datum656.root
  root2 := Elkies28.K28Z022.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70072, by decide⟩ ⟨70073, by decide⟩ ⟨70074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145332) = [(70072, 2), (70073, 2), (70074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum655 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum656 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum657 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum655 (mem350 Elkies28.K28Z022.datum655 hm0) ⟨70072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum656 (mem350 Elkies28.K28Z022.datum656 hm1) ⟨70073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum657 (mem350 Elkies28.K28Z022.datum657 hm2) ⟨70074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145332

namespace Row145333
local instance : Fact (Nat.Prime 885427) := ⟨Elkies28.K28Z022.datum661.prime⟩
noncomputable def split : SplitData 885427 where
  t0 := Elkies28.K28Z022.datum661.translatedRoot
  t1 := Elkies28.K28Z022.datum662.translatedRoot
  t2 := Elkies28.K28Z022.datum663.translatedRoot
  exponent := Elkies28.K28Z022.datum661.exponent
  root0 := Elkies28.K28Z022.datum661.root
  root1 := Elkies28.K28Z022.datum662.root
  root2 := Elkies28.K28Z022.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70078, by decide⟩ ⟨70079, by decide⟩ ⟨70080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145333) = [(70078, 2), (70079, 2), (70080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum661 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum662 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum663 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum661 (mem350 Elkies28.K28Z022.datum661 hm0) ⟨70078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum662 (mem350 Elkies28.K28Z022.datum662 hm1) ⟨70079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum663 (mem350 Elkies28.K28Z022.datum663 hm2) ⟨70080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145333

namespace Row145334
local instance : Fact (Nat.Prime 885487) := ⟨Elkies28.K28Z022.datum665.prime⟩
noncomputable def split : SplitData 885487 where
  t0 := Elkies28.K28Z022.datum665.translatedRoot
  t1 := Elkies28.K28Z022.datum666.translatedRoot
  t2 := Elkies28.K28Z022.datum667.translatedRoot
  exponent := Elkies28.K28Z022.datum665.exponent
  root0 := Elkies28.K28Z022.datum665.root
  root1 := Elkies28.K28Z022.datum666.root
  root2 := Elkies28.K28Z022.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70082, by decide⟩ ⟨70083, by decide⟩ ⟨70084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145334) = [(70082, 2), (70083, 2), (70084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum665 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum666 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum667 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum665 (mem350 Elkies28.K28Z022.datum665 hm0) ⟨70082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum666 (mem350 Elkies28.K28Z022.datum666 hm1) ⟨70083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum667 (mem350 Elkies28.K28Z022.datum667 hm2) ⟨70084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145334

namespace Row145335
local instance : Fact (Nat.Prime 885509) := ⟨Elkies28.K28Z022.datum670.prime⟩
noncomputable def split : SplitData 885509 where
  t0 := Elkies28.K28Z022.datum670.translatedRoot
  t1 := Elkies28.K28Z022.datum671.translatedRoot
  t2 := Elkies28.K28Z022.datum672.translatedRoot
  exponent := Elkies28.K28Z022.datum670.exponent
  root0 := Elkies28.K28Z022.datum670.root
  root1 := Elkies28.K28Z022.datum671.root
  root2 := Elkies28.K28Z022.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70087, by decide⟩ ⟨70088, by decide⟩ ⟨70089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145335) = [(70087, 2), (70088, 2), (70089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum670 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum671 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum672 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum670 (mem350 Elkies28.K28Z022.datum670 hm0) ⟨70087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum671 (mem350 Elkies28.K28Z022.datum671 hm1) ⟨70088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum672 (mem350 Elkies28.K28Z022.datum672 hm2) ⟨70089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145335

namespace Row145336
local instance : Fact (Nat.Prime 885529) := ⟨Elkies28.K28Z022.datum674.prime⟩
noncomputable def split : SplitData 885529 where
  t0 := Elkies28.K28Z022.datum674.translatedRoot
  t1 := Elkies28.K28Z022.datum675.translatedRoot
  t2 := Elkies28.K28Z022.datum676.translatedRoot
  exponent := Elkies28.K28Z022.datum674.exponent
  root0 := Elkies28.K28Z022.datum674.root
  root1 := Elkies28.K28Z022.datum675.root
  root2 := Elkies28.K28Z022.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70091, by decide⟩ ⟨70092, by decide⟩ ⟨70093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145336) = [(70091, 2), (70092, 2), (70093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum674 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum675 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum676 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum674 (mem350 Elkies28.K28Z022.datum674 hm0) ⟨70091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum675 (mem350 Elkies28.K28Z022.datum675 hm1) ⟨70092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum676 (mem350 Elkies28.K28Z022.datum676 hm2) ⟨70093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145336

namespace Row145337
local instance : Fact (Nat.Prime 885737) := ⟨Elkies28.K28Z022.datum682.prime⟩
noncomputable def split : SplitData 885737 where
  t0 := Elkies28.K28Z022.datum682.translatedRoot
  t1 := Elkies28.K28Z022.datum683.translatedRoot
  t2 := Elkies28.K28Z022.datum684.translatedRoot
  exponent := Elkies28.K28Z022.datum682.exponent
  root0 := Elkies28.K28Z022.datum682.root
  root1 := Elkies28.K28Z022.datum683.root
  root2 := Elkies28.K28Z022.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70099, by decide⟩ ⟨70100, by decide⟩ ⟨70101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145337) = [(70099, 2), (70100, 2), (70101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum682 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum683 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum684 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum682 (mem350 Elkies28.K28Z022.datum682 hm0) ⟨70099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum683 (mem350 Elkies28.K28Z022.datum683 hm1) ⟨70100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum684 (mem350 Elkies28.K28Z022.datum684 hm2) ⟨70101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145337

namespace Row145338
local instance : Fact (Nat.Prime 885793) := ⟨Elkies28.K28Z022.datum685.prime⟩
noncomputable def split : SplitData 885793 where
  t0 := Elkies28.K28Z022.datum685.translatedRoot
  t1 := Elkies28.K28Z022.datum686.translatedRoot
  t2 := Elkies28.K28Z022.datum687.translatedRoot
  exponent := Elkies28.K28Z022.datum685.exponent
  root0 := Elkies28.K28Z022.datum685.root
  root1 := Elkies28.K28Z022.datum686.root
  root2 := Elkies28.K28Z022.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70102, by decide⟩ ⟨70103, by decide⟩ ⟨70104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145338) = [(70102, 2), (70103, 2), (70104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum685 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum686 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum687 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum685 (mem350 Elkies28.K28Z022.datum685 hm0) ⟨70102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum686 (mem350 Elkies28.K28Z022.datum686 hm1) ⟨70103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum687 (mem350 Elkies28.K28Z022.datum687 hm2) ⟨70104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145338

namespace Row145339
local instance : Fact (Nat.Prime 885803) := ⟨Elkies28.K28Z022.datum688.prime⟩
noncomputable def split : SplitData 885803 where
  t0 := Elkies28.K28Z022.datum688.translatedRoot
  t1 := Elkies28.K28Z022.datum689.translatedRoot
  t2 := Elkies28.K28Z022.datum690.translatedRoot
  exponent := Elkies28.K28Z022.datum688.exponent
  root0 := Elkies28.K28Z022.datum688.root
  root1 := Elkies28.K28Z022.datum689.root
  root2 := Elkies28.K28Z022.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70105, by decide⟩ ⟨70106, by decide⟩ ⟨70107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145339) = [(70105, 2), (70106, 2), (70107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum688 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum689 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum690 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum688 (mem350 Elkies28.K28Z022.datum688 hm0) ⟨70105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum689 (mem350 Elkies28.K28Z022.datum689 hm1) ⟨70106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum690 (mem350 Elkies28.K28Z022.datum690 hm2) ⟨70107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145339

namespace Row145340
local instance : Fact (Nat.Prime 885839) := ⟨Elkies28.K28Z022.datum694.prime⟩
noncomputable def split : SplitData 885839 where
  t0 := Elkies28.K28Z022.datum694.translatedRoot
  t1 := Elkies28.K28Z022.datum695.translatedRoot
  t2 := Elkies28.K28Z022.datum696.translatedRoot
  exponent := Elkies28.K28Z022.datum694.exponent
  root0 := Elkies28.K28Z022.datum694.root
  root1 := Elkies28.K28Z022.datum695.root
  root2 := Elkies28.K28Z022.datum696.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70111, by decide⟩ ⟨70112, by decide⟩ ⟨70113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145340) = [(70111, 2), (70112, 2), (70113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum694 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum695 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum696 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum694 (mem350 Elkies28.K28Z022.datum694 hm0) ⟨70111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum695 (mem350 Elkies28.K28Z022.datum695 hm1) ⟨70112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum696 (mem350 Elkies28.K28Z022.datum696 hm2) ⟨70113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145340

namespace Row145341
local instance : Fact (Nat.Prime 885923) := ⟨Elkies28.K28Z022.datum701.prime⟩
noncomputable def split : SplitData 885923 where
  t0 := Elkies28.K28Z022.datum701.translatedRoot
  t1 := Elkies28.K28Z022.datum702.translatedRoot
  t2 := Elkies28.K28Z022.datum703.translatedRoot
  exponent := Elkies28.K28Z022.datum701.exponent
  root0 := Elkies28.K28Z022.datum701.root
  root1 := Elkies28.K28Z022.datum702.root
  root2 := Elkies28.K28Z022.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70118, by decide⟩ ⟨70119, by decide⟩ ⟨70120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145341) = [(70118, 2), (70119, 2), (70120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum701 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum702 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum703 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum701 (mem350 Elkies28.K28Z022.datum701 hm0) ⟨70118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum702 (mem350 Elkies28.K28Z022.datum702 hm1) ⟨70119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum703 (mem350 Elkies28.K28Z022.datum703 hm2) ⟨70120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145341

namespace Row145342
local instance : Fact (Nat.Prime 885931) := ⟨Elkies28.K28Z022.datum704.prime⟩
noncomputable def split : SplitData 885931 where
  t0 := Elkies28.K28Z022.datum704.translatedRoot
  t1 := Elkies28.K28Z022.datum705.translatedRoot
  t2 := Elkies28.K28Z022.datum706.translatedRoot
  exponent := Elkies28.K28Z022.datum704.exponent
  root0 := Elkies28.K28Z022.datum704.root
  root1 := Elkies28.K28Z022.datum705.root
  root2 := Elkies28.K28Z022.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70121, by decide⟩ ⟨70122, by decide⟩ ⟨70123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145342) = [(70121, 2), (70122, 2), (70123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum704 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum705 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum706 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum704 (mem350 Elkies28.K28Z022.datum704 hm0) ⟨70121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum705 (mem350 Elkies28.K28Z022.datum705 hm1) ⟨70122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum706 (mem350 Elkies28.K28Z022.datum706 hm2) ⟨70123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145342

namespace Row145343
local instance : Fact (Nat.Prime 885947) := ⟨Elkies28.K28Z022.datum708.prime⟩
noncomputable def split : SplitData 885947 where
  t0 := Elkies28.K28Z022.datum708.translatedRoot
  t1 := Elkies28.K28Z022.datum709.translatedRoot
  t2 := Elkies28.K28Z022.datum710.translatedRoot
  exponent := Elkies28.K28Z022.datum708.exponent
  root0 := Elkies28.K28Z022.datum708.root
  root1 := Elkies28.K28Z022.datum709.root
  root2 := Elkies28.K28Z022.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70125, by decide⟩ ⟨70126, by decide⟩ ⟨70127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145343) = [(70125, 2), (70126, 2), (70127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum708 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum709 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum710 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum708 (mem350 Elkies28.K28Z022.datum708 hm0) ⟨70125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum709 (mem350 Elkies28.K28Z022.datum709 hm1) ⟨70126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum710 (mem350 Elkies28.K28Z022.datum710 hm2) ⟨70127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145343

namespace Row145344
local instance : Fact (Nat.Prime 886019) := ⟨Elkies28.K28Z022.datum715.prime⟩
noncomputable def split : SplitData 886019 where
  t0 := Elkies28.K28Z022.datum715.translatedRoot
  t1 := Elkies28.K28Z022.datum716.translatedRoot
  t2 := Elkies28.K28Z022.datum717.translatedRoot
  exponent := Elkies28.K28Z022.datum715.exponent
  root0 := Elkies28.K28Z022.datum715.root
  root1 := Elkies28.K28Z022.datum716.root
  root2 := Elkies28.K28Z022.datum717.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70132, by decide⟩ ⟨70133, by decide⟩ ⟨70134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145344) = [(70132, 2), (70133, 2), (70134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum715 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum716 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum717 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum715 (mem350 Elkies28.K28Z022.datum715 hm0) ⟨70132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum716 (mem350 Elkies28.K28Z022.datum716 hm1) ⟨70133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum717 (mem350 Elkies28.K28Z022.datum717 hm2) ⟨70134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145344

namespace Row145345
local instance : Fact (Nat.Prime 886243) := ⟨Elkies28.K28Z022.datum731.prime⟩
noncomputable def split : SplitData 886243 where
  t0 := Elkies28.K28Z022.datum731.translatedRoot
  t1 := Elkies28.K28Z022.datum732.translatedRoot
  t2 := Elkies28.K28Z022.datum733.translatedRoot
  exponent := Elkies28.K28Z022.datum731.exponent
  root0 := Elkies28.K28Z022.datum731.root
  root1 := Elkies28.K28Z022.datum732.root
  root2 := Elkies28.K28Z022.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70148, by decide⟩ ⟨70149, by decide⟩ ⟨70150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145345) = [(70148, 2), (70149, 2), (70150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum731 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum732 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum733 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum731 (mem350 Elkies28.K28Z022.datum731 hm0) ⟨70148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum732 (mem350 Elkies28.K28Z022.datum732 hm1) ⟨70149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum733 (mem350 Elkies28.K28Z022.datum733 hm2) ⟨70150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145345

namespace Row145346
local instance : Fact (Nat.Prime 886339) := ⟨Elkies28.K28Z022.datum737.prime⟩
noncomputable def split : SplitData 886339 where
  t0 := Elkies28.K28Z022.datum737.translatedRoot
  t1 := Elkies28.K28Z022.datum738.translatedRoot
  t2 := Elkies28.K28Z022.datum739.translatedRoot
  exponent := Elkies28.K28Z022.datum737.exponent
  root0 := Elkies28.K28Z022.datum737.root
  root1 := Elkies28.K28Z022.datum738.root
  root2 := Elkies28.K28Z022.datum739.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70154, by decide⟩ ⟨70155, by decide⟩ ⟨70156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145346) = [(70154, 2), (70155, 2), (70156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum737 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum738 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum739 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum737 (mem350 Elkies28.K28Z022.datum737 hm0) ⟨70154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum738 (mem350 Elkies28.K28Z022.datum738 hm1) ⟨70155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum739 (mem350 Elkies28.K28Z022.datum739 hm2) ⟨70156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145346

namespace Row145347
local instance : Fact (Nat.Prime 886463) := ⟨Elkies28.K28Z022.datum745.prime⟩
noncomputable def split : SplitData 886463 where
  t0 := Elkies28.K28Z022.datum745.translatedRoot
  t1 := Elkies28.K28Z022.datum746.translatedRoot
  t2 := Elkies28.K28Z022.datum747.translatedRoot
  exponent := Elkies28.K28Z022.datum745.exponent
  root0 := Elkies28.K28Z022.datum745.root
  root1 := Elkies28.K28Z022.datum746.root
  root2 := Elkies28.K28Z022.datum747.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70162, by decide⟩ ⟨70163, by decide⟩ ⟨70164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145347) = [(70162, 2), (70163, 2), (70164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum745 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum746 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum747 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum745 (mem350 Elkies28.K28Z022.datum745 hm0) ⟨70162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum746 (mem350 Elkies28.K28Z022.datum746 hm1) ⟨70163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum747 (mem350 Elkies28.K28Z022.datum747 hm2) ⟨70164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145347

def part000 : List (Fin 149155) := [rowFin 145248, rowFin 145249, rowFin 145250, rowFin 145251, rowFin 145252, rowFin 145253, rowFin 145254, rowFin 145255, rowFin 145256, rowFin 145257]

def part001 : List (Fin 149155) := [rowFin 145258, rowFin 145259, rowFin 145260, rowFin 145261, rowFin 145262, rowFin 145263, rowFin 145264, rowFin 145265, rowFin 145266, rowFin 145267]

def part002 : List (Fin 149155) := [rowFin 145268, rowFin 145269, rowFin 145270, rowFin 145271, rowFin 145272, rowFin 145273, rowFin 145274, rowFin 145275, rowFin 145276, rowFin 145277]

def part003 : List (Fin 149155) := [rowFin 145278, rowFin 145279, rowFin 145280, rowFin 145281, rowFin 145282, rowFin 145283, rowFin 145284, rowFin 145285, rowFin 145286, rowFin 145287]

def part004 : List (Fin 149155) := [rowFin 145288, rowFin 145289, rowFin 145290, rowFin 145291, rowFin 145292, rowFin 145293, rowFin 145294, rowFin 145295, rowFin 145296, rowFin 145297]

def part005 : List (Fin 149155) := [rowFin 145298, rowFin 145299, rowFin 145300, rowFin 145301, rowFin 145302, rowFin 145303, rowFin 145304, rowFin 145305, rowFin 145306, rowFin 145307]

def part006 : List (Fin 149155) := [rowFin 145308, rowFin 145309, rowFin 145310, rowFin 145311, rowFin 145312, rowFin 145313, rowFin 145314, rowFin 145315, rowFin 145316, rowFin 145317]

def part007 : List (Fin 149155) := [rowFin 145318, rowFin 145319, rowFin 145320, rowFin 145321, rowFin 145322, rowFin 145323, rowFin 145324, rowFin 145325, rowFin 145326, rowFin 145327]

def part008 : List (Fin 149155) := [rowFin 145328, rowFin 145329, rowFin 145330, rowFin 145331, rowFin 145332, rowFin 145333, rowFin 145334, rowFin 145335, rowFin 145336, rowFin 145337]

def part009 : List (Fin 149155) := [rowFin 145338, rowFin 145339, rowFin 145340, rowFin 145341, rowFin 145342, rowFin 145343, rowFin 145344, rowFin 145345, rowFin 145346, rowFin 145347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145248.done (And.intro Row145249.done (And.intro Row145250.done (And.intro Row145251.done (And.intro Row145252.done (And.intro Row145253.done (And.intro Row145254.done (And.intro Row145255.done (And.intro Row145256.done (Row145257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145258.done (And.intro Row145259.done (And.intro Row145260.done (And.intro Row145261.done (And.intro Row145262.done (And.intro Row145263.done (And.intro Row145264.done (And.intro Row145265.done (And.intro Row145266.done (Row145267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145268.done (And.intro Row145269.done (And.intro Row145270.done (And.intro Row145271.done (And.intro Row145272.done (And.intro Row145273.done (And.intro Row145274.done (And.intro Row145275.done (And.intro Row145276.done (Row145277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145278.done (And.intro Row145279.done (And.intro Row145280.done (And.intro Row145281.done (And.intro Row145282.done (And.intro Row145283.done (And.intro Row145284.done (And.intro Row145285.done (And.intro Row145286.done (Row145287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145288.done (And.intro Row145289.done (And.intro Row145290.done (And.intro Row145291.done (And.intro Row145292.done (And.intro Row145293.done (And.intro Row145294.done (And.intro Row145295.done (And.intro Row145296.done (Row145297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145298.done (And.intro Row145299.done (And.intro Row145300.done (And.intro Row145301.done (And.intro Row145302.done (And.intro Row145303.done (And.intro Row145304.done (And.intro Row145305.done (And.intro Row145306.done (Row145307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145308.done (And.intro Row145309.done (And.intro Row145310.done (And.intro Row145311.done (And.intro Row145312.done (And.intro Row145313.done (And.intro Row145314.done (And.intro Row145315.done (And.intro Row145316.done (Row145317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145318.done (And.intro Row145319.done (And.intro Row145320.done (And.intro Row145321.done (And.intro Row145322.done (And.intro Row145323.done (And.intro Row145324.done (And.intro Row145325.done (And.intro Row145326.done (Row145327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145328.done (And.intro Row145329.done (And.intro Row145330.done (And.intro Row145331.done (And.intro Row145332.done (And.intro Row145333.done (And.intro Row145334.done (And.intro Row145335.done (And.intro Row145336.done (Row145337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145338.done (And.intro Row145339.done (And.intro Row145340.done (And.intro Row145341.done (And.intro Row145342.done (And.intro Row145343.done (And.intro Row145344.done (And.intro Row145345.done (And.intro Row145346.done (Row145347.done)))))))))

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
end Elkies28.ScalarShards.G117
