import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z027
import roots.K28Z028

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G126
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem374 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C374.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem375 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C375.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))

private lemma mem376 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C376.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))

private lemma mem377 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C377.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row146148
local instance : Fact (Nat.Prime 950921) := ⟨Elkies28.K28Z027.datum470.prime⟩
noncomputable def split : SplitData 950921 where
  t0 := Elkies28.K28Z027.datum470.translatedRoot
  t1 := Elkies28.K28Z027.datum471.translatedRoot
  t2 := Elkies28.K28Z027.datum472.translatedRoot
  exponent := Elkies28.K28Z027.datum470.exponent
  root0 := Elkies28.K28Z027.datum470.root
  root1 := Elkies28.K28Z027.datum471.root
  root2 := Elkies28.K28Z027.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74887, by decide⟩ ⟨74888, by decide⟩ ⟨74889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146148) = [(74887, 2), (74888, 2), (74889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum470 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum471 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum472 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum470 (mem374 Elkies28.K28Z027.datum470 hm0) ⟨74887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum471 (mem374 Elkies28.K28Z027.datum471 hm1) ⟨74888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum472 (mem374 Elkies28.K28Z027.datum472 hm2) ⟨74889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146148

namespace Row146149
local instance : Fact (Nat.Prime 950953) := ⟨Elkies28.K28Z027.datum476.prime⟩
noncomputable def split : SplitData 950953 where
  t0 := Elkies28.K28Z027.datum476.translatedRoot
  t1 := Elkies28.K28Z027.datum477.translatedRoot
  t2 := Elkies28.K28Z027.datum478.translatedRoot
  exponent := Elkies28.K28Z027.datum476.exponent
  root0 := Elkies28.K28Z027.datum476.root
  root1 := Elkies28.K28Z027.datum477.root
  root2 := Elkies28.K28Z027.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74893, by decide⟩ ⟨74894, by decide⟩ ⟨74895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146149) = [(74893, 2), (74894, 2), (74895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum476 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum477 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum478 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum476 (mem374 Elkies28.K28Z027.datum476 hm0) ⟨74893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum477 (mem374 Elkies28.K28Z027.datum477 hm1) ⟨74894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum478 (mem374 Elkies28.K28Z027.datum478 hm2) ⟨74895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146149

namespace Row146150
local instance : Fact (Nat.Prime 950993) := ⟨Elkies28.K28Z027.datum480.prime⟩
noncomputable def split : SplitData 950993 where
  t0 := Elkies28.K28Z027.datum480.translatedRoot
  t1 := Elkies28.K28Z027.datum481.translatedRoot
  t2 := Elkies28.K28Z027.datum482.translatedRoot
  exponent := Elkies28.K28Z027.datum480.exponent
  root0 := Elkies28.K28Z027.datum480.root
  root1 := Elkies28.K28Z027.datum481.root
  root2 := Elkies28.K28Z027.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74897, by decide⟩ ⟨74898, by decide⟩ ⟨74899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146150) = [(74897, 2), (74898, 2), (74899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum480 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum481 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum482 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum480 (mem374 Elkies28.K28Z027.datum480 hm0) ⟨74897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum481 (mem374 Elkies28.K28Z027.datum481 hm1) ⟨74898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum482 (mem374 Elkies28.K28Z027.datum482 hm2) ⟨74899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146150

namespace Row146151
local instance : Fact (Nat.Prime 951079) := ⟨Elkies28.K28Z027.datum486.prime⟩
noncomputable def split : SplitData 951079 where
  t0 := Elkies28.K28Z027.datum486.translatedRoot
  t1 := Elkies28.K28Z027.datum487.translatedRoot
  t2 := Elkies28.K28Z027.datum488.translatedRoot
  exponent := Elkies28.K28Z027.datum486.exponent
  root0 := Elkies28.K28Z027.datum486.root
  root1 := Elkies28.K28Z027.datum487.root
  root2 := Elkies28.K28Z027.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74903, by decide⟩ ⟨74904, by decide⟩ ⟨74905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146151) = [(74903, 2), (74904, 2), (74905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum486 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum487 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum488 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum486 (mem374 Elkies28.K28Z027.datum486 hm0) ⟨74903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum487 (mem374 Elkies28.K28Z027.datum487 hm1) ⟨74904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum488 (mem374 Elkies28.K28Z027.datum488 hm2) ⟨74905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146151

namespace Row146152
local instance : Fact (Nat.Prime 951161) := ⟨Elkies28.K28Z027.datum496.prime⟩
noncomputable def split : SplitData 951161 where
  t0 := Elkies28.K28Z027.datum496.translatedRoot
  t1 := Elkies28.K28Z027.datum497.translatedRoot
  t2 := Elkies28.K28Z027.datum498.translatedRoot
  exponent := Elkies28.K28Z027.datum496.exponent
  root0 := Elkies28.K28Z027.datum496.root
  root1 := Elkies28.K28Z027.datum497.root
  root2 := Elkies28.K28Z027.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74913, by decide⟩ ⟨74914, by decide⟩ ⟨74915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146152) = [(74913, 2), (74914, 2), (74915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum496 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum497 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum498 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum496 (mem374 Elkies28.K28Z027.datum496 hm0) ⟨74913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum497 (mem374 Elkies28.K28Z027.datum497 hm1) ⟨74914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum498 (mem374 Elkies28.K28Z027.datum498 hm2) ⟨74915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146152

namespace Row146153
local instance : Fact (Nat.Prime 951389) := ⟨Elkies28.K28Z027.datum505.prime⟩
noncomputable def split : SplitData 951389 where
  t0 := Elkies28.K28Z027.datum505.translatedRoot
  t1 := Elkies28.K28Z027.datum506.translatedRoot
  t2 := Elkies28.K28Z027.datum507.translatedRoot
  exponent := Elkies28.K28Z027.datum505.exponent
  root0 := Elkies28.K28Z027.datum505.root
  root1 := Elkies28.K28Z027.datum506.root
  root2 := Elkies28.K28Z027.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74922, by decide⟩ ⟨74923, by decide⟩ ⟨74924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146153) = [(74922, 2), (74923, 2), (74924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum505 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum506 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum507 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum505 (mem374 Elkies28.K28Z027.datum505 hm0) ⟨74922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum506 (mem374 Elkies28.K28Z027.datum506 hm1) ⟨74923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum507 (mem374 Elkies28.K28Z027.datum507 hm2) ⟨74924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146153

namespace Row146154
local instance : Fact (Nat.Prime 951469) := ⟨Elkies28.K28Z027.datum512.prime⟩
noncomputable def split : SplitData 951469 where
  t0 := Elkies28.K28Z027.datum512.translatedRoot
  t1 := Elkies28.K28Z027.datum513.translatedRoot
  t2 := Elkies28.K28Z027.datum514.translatedRoot
  exponent := Elkies28.K28Z027.datum512.exponent
  root0 := Elkies28.K28Z027.datum512.root
  root1 := Elkies28.K28Z027.datum513.root
  root2 := Elkies28.K28Z027.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74929, by decide⟩ ⟨74930, by decide⟩ ⟨74931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146154) = [(74929, 2), (74930, 2), (74931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum512 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum513 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum514 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum512 (mem374 Elkies28.K28Z027.datum512 hm0) ⟨74929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum513 (mem374 Elkies28.K28Z027.datum513 hm1) ⟨74930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum514 (mem374 Elkies28.K28Z027.datum514 hm2) ⟨74931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146154

namespace Row146155
local instance : Fact (Nat.Prime 951893) := ⟨Elkies28.K28Z027.datum535.prime⟩
noncomputable def split : SplitData 951893 where
  t0 := Elkies28.K28Z027.datum535.translatedRoot
  t1 := Elkies28.K28Z027.datum536.translatedRoot
  t2 := Elkies28.K28Z027.datum537.translatedRoot
  exponent := Elkies28.K28Z027.datum535.exponent
  root0 := Elkies28.K28Z027.datum535.root
  root1 := Elkies28.K28Z027.datum536.root
  root2 := Elkies28.K28Z027.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74952, by decide⟩ ⟨74953, by decide⟩ ⟨74954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146155) = [(74952, 2), (74953, 2), (74954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum535 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum536 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum537 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum535 (mem374 Elkies28.K28Z027.datum535 hm0) ⟨74952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum536 (mem374 Elkies28.K28Z027.datum536 hm1) ⟨74953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum537 (mem374 Elkies28.K28Z027.datum537 hm2) ⟨74954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146155

namespace Row146156
local instance : Fact (Nat.Prime 951941) := ⟨Elkies28.K28Z027.datum538.prime⟩
noncomputable def split : SplitData 951941 where
  t0 := Elkies28.K28Z027.datum538.translatedRoot
  t1 := Elkies28.K28Z027.datum539.translatedRoot
  t2 := Elkies28.K28Z027.datum540.translatedRoot
  exponent := Elkies28.K28Z027.datum538.exponent
  root0 := Elkies28.K28Z027.datum538.root
  root1 := Elkies28.K28Z027.datum539.root
  root2 := Elkies28.K28Z027.datum540.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74955, by decide⟩ ⟨74956, by decide⟩ ⟨74957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146156) = [(74955, 2), (74956, 2), (74957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum538 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum539 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum540 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum538 (mem374 Elkies28.K28Z027.datum538 hm0) ⟨74955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum539 (mem374 Elkies28.K28Z027.datum539 hm1) ⟨74956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum540 (mem374 Elkies28.K28Z027.datum540 hm2) ⟨74957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146156

namespace Row146157
local instance : Fact (Nat.Prime 951997) := ⟨Elkies28.K28Z027.datum544.prime⟩
noncomputable def split : SplitData 951997 where
  t0 := Elkies28.K28Z027.datum544.translatedRoot
  t1 := Elkies28.K28Z027.datum545.translatedRoot
  t2 := Elkies28.K28Z027.datum546.translatedRoot
  exponent := Elkies28.K28Z027.datum544.exponent
  root0 := Elkies28.K28Z027.datum544.root
  root1 := Elkies28.K28Z027.datum545.root
  root2 := Elkies28.K28Z027.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74961, by decide⟩ ⟨74962, by decide⟩ ⟨74963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146157) = [(74961, 2), (74962, 2), (74963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum544 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum545 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum546 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum544 (mem374 Elkies28.K28Z027.datum544 hm0) ⟨74961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum545 (mem374 Elkies28.K28Z027.datum545 hm1) ⟨74962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum546 (mem374 Elkies28.K28Z027.datum546 hm2) ⟨74963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146157

namespace Row146158
local instance : Fact (Nat.Prime 952111) := ⟨Elkies28.K28Z027.datum551.prime⟩
noncomputable def split : SplitData 952111 where
  t0 := Elkies28.K28Z027.datum551.translatedRoot
  t1 := Elkies28.K28Z027.datum552.translatedRoot
  t2 := Elkies28.K28Z027.datum553.translatedRoot
  exponent := Elkies28.K28Z027.datum551.exponent
  root0 := Elkies28.K28Z027.datum551.root
  root1 := Elkies28.K28Z027.datum552.root
  root2 := Elkies28.K28Z027.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74968, by decide⟩ ⟨74969, by decide⟩ ⟨74970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146158) = [(74968, 2), (74969, 2), (74970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum551 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum552 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum553 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum551 (mem374 Elkies28.K28Z027.datum551 hm0) ⟨74968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum552 (mem374 Elkies28.K28Z027.datum552 hm1) ⟨74969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum553 (mem374 Elkies28.K28Z027.datum553 hm2) ⟨74970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146158

namespace Row146159
local instance : Fact (Nat.Prime 952117) := ⟨Elkies28.K28Z027.datum554.prime⟩
noncomputable def split : SplitData 952117 where
  t0 := Elkies28.K28Z027.datum554.translatedRoot
  t1 := Elkies28.K28Z027.datum555.translatedRoot
  t2 := Elkies28.K28Z027.datum556.translatedRoot
  exponent := Elkies28.K28Z027.datum554.exponent
  root0 := Elkies28.K28Z027.datum554.root
  root1 := Elkies28.K28Z027.datum555.root
  root2 := Elkies28.K28Z027.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74971, by decide⟩ ⟨74972, by decide⟩ ⟨74973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146159) = [(74971, 2), (74972, 2), (74973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum554 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum555 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum556 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum554 (mem374 Elkies28.K28Z027.datum554 hm0) ⟨74971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum555 (mem374 Elkies28.K28Z027.datum555 hm1) ⟨74972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum556 (mem374 Elkies28.K28Z027.datum556 hm2) ⟨74973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146159

namespace Row146160
local instance : Fact (Nat.Prime 952163) := ⟨Elkies28.K28Z027.datum560.prime⟩
noncomputable def split : SplitData 952163 where
  t0 := Elkies28.K28Z027.datum560.translatedRoot
  t1 := Elkies28.K28Z027.datum561.translatedRoot
  t2 := Elkies28.K28Z027.datum562.translatedRoot
  exponent := Elkies28.K28Z027.datum560.exponent
  root0 := Elkies28.K28Z027.datum560.root
  root1 := Elkies28.K28Z027.datum561.root
  root2 := Elkies28.K28Z027.datum562.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74977, by decide⟩ ⟨74978, by decide⟩ ⟨74979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146160) = [(74977, 2), (74978, 2), (74979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum560 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum561 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum562 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum560 (mem374 Elkies28.K28Z027.datum560 hm0) ⟨74977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum561 (mem374 Elkies28.K28Z027.datum561 hm1) ⟨74978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum562 (mem374 Elkies28.K28Z027.datum562 hm2) ⟨74979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146160

namespace Row146161
local instance : Fact (Nat.Prime 952183) := ⟨Elkies28.K28Z027.datum564.prime⟩
noncomputable def split : SplitData 952183 where
  t0 := Elkies28.K28Z027.datum564.translatedRoot
  t1 := Elkies28.K28Z027.datum565.translatedRoot
  t2 := Elkies28.K28Z027.datum566.translatedRoot
  exponent := Elkies28.K28Z027.datum564.exponent
  root0 := Elkies28.K28Z027.datum564.root
  root1 := Elkies28.K28Z027.datum565.root
  root2 := Elkies28.K28Z027.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74981, by decide⟩ ⟨74982, by decide⟩ ⟨74983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146161) = [(74981, 2), (74982, 2), (74983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum564 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum565 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum566 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum564 (mem374 Elkies28.K28Z027.datum564 hm0) ⟨74981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum565 (mem374 Elkies28.K28Z027.datum565 hm1) ⟨74982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum566 (mem374 Elkies28.K28Z027.datum566 hm2) ⟨74983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146161

namespace Row146162
local instance : Fact (Nat.Prime 952219) := ⟨Elkies28.K28Z027.datum567.prime⟩
noncomputable def split : SplitData 952219 where
  t0 := Elkies28.K28Z027.datum567.translatedRoot
  t1 := Elkies28.K28Z027.datum568.translatedRoot
  t2 := Elkies28.K28Z027.datum569.translatedRoot
  exponent := Elkies28.K28Z027.datum567.exponent
  root0 := Elkies28.K28Z027.datum567.root
  root1 := Elkies28.K28Z027.datum568.root
  root2 := Elkies28.K28Z027.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74984, by decide⟩ ⟨74985, by decide⟩ ⟨74986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146162) = [(74984, 2), (74985, 2), (74986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum567 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum568 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum569 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum567 (mem374 Elkies28.K28Z027.datum567 hm0) ⟨74984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum568 (mem374 Elkies28.K28Z027.datum568 hm1) ⟨74985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum569 (mem374 Elkies28.K28Z027.datum569 hm2) ⟨74986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146162

namespace Row146163
local instance : Fact (Nat.Prime 952253) := ⟨Elkies28.K28Z027.datum571.prime⟩
noncomputable def split : SplitData 952253 where
  t0 := Elkies28.K28Z027.datum571.translatedRoot
  t1 := Elkies28.K28Z027.datum572.translatedRoot
  t2 := Elkies28.K28Z027.datum573.translatedRoot
  exponent := Elkies28.K28Z027.datum571.exponent
  root0 := Elkies28.K28Z027.datum571.root
  root1 := Elkies28.K28Z027.datum572.root
  root2 := Elkies28.K28Z027.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74988, by decide⟩ ⟨74989, by decide⟩ ⟨74990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146163) = [(74988, 2), (74989, 2), (74990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum571 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum572 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum573 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum571 (mem374 Elkies28.K28Z027.datum571 hm0) ⟨74988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum572 (mem374 Elkies28.K28Z027.datum572 hm1) ⟨74989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum573 (mem374 Elkies28.K28Z027.datum573 hm2) ⟨74990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146163

namespace Row146164
local instance : Fact (Nat.Prime 952291) := ⟨Elkies28.K28Z027.datum576.prime⟩
noncomputable def split : SplitData 952291 where
  t0 := Elkies28.K28Z027.datum576.translatedRoot
  t1 := Elkies28.K28Z027.datum577.translatedRoot
  t2 := Elkies28.K28Z027.datum578.translatedRoot
  exponent := Elkies28.K28Z027.datum576.exponent
  root0 := Elkies28.K28Z027.datum576.root
  root1 := Elkies28.K28Z027.datum577.root
  root2 := Elkies28.K28Z027.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74993, by decide⟩ ⟨74994, by decide⟩ ⟨74995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146164) = [(74993, 2), (74994, 2), (74995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum576 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum577 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum578 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum576 (mem374 Elkies28.K28Z027.datum576 hm0) ⟨74993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum577 (mem374 Elkies28.K28Z027.datum577 hm1) ⟨74994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum578 (mem374 Elkies28.K28Z027.datum578 hm2) ⟨74995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146164

namespace Row146165
local instance : Fact (Nat.Prime 952429) := ⟨Elkies28.K28Z027.datum583.prime⟩
noncomputable def split : SplitData 952429 where
  t0 := Elkies28.K28Z027.datum583.translatedRoot
  t1 := Elkies28.K28Z027.datum584.translatedRoot
  t2 := Elkies28.K28Z027.datum585.translatedRoot
  exponent := Elkies28.K28Z027.datum583.exponent
  root0 := Elkies28.K28Z027.datum583.root
  root1 := Elkies28.K28Z027.datum584.root
  root2 := Elkies28.K28Z027.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75000, by decide⟩ ⟨75001, by decide⟩ ⟨75002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146165) = [(75000, 2), (75001, 2), (75002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum583 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum584 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum585 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum583 (mem375 Elkies28.K28Z027.datum583 hm0) ⟨75000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum584 (mem375 Elkies28.K28Z027.datum584 hm1) ⟨75001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum585 (mem375 Elkies28.K28Z027.datum585 hm2) ⟨75002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146165

namespace Row146166
local instance : Fact (Nat.Prime 952481) := ⟨Elkies28.K28Z027.datum587.prime⟩
noncomputable def split : SplitData 952481 where
  t0 := Elkies28.K28Z027.datum587.translatedRoot
  t1 := Elkies28.K28Z027.datum588.translatedRoot
  t2 := Elkies28.K28Z027.datum589.translatedRoot
  exponent := Elkies28.K28Z027.datum587.exponent
  root0 := Elkies28.K28Z027.datum587.root
  root1 := Elkies28.K28Z027.datum588.root
  root2 := Elkies28.K28Z027.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75004, by decide⟩ ⟨75005, by decide⟩ ⟨75006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146166) = [(75004, 2), (75005, 2), (75006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum587 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum588 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum589 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum587 (mem375 Elkies28.K28Z027.datum587 hm0) ⟨75004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum588 (mem375 Elkies28.K28Z027.datum588 hm1) ⟨75005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum589 (mem375 Elkies28.K28Z027.datum589 hm2) ⟨75006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146166

namespace Row146167
local instance : Fact (Nat.Prime 952487) := ⟨Elkies28.K28Z027.datum590.prime⟩
noncomputable def split : SplitData 952487 where
  t0 := Elkies28.K28Z027.datum590.translatedRoot
  t1 := Elkies28.K28Z027.datum591.translatedRoot
  t2 := Elkies28.K28Z027.datum592.translatedRoot
  exponent := Elkies28.K28Z027.datum590.exponent
  root0 := Elkies28.K28Z027.datum590.root
  root1 := Elkies28.K28Z027.datum591.root
  root2 := Elkies28.K28Z027.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75007, by decide⟩ ⟨75008, by decide⟩ ⟨75009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146167) = [(75007, 2), (75008, 2), (75009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum590 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum591 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum592 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum590 (mem375 Elkies28.K28Z027.datum590 hm0) ⟨75007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum591 (mem375 Elkies28.K28Z027.datum591 hm1) ⟨75008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum592 (mem375 Elkies28.K28Z027.datum592 hm2) ⟨75009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146167

namespace Row146168
local instance : Fact (Nat.Prime 952507) := ⟨Elkies28.K28Z027.datum593.prime⟩
noncomputable def split : SplitData 952507 where
  t0 := Elkies28.K28Z027.datum593.translatedRoot
  t1 := Elkies28.K28Z027.datum594.translatedRoot
  t2 := Elkies28.K28Z027.datum595.translatedRoot
  exponent := Elkies28.K28Z027.datum593.exponent
  root0 := Elkies28.K28Z027.datum593.root
  root1 := Elkies28.K28Z027.datum594.root
  root2 := Elkies28.K28Z027.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75010, by decide⟩ ⟨75011, by decide⟩ ⟨75012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146168) = [(75010, 2), (75011, 2), (75012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum593 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum594 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum595 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum593 (mem375 Elkies28.K28Z027.datum593 hm0) ⟨75010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum594 (mem375 Elkies28.K28Z027.datum594 hm1) ⟨75011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum595 (mem375 Elkies28.K28Z027.datum595 hm2) ⟨75012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146168

namespace Row146169
local instance : Fact (Nat.Prime 952753) := ⟨Elkies28.K28Z027.datum607.prime⟩
noncomputable def split : SplitData 952753 where
  t0 := Elkies28.K28Z027.datum607.translatedRoot
  t1 := Elkies28.K28Z027.datum608.translatedRoot
  t2 := Elkies28.K28Z027.datum609.translatedRoot
  exponent := Elkies28.K28Z027.datum607.exponent
  root0 := Elkies28.K28Z027.datum607.root
  root1 := Elkies28.K28Z027.datum608.root
  root2 := Elkies28.K28Z027.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75024, by decide⟩ ⟨75025, by decide⟩ ⟨75026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146169) = [(75024, 2), (75025, 2), (75026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum607 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum608 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum609 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum607 (mem375 Elkies28.K28Z027.datum607 hm0) ⟨75024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum608 (mem375 Elkies28.K28Z027.datum608 hm1) ⟨75025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum609 (mem375 Elkies28.K28Z027.datum609 hm2) ⟨75026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146169

namespace Row146170
local instance : Fact (Nat.Prime 952811) := ⟨Elkies28.K28Z027.datum610.prime⟩
noncomputable def split : SplitData 952811 where
  t0 := Elkies28.K28Z027.datum610.translatedRoot
  t1 := Elkies28.K28Z027.datum611.translatedRoot
  t2 := Elkies28.K28Z027.datum612.translatedRoot
  exponent := Elkies28.K28Z027.datum610.exponent
  root0 := Elkies28.K28Z027.datum610.root
  root1 := Elkies28.K28Z027.datum611.root
  root2 := Elkies28.K28Z027.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75027, by decide⟩ ⟨75028, by decide⟩ ⟨75029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146170) = [(75027, 2), (75028, 2), (75029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum610 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum611 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum612 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum610 (mem375 Elkies28.K28Z027.datum610 hm0) ⟨75027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum611 (mem375 Elkies28.K28Z027.datum611 hm1) ⟨75028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum612 (mem375 Elkies28.K28Z027.datum612 hm2) ⟨75029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146170

namespace Row146171
local instance : Fact (Nat.Prime 952859) := ⟨Elkies28.K28Z027.datum616.prime⟩
noncomputable def split : SplitData 952859 where
  t0 := Elkies28.K28Z027.datum616.translatedRoot
  t1 := Elkies28.K28Z027.datum617.translatedRoot
  t2 := Elkies28.K28Z027.datum618.translatedRoot
  exponent := Elkies28.K28Z027.datum616.exponent
  root0 := Elkies28.K28Z027.datum616.root
  root1 := Elkies28.K28Z027.datum617.root
  root2 := Elkies28.K28Z027.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75033, by decide⟩ ⟨75034, by decide⟩ ⟨75035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146171) = [(75033, 2), (75034, 2), (75035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum616 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum617 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum618 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum616 (mem375 Elkies28.K28Z027.datum616 hm0) ⟨75033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum617 (mem375 Elkies28.K28Z027.datum617 hm1) ⟨75034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum618 (mem375 Elkies28.K28Z027.datum618 hm2) ⟨75035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146171

namespace Row146172
local instance : Fact (Nat.Prime 952873) := ⟨Elkies28.K28Z027.datum619.prime⟩
noncomputable def split : SplitData 952873 where
  t0 := Elkies28.K28Z027.datum619.translatedRoot
  t1 := Elkies28.K28Z027.datum620.translatedRoot
  t2 := Elkies28.K28Z027.datum621.translatedRoot
  exponent := Elkies28.K28Z027.datum619.exponent
  root0 := Elkies28.K28Z027.datum619.root
  root1 := Elkies28.K28Z027.datum620.root
  root2 := Elkies28.K28Z027.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75036, by decide⟩ ⟨75037, by decide⟩ ⟨75038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146172) = [(75036, 2), (75037, 2), (75038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum619 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum620 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum621 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum619 (mem375 Elkies28.K28Z027.datum619 hm0) ⟨75036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum620 (mem375 Elkies28.K28Z027.datum620 hm1) ⟨75037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum621 (mem375 Elkies28.K28Z027.datum621 hm2) ⟨75038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146172

namespace Row146173
local instance : Fact (Nat.Prime 952943) := ⟨Elkies28.K28Z027.datum625.prime⟩
noncomputable def split : SplitData 952943 where
  t0 := Elkies28.K28Z027.datum625.translatedRoot
  t1 := Elkies28.K28Z027.datum626.translatedRoot
  t2 := Elkies28.K28Z027.datum627.translatedRoot
  exponent := Elkies28.K28Z027.datum625.exponent
  root0 := Elkies28.K28Z027.datum625.root
  root1 := Elkies28.K28Z027.datum626.root
  root2 := Elkies28.K28Z027.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75042, by decide⟩ ⟨75043, by decide⟩ ⟨75044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146173) = [(75042, 2), (75043, 2), (75044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum625 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum626 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum627 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum625 (mem375 Elkies28.K28Z027.datum625 hm0) ⟨75042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum626 (mem375 Elkies28.K28Z027.datum626 hm1) ⟨75043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum627 (mem375 Elkies28.K28Z027.datum627 hm2) ⟨75044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146173

namespace Row146174
local instance : Fact (Nat.Prime 952967) := ⟨Elkies28.K28Z027.datum629.prime⟩
noncomputable def split : SplitData 952967 where
  t0 := Elkies28.K28Z027.datum629.translatedRoot
  t1 := Elkies28.K28Z027.datum630.translatedRoot
  t2 := Elkies28.K28Z027.datum631.translatedRoot
  exponent := Elkies28.K28Z027.datum629.exponent
  root0 := Elkies28.K28Z027.datum629.root
  root1 := Elkies28.K28Z027.datum630.root
  root2 := Elkies28.K28Z027.datum631.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75046, by decide⟩ ⟨75047, by decide⟩ ⟨75048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146174) = [(75046, 2), (75047, 2), (75048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum629 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum630 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum631 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum629 (mem375 Elkies28.K28Z027.datum629 hm0) ⟨75046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum630 (mem375 Elkies28.K28Z027.datum630 hm1) ⟨75047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum631 (mem375 Elkies28.K28Z027.datum631 hm2) ⟨75048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146174

namespace Row146175
local instance : Fact (Nat.Prime 953081) := ⟨Elkies28.K28Z027.datum637.prime⟩
noncomputable def split : SplitData 953081 where
  t0 := Elkies28.K28Z027.datum637.translatedRoot
  t1 := Elkies28.K28Z027.datum638.translatedRoot
  t2 := Elkies28.K28Z027.datum639.translatedRoot
  exponent := Elkies28.K28Z027.datum637.exponent
  root0 := Elkies28.K28Z027.datum637.root
  root1 := Elkies28.K28Z027.datum638.root
  root2 := Elkies28.K28Z027.datum639.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75054, by decide⟩ ⟨75055, by decide⟩ ⟨75056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146175) = [(75054, 2), (75055, 2), (75056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum637 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum638 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum639 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum637 (mem375 Elkies28.K28Z027.datum637 hm0) ⟨75054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum638 (mem375 Elkies28.K28Z027.datum638 hm1) ⟨75055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum639 (mem375 Elkies28.K28Z027.datum639 hm2) ⟨75056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146175

namespace Row146176
local instance : Fact (Nat.Prime 953237) := ⟨Elkies28.K28Z027.datum644.prime⟩
noncomputable def split : SplitData 953237 where
  t0 := Elkies28.K28Z027.datum644.translatedRoot
  t1 := Elkies28.K28Z027.datum645.translatedRoot
  t2 := Elkies28.K28Z027.datum646.translatedRoot
  exponent := Elkies28.K28Z027.datum644.exponent
  root0 := Elkies28.K28Z027.datum644.root
  root1 := Elkies28.K28Z027.datum645.root
  root2 := Elkies28.K28Z027.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75061, by decide⟩ ⟨75062, by decide⟩ ⟨75063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146176) = [(75061, 2), (75062, 2), (75063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum644 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum645 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum646 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum644 (mem375 Elkies28.K28Z027.datum644 hm0) ⟨75061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum645 (mem375 Elkies28.K28Z027.datum645 hm1) ⟨75062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum646 (mem375 Elkies28.K28Z027.datum646 hm2) ⟨75063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146176

namespace Row146177
local instance : Fact (Nat.Prime 953297) := ⟨Elkies28.K28Z027.datum650.prime⟩
noncomputable def split : SplitData 953297 where
  t0 := Elkies28.K28Z027.datum650.translatedRoot
  t1 := Elkies28.K28Z027.datum651.translatedRoot
  t2 := Elkies28.K28Z027.datum652.translatedRoot
  exponent := Elkies28.K28Z027.datum650.exponent
  root0 := Elkies28.K28Z027.datum650.root
  root1 := Elkies28.K28Z027.datum651.root
  root2 := Elkies28.K28Z027.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75067, by decide⟩ ⟨75068, by decide⟩ ⟨75069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146177) = [(75067, 2), (75068, 2), (75069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum650 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum651 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum652 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum650 (mem375 Elkies28.K28Z027.datum650 hm0) ⟨75067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum651 (mem375 Elkies28.K28Z027.datum651 hm1) ⟨75068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum652 (mem375 Elkies28.K28Z027.datum652 hm2) ⟨75069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146177

namespace Row146178
local instance : Fact (Nat.Prime 953437) := ⟨Elkies28.K28Z027.datum656.prime⟩
noncomputable def split : SplitData 953437 where
  t0 := Elkies28.K28Z027.datum656.translatedRoot
  t1 := Elkies28.K28Z027.datum657.translatedRoot
  t2 := Elkies28.K28Z027.datum658.translatedRoot
  exponent := Elkies28.K28Z027.datum656.exponent
  root0 := Elkies28.K28Z027.datum656.root
  root1 := Elkies28.K28Z027.datum657.root
  root2 := Elkies28.K28Z027.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75073, by decide⟩ ⟨75074, by decide⟩ ⟨75075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146178) = [(75073, 2), (75074, 2), (75075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum656 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum657 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum658 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum656 (mem375 Elkies28.K28Z027.datum656 hm0) ⟨75073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum657 (mem375 Elkies28.K28Z027.datum657 hm1) ⟨75074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum658 (mem375 Elkies28.K28Z027.datum658 hm2) ⟨75075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146178

namespace Row146179
local instance : Fact (Nat.Prime 953539) := ⟨Elkies28.K28Z027.datum666.prime⟩
noncomputable def split : SplitData 953539 where
  t0 := Elkies28.K28Z027.datum666.translatedRoot
  t1 := Elkies28.K28Z027.datum667.translatedRoot
  t2 := Elkies28.K28Z027.datum668.translatedRoot
  exponent := Elkies28.K28Z027.datum666.exponent
  root0 := Elkies28.K28Z027.datum666.root
  root1 := Elkies28.K28Z027.datum667.root
  root2 := Elkies28.K28Z027.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75083, by decide⟩ ⟨75084, by decide⟩ ⟨75085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146179) = [(75083, 2), (75084, 2), (75085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum666 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum667 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum668 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum666 (mem375 Elkies28.K28Z027.datum666 hm0) ⟨75083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum667 (mem375 Elkies28.K28Z027.datum667 hm1) ⟨75084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum668 (mem375 Elkies28.K28Z027.datum668 hm2) ⟨75085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146179

namespace Row146180
local instance : Fact (Nat.Prime 953551) := ⟨Elkies28.K28Z027.datum670.prime⟩
noncomputable def split : SplitData 953551 where
  t0 := Elkies28.K28Z027.datum670.translatedRoot
  t1 := Elkies28.K28Z027.datum671.translatedRoot
  t2 := Elkies28.K28Z027.datum672.translatedRoot
  exponent := Elkies28.K28Z027.datum670.exponent
  root0 := Elkies28.K28Z027.datum670.root
  root1 := Elkies28.K28Z027.datum671.root
  root2 := Elkies28.K28Z027.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75087, by decide⟩ ⟨75088, by decide⟩ ⟨75089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146180) = [(75087, 2), (75088, 2), (75089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum670 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum671 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum672 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum670 (mem375 Elkies28.K28Z027.datum670 hm0) ⟨75087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum671 (mem375 Elkies28.K28Z027.datum671 hm1) ⟨75088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum672 (mem375 Elkies28.K28Z027.datum672 hm2) ⟨75089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146180

namespace Row146181
local instance : Fact (Nat.Prime 953671) := ⟨Elkies28.K28Z027.datum677.prime⟩
noncomputable def split : SplitData 953671 where
  t0 := Elkies28.K28Z027.datum677.translatedRoot
  t1 := Elkies28.K28Z027.datum678.translatedRoot
  t2 := Elkies28.K28Z027.datum679.translatedRoot
  exponent := Elkies28.K28Z027.datum677.exponent
  root0 := Elkies28.K28Z027.datum677.root
  root1 := Elkies28.K28Z027.datum678.root
  root2 := Elkies28.K28Z027.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75094, by decide⟩ ⟨75095, by decide⟩ ⟨75096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146181) = [(75094, 2), (75095, 2), (75096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum677 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum678 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum679 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum677 (mem375 Elkies28.K28Z027.datum677 hm0) ⟨75094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum678 (mem375 Elkies28.K28Z027.datum678 hm1) ⟨75095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum679 (mem375 Elkies28.K28Z027.datum679 hm2) ⟨75096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146181

namespace Row146182
local instance : Fact (Nat.Prime 953941) := ⟨Elkies28.K28Z027.datum692.prime⟩
noncomputable def split : SplitData 953941 where
  t0 := Elkies28.K28Z027.datum692.translatedRoot
  t1 := Elkies28.K28Z027.datum693.translatedRoot
  t2 := Elkies28.K28Z027.datum694.translatedRoot
  exponent := Elkies28.K28Z027.datum692.exponent
  root0 := Elkies28.K28Z027.datum692.root
  root1 := Elkies28.K28Z027.datum693.root
  root2 := Elkies28.K28Z027.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75109, by decide⟩ ⟨75110, by decide⟩ ⟨75111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146182) = [(75109, 2), (75110, 2), (75111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum692 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum693 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum694 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum692 (mem375 Elkies28.K28Z027.datum692 hm0) ⟨75109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum693 (mem375 Elkies28.K28Z027.datum693 hm1) ⟨75110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum694 (mem375 Elkies28.K28Z027.datum694 hm2) ⟨75111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146182

namespace Row146183
local instance : Fact (Nat.Prime 954001) := ⟨Elkies28.K28Z027.datum697.prime⟩
noncomputable def split : SplitData 954001 where
  t0 := Elkies28.K28Z027.datum697.translatedRoot
  t1 := Elkies28.K28Z027.datum698.translatedRoot
  t2 := Elkies28.K28Z027.datum699.translatedRoot
  exponent := Elkies28.K28Z027.datum697.exponent
  root0 := Elkies28.K28Z027.datum697.root
  root1 := Elkies28.K28Z027.datum698.root
  root2 := Elkies28.K28Z027.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75114, by decide⟩ ⟨75115, by decide⟩ ⟨75116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146183) = [(75114, 2), (75115, 2), (75116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum697 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum698 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum699 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum697 (mem375 Elkies28.K28Z027.datum697 hm0) ⟨75114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum698 (mem375 Elkies28.K28Z027.datum698 hm1) ⟨75115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum699 (mem375 Elkies28.K28Z027.datum699 hm2) ⟨75116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146183

namespace Row146184
local instance : Fact (Nat.Prime 954043) := ⟨Elkies28.K28Z027.datum702.prime⟩
noncomputable def split : SplitData 954043 where
  t0 := Elkies28.K28Z027.datum702.translatedRoot
  t1 := Elkies28.K28Z027.datum703.translatedRoot
  t2 := Elkies28.K28Z027.datum704.translatedRoot
  exponent := Elkies28.K28Z027.datum702.exponent
  root0 := Elkies28.K28Z027.datum702.root
  root1 := Elkies28.K28Z027.datum703.root
  root2 := Elkies28.K28Z027.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75119, by decide⟩ ⟨75120, by decide⟩ ⟨75121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146184) = [(75119, 2), (75120, 2), (75121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum702 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum703 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum704 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum702 (mem375 Elkies28.K28Z027.datum702 hm0) ⟨75119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum703 (mem375 Elkies28.K28Z027.datum703 hm1) ⟨75120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum704 (mem375 Elkies28.K28Z027.datum704 hm2) ⟨75121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146184

namespace Row146185
local instance : Fact (Nat.Prime 954157) := ⟨Elkies28.K28Z027.datum709.prime⟩
noncomputable def split : SplitData 954157 where
  t0 := Elkies28.K28Z027.datum709.translatedRoot
  t1 := Elkies28.K28Z027.datum710.translatedRoot
  t2 := Elkies28.K28Z027.datum711.translatedRoot
  exponent := Elkies28.K28Z027.datum709.exponent
  root0 := Elkies28.K28Z027.datum709.root
  root1 := Elkies28.K28Z027.datum710.root
  root2 := Elkies28.K28Z027.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75126, by decide⟩ ⟨75127, by decide⟩ ⟨75128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146185) = [(75126, 2), (75127, 2), (75128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum709 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum710 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum711 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum709 (mem375 Elkies28.K28Z027.datum709 hm0) ⟨75126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum710 (mem375 Elkies28.K28Z027.datum710 hm1) ⟨75127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum711 (mem375 Elkies28.K28Z027.datum711 hm2) ⟨75128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146185

namespace Row146186
local instance : Fact (Nat.Prime 954203) := ⟨Elkies28.K28Z027.datum713.prime⟩
noncomputable def split : SplitData 954203 where
  t0 := Elkies28.K28Z027.datum713.translatedRoot
  t1 := Elkies28.K28Z027.datum714.translatedRoot
  t2 := Elkies28.K28Z027.datum715.translatedRoot
  exponent := Elkies28.K28Z027.datum713.exponent
  root0 := Elkies28.K28Z027.datum713.root
  root1 := Elkies28.K28Z027.datum714.root
  root2 := Elkies28.K28Z027.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75130, by decide⟩ ⟨75131, by decide⟩ ⟨75132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146186) = [(75130, 2), (75131, 2), (75132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum713 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum714 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum715 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum713 (mem375 Elkies28.K28Z027.datum713 hm0) ⟨75130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum714 (mem375 Elkies28.K28Z027.datum714 hm1) ⟨75131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum715 (mem375 Elkies28.K28Z027.datum715 hm2) ⟨75132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146186

namespace Row146187
local instance : Fact (Nat.Prime 954221) := ⟨Elkies28.K28Z027.datum716.prime⟩
noncomputable def split : SplitData 954221 where
  t0 := Elkies28.K28Z027.datum716.translatedRoot
  t1 := Elkies28.K28Z027.datum717.translatedRoot
  t2 := Elkies28.K28Z027.datum718.translatedRoot
  exponent := Elkies28.K28Z027.datum716.exponent
  root0 := Elkies28.K28Z027.datum716.root
  root1 := Elkies28.K28Z027.datum717.root
  root2 := Elkies28.K28Z027.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75133, by decide⟩ ⟨75134, by decide⟩ ⟨75135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146187) = [(75133, 2), (75134, 2), (75135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum716 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum717 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum718 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum716 (mem375 Elkies28.K28Z027.datum716 hm0) ⟨75133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum717 (mem375 Elkies28.K28Z027.datum717 hm1) ⟨75134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum718 (mem375 Elkies28.K28Z027.datum718 hm2) ⟨75135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146187

namespace Row146188
local instance : Fact (Nat.Prime 954277) := ⟨Elkies28.K28Z027.datum721.prime⟩
noncomputable def split : SplitData 954277 where
  t0 := Elkies28.K28Z027.datum721.translatedRoot
  t1 := Elkies28.K28Z027.datum722.translatedRoot
  t2 := Elkies28.K28Z027.datum723.translatedRoot
  exponent := Elkies28.K28Z027.datum721.exponent
  root0 := Elkies28.K28Z027.datum721.root
  root1 := Elkies28.K28Z027.datum722.root
  root2 := Elkies28.K28Z027.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75138, by decide⟩ ⟨75139, by decide⟩ ⟨75140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146188) = [(75138, 2), (75139, 2), (75140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum721 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum722 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum723 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum721 (mem375 Elkies28.K28Z027.datum721 hm0) ⟨75138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum722 (mem375 Elkies28.K28Z027.datum722 hm1) ⟨75139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum723 (mem375 Elkies28.K28Z027.datum723 hm2) ⟨75140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146188

namespace Row146189
local instance : Fact (Nat.Prime 954307) := ⟨Elkies28.K28Z027.datum725.prime⟩
noncomputable def split : SplitData 954307 where
  t0 := Elkies28.K28Z027.datum725.translatedRoot
  t1 := Elkies28.K28Z027.datum726.translatedRoot
  t2 := Elkies28.K28Z027.datum727.translatedRoot
  exponent := Elkies28.K28Z027.datum725.exponent
  root0 := Elkies28.K28Z027.datum725.root
  root1 := Elkies28.K28Z027.datum726.root
  root2 := Elkies28.K28Z027.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75142, by decide⟩ ⟨75143, by decide⟩ ⟨75144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146189) = [(75142, 2), (75143, 2), (75144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum725 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum726 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum727 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum725 (mem375 Elkies28.K28Z027.datum725 hm0) ⟨75142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum726 (mem375 Elkies28.K28Z027.datum726 hm1) ⟨75143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum727 (mem375 Elkies28.K28Z027.datum727 hm2) ⟨75144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146189

namespace Row146190
local instance : Fact (Nat.Prime 954491) := ⟨Elkies28.K28Z027.datum735.prime⟩
noncomputable def split : SplitData 954491 where
  t0 := Elkies28.K28Z027.datum735.translatedRoot
  t1 := Elkies28.K28Z027.datum736.translatedRoot
  t2 := Elkies28.K28Z027.datum737.translatedRoot
  exponent := Elkies28.K28Z027.datum735.exponent
  root0 := Elkies28.K28Z027.datum735.root
  root1 := Elkies28.K28Z027.datum736.root
  root2 := Elkies28.K28Z027.datum737.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75152, by decide⟩ ⟨75153, by decide⟩ ⟨75154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146190) = [(75152, 2), (75153, 2), (75154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum735 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum736 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum737 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum735 (mem375 Elkies28.K28Z027.datum735 hm0) ⟨75152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum736 (mem375 Elkies28.K28Z027.datum736 hm1) ⟨75153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum737 (mem375 Elkies28.K28Z027.datum737 hm2) ⟨75154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146190

namespace Row146191
local instance : Fact (Nat.Prime 954497) := ⟨Elkies28.K28Z027.datum738.prime⟩
noncomputable def split : SplitData 954497 where
  t0 := Elkies28.K28Z027.datum738.translatedRoot
  t1 := Elkies28.K28Z027.datum739.translatedRoot
  t2 := Elkies28.K28Z027.datum740.translatedRoot
  exponent := Elkies28.K28Z027.datum738.exponent
  root0 := Elkies28.K28Z027.datum738.root
  root1 := Elkies28.K28Z027.datum739.root
  root2 := Elkies28.K28Z027.datum740.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75155, by decide⟩ ⟨75156, by decide⟩ ⟨75157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146191) = [(75155, 2), (75156, 2), (75157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum738 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum739 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum740 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum738 (mem375 Elkies28.K28Z027.datum738 hm0) ⟨75155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum739 (mem375 Elkies28.K28Z027.datum739 hm1) ⟨75156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum740 (mem375 Elkies28.K28Z027.datum740 hm2) ⟨75157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146191

namespace Row146192
local instance : Fact (Nat.Prime 954599) := ⟨Elkies28.K28Z027.datum744.prime⟩
noncomputable def split : SplitData 954599 where
  t0 := Elkies28.K28Z027.datum744.translatedRoot
  t1 := Elkies28.K28Z027.datum745.translatedRoot
  t2 := Elkies28.K28Z027.datum746.translatedRoot
  exponent := Elkies28.K28Z027.datum744.exponent
  root0 := Elkies28.K28Z027.datum744.root
  root1 := Elkies28.K28Z027.datum745.root
  root2 := Elkies28.K28Z027.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75161, by decide⟩ ⟨75162, by decide⟩ ⟨75163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146192) = [(75161, 2), (75162, 2), (75163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum744 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum745 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum746 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum744 (mem375 Elkies28.K28Z027.datum744 hm0) ⟨75161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum745 (mem375 Elkies28.K28Z027.datum745 hm1) ⟨75162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum746 (mem375 Elkies28.K28Z027.datum746 hm2) ⟨75163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146192

namespace Row146193
local instance : Fact (Nat.Prime 954671) := ⟨Elkies28.K28Z027.datum750.prime⟩
noncomputable def split : SplitData 954671 where
  t0 := Elkies28.K28Z027.datum750.translatedRoot
  t1 := Elkies28.K28Z027.datum751.translatedRoot
  t2 := Elkies28.K28Z027.datum752.translatedRoot
  exponent := Elkies28.K28Z027.datum750.exponent
  root0 := Elkies28.K28Z027.datum750.root
  root1 := Elkies28.K28Z027.datum751.root
  root2 := Elkies28.K28Z027.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75167, by decide⟩ ⟨75168, by decide⟩ ⟨75169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146193) = [(75167, 2), (75168, 2), (75169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum750 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum751 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum752 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum750 (mem375 Elkies28.K28Z027.datum750 hm0) ⟨75167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum751 (mem375 Elkies28.K28Z027.datum751 hm1) ⟨75168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum752 (mem375 Elkies28.K28Z027.datum752 hm2) ⟨75169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146193

namespace Row146194
local instance : Fact (Nat.Prime 954827) := ⟨Elkies28.K28Z027.datum759.prime⟩
noncomputable def split : SplitData 954827 where
  t0 := Elkies28.K28Z027.datum759.translatedRoot
  t1 := Elkies28.K28Z027.datum760.translatedRoot
  t2 := Elkies28.K28Z027.datum761.translatedRoot
  exponent := Elkies28.K28Z027.datum759.exponent
  root0 := Elkies28.K28Z027.datum759.root
  root1 := Elkies28.K28Z027.datum760.root
  root2 := Elkies28.K28Z027.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75176, by decide⟩ ⟨75177, by decide⟩ ⟨75178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146194) = [(75176, 2), (75177, 2), (75178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum759 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum760 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum761 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum759 (mem375 Elkies28.K28Z027.datum759 hm0) ⟨75176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum760 (mem375 Elkies28.K28Z027.datum760 hm1) ⟨75177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum761 (mem375 Elkies28.K28Z027.datum761 hm2) ⟨75178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146194

namespace Row146195
local instance : Fact (Nat.Prime 954853) := ⟨Elkies28.K28Z027.datum762.prime⟩
noncomputable def split : SplitData 954853 where
  t0 := Elkies28.K28Z027.datum762.translatedRoot
  t1 := Elkies28.K28Z027.datum763.translatedRoot
  t2 := Elkies28.K28Z027.datum764.translatedRoot
  exponent := Elkies28.K28Z027.datum762.exponent
  root0 := Elkies28.K28Z027.datum762.root
  root1 := Elkies28.K28Z027.datum763.root
  root2 := Elkies28.K28Z027.datum764.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75179, by decide⟩ ⟨75180, by decide⟩ ⟨75181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146195) = [(75179, 2), (75180, 2), (75181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum762 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum763 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum764 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum762 (mem375 Elkies28.K28Z027.datum762 hm0) ⟨75179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum763 (mem375 Elkies28.K28Z027.datum763 hm1) ⟨75180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum764 (mem375 Elkies28.K28Z027.datum764 hm2) ⟨75181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146195

namespace Row146196
local instance : Fact (Nat.Prime 954923) := ⟨Elkies28.K28Z027.datum769.prime⟩
noncomputable def split : SplitData 954923 where
  t0 := Elkies28.K28Z027.datum769.translatedRoot
  t1 := Elkies28.K28Z027.datum770.translatedRoot
  t2 := Elkies28.K28Z027.datum771.translatedRoot
  exponent := Elkies28.K28Z027.datum769.exponent
  root0 := Elkies28.K28Z027.datum769.root
  root1 := Elkies28.K28Z027.datum770.root
  root2 := Elkies28.K28Z027.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75186, by decide⟩ ⟨75187, by decide⟩ ⟨75188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146196) = [(75186, 2), (75187, 2), (75188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum769 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum770 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum771 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum769 (mem375 Elkies28.K28Z027.datum769 hm0) ⟨75186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum770 (mem375 Elkies28.K28Z027.datum770 hm1) ⟨75187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum771 (mem375 Elkies28.K28Z027.datum771 hm2) ⟨75188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146196

namespace Row146197
local instance : Fact (Nat.Prime 954977) := ⟨Elkies28.K28Z027.datum773.prime⟩
noncomputable def split : SplitData 954977 where
  t0 := Elkies28.K28Z027.datum773.translatedRoot
  t1 := Elkies28.K28Z027.datum774.translatedRoot
  t2 := Elkies28.K28Z027.datum775.translatedRoot
  exponent := Elkies28.K28Z027.datum773.exponent
  root0 := Elkies28.K28Z027.datum773.root
  root1 := Elkies28.K28Z027.datum774.root
  root2 := Elkies28.K28Z027.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75190, by decide⟩ ⟨75191, by decide⟩ ⟨75192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146197) = [(75190, 2), (75191, 2), (75192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum773 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum774 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum775 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum773 (mem375 Elkies28.K28Z027.datum773 hm0) ⟨75190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum774 (mem375 Elkies28.K28Z027.datum774 hm1) ⟨75191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum775 (mem375 Elkies28.K28Z027.datum775 hm2) ⟨75192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146197

namespace Row146198
local instance : Fact (Nat.Prime 954979) := ⟨Elkies28.K28Z027.datum776.prime⟩
noncomputable def split : SplitData 954979 where
  t0 := Elkies28.K28Z027.datum776.translatedRoot
  t1 := Elkies28.K28Z027.datum777.translatedRoot
  t2 := Elkies28.K28Z027.datum778.translatedRoot
  exponent := Elkies28.K28Z027.datum776.exponent
  root0 := Elkies28.K28Z027.datum776.root
  root1 := Elkies28.K28Z027.datum777.root
  root2 := Elkies28.K28Z027.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75193, by decide⟩ ⟨75194, by decide⟩ ⟨75195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146198) = [(75193, 2), (75194, 2), (75195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum776 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum777 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum778 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum776 (mem375 Elkies28.K28Z027.datum776 hm0) ⟨75193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum777 (mem375 Elkies28.K28Z027.datum777 hm1) ⟨75194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum778 (mem375 Elkies28.K28Z027.datum778 hm2) ⟨75195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146198

namespace Row146199
local instance : Fact (Nat.Prime 955037) := ⟨Elkies28.K28Z027.datum779.prime⟩
noncomputable def split : SplitData 955037 where
  t0 := Elkies28.K28Z027.datum779.translatedRoot
  t1 := Elkies28.K28Z027.datum780.translatedRoot
  t2 := Elkies28.K28Z027.datum781.translatedRoot
  exponent := Elkies28.K28Z027.datum779.exponent
  root0 := Elkies28.K28Z027.datum779.root
  root1 := Elkies28.K28Z027.datum780.root
  root2 := Elkies28.K28Z027.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75196, by decide⟩ ⟨75197, by decide⟩ ⟨75198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146199) = [(75196, 2), (75197, 2), (75198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum779 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum780 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum781 ∈ Elkies28.K28C375.rawData := by simp [Elkies28.K28C375.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum779 (mem375 Elkies28.K28Z027.datum779 hm0) ⟨75196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum780 (mem375 Elkies28.K28Z027.datum780 hm1) ⟨75197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum781 (mem375 Elkies28.K28Z027.datum781 hm2) ⟨75198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146199

namespace Row146200
local instance : Fact (Nat.Prime 955139) := ⟨Elkies28.K28Z027.datum788.prime⟩
noncomputable def split : SplitData 955139 where
  t0 := Elkies28.K28Z027.datum788.translatedRoot
  t1 := Elkies28.K28Z027.datum789.translatedRoot
  t2 := Elkies28.K28Z027.datum790.translatedRoot
  exponent := Elkies28.K28Z027.datum788.exponent
  root0 := Elkies28.K28Z027.datum788.root
  root1 := Elkies28.K28Z027.datum789.root
  root2 := Elkies28.K28Z027.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75205, by decide⟩ ⟨75206, by decide⟩ ⟨75207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146200) = [(75205, 2), (75206, 2), (75207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum788 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum789 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum790 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum788 (mem376 Elkies28.K28Z027.datum788 hm0) ⟨75205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum789 (mem376 Elkies28.K28Z027.datum789 hm1) ⟨75206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum790 (mem376 Elkies28.K28Z027.datum790 hm2) ⟨75207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146200

namespace Row146201
local instance : Fact (Nat.Prime 955267) := ⟨Elkies28.K28Z027.datum794.prime⟩
noncomputable def split : SplitData 955267 where
  t0 := Elkies28.K28Z027.datum794.translatedRoot
  t1 := Elkies28.K28Z027.datum795.translatedRoot
  t2 := Elkies28.K28Z027.datum796.translatedRoot
  exponent := Elkies28.K28Z027.datum794.exponent
  root0 := Elkies28.K28Z027.datum794.root
  root1 := Elkies28.K28Z027.datum795.root
  root2 := Elkies28.K28Z027.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75211, by decide⟩ ⟨75212, by decide⟩ ⟨75213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146201) = [(75211, 2), (75212, 2), (75213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum794 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum795 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum796 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum794 (mem376 Elkies28.K28Z027.datum794 hm0) ⟨75211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum795 (mem376 Elkies28.K28Z027.datum795 hm1) ⟨75212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum796 (mem376 Elkies28.K28Z027.datum796 hm2) ⟨75213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146201

namespace Row146202
local instance : Fact (Nat.Prime 955333) := ⟨Elkies28.K28Z027.datum799.prime⟩
noncomputable def split : SplitData 955333 where
  t0 := Elkies28.K28Z027.datum799.translatedRoot
  t1 := Elkies28.K28Z027.datum800.translatedRoot
  t2 := Elkies28.K28Z027.datum801.translatedRoot
  exponent := Elkies28.K28Z027.datum799.exponent
  root0 := Elkies28.K28Z027.datum799.root
  root1 := Elkies28.K28Z027.datum800.root
  root2 := Elkies28.K28Z027.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75216, by decide⟩ ⟨75217, by decide⟩ ⟨75218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146202) = [(75216, 2), (75217, 2), (75218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum799 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum800 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum801 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum799 (mem376 Elkies28.K28Z027.datum799 hm0) ⟨75216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum800 (mem376 Elkies28.K28Z027.datum800 hm1) ⟨75217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum801 (mem376 Elkies28.K28Z027.datum801 hm2) ⟨75218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146202

namespace Row146203
local instance : Fact (Nat.Prime 955607) := ⟨Elkies28.K28Z027.datum812.prime⟩
noncomputable def split : SplitData 955607 where
  t0 := Elkies28.K28Z027.datum812.translatedRoot
  t1 := Elkies28.K28Z027.datum813.translatedRoot
  t2 := Elkies28.K28Z027.datum814.translatedRoot
  exponent := Elkies28.K28Z027.datum812.exponent
  root0 := Elkies28.K28Z027.datum812.root
  root1 := Elkies28.K28Z027.datum813.root
  root2 := Elkies28.K28Z027.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75229, by decide⟩ ⟨75230, by decide⟩ ⟨75231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146203) = [(75229, 2), (75230, 2), (75231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum812 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum813 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum814 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum812 (mem376 Elkies28.K28Z027.datum812 hm0) ⟨75229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum813 (mem376 Elkies28.K28Z027.datum813 hm1) ⟨75230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum814 (mem376 Elkies28.K28Z027.datum814 hm2) ⟨75231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146203

namespace Row146204
local instance : Fact (Nat.Prime 955727) := ⟨Elkies28.K28Z027.datum818.prime⟩
noncomputable def split : SplitData 955727 where
  t0 := Elkies28.K28Z027.datum818.translatedRoot
  t1 := Elkies28.K28Z027.datum819.translatedRoot
  t2 := Elkies28.K28Z027.datum820.translatedRoot
  exponent := Elkies28.K28Z027.datum818.exponent
  root0 := Elkies28.K28Z027.datum818.root
  root1 := Elkies28.K28Z027.datum819.root
  root2 := Elkies28.K28Z027.datum820.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75235, by decide⟩ ⟨75236, by decide⟩ ⟨75237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146204) = [(75235, 2), (75236, 2), (75237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum818 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum819 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum820 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum818 (mem376 Elkies28.K28Z027.datum818 hm0) ⟨75235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum819 (mem376 Elkies28.K28Z027.datum819 hm1) ⟨75236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum820 (mem376 Elkies28.K28Z027.datum820 hm2) ⟨75237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146204

namespace Row146205
local instance : Fact (Nat.Prime 955777) := ⟨Elkies28.K28Z027.datum823.prime⟩
noncomputable def split : SplitData 955777 where
  t0 := Elkies28.K28Z027.datum823.translatedRoot
  t1 := Elkies28.K28Z027.datum824.translatedRoot
  t2 := Elkies28.K28Z027.datum825.translatedRoot
  exponent := Elkies28.K28Z027.datum823.exponent
  root0 := Elkies28.K28Z027.datum823.root
  root1 := Elkies28.K28Z027.datum824.root
  root2 := Elkies28.K28Z027.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75240, by decide⟩ ⟨75241, by decide⟩ ⟨75242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146205) = [(75240, 2), (75241, 2), (75242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum823 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum824 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum825 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum823 (mem376 Elkies28.K28Z027.datum823 hm0) ⟨75240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum824 (mem376 Elkies28.K28Z027.datum824 hm1) ⟨75241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum825 (mem376 Elkies28.K28Z027.datum825 hm2) ⟨75242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146205

namespace Row146206
local instance : Fact (Nat.Prime 955807) := ⟨Elkies28.K28Z027.datum826.prime⟩
noncomputable def split : SplitData 955807 where
  t0 := Elkies28.K28Z027.datum826.translatedRoot
  t1 := Elkies28.K28Z027.datum827.translatedRoot
  t2 := Elkies28.K28Z027.datum828.translatedRoot
  exponent := Elkies28.K28Z027.datum826.exponent
  root0 := Elkies28.K28Z027.datum826.root
  root1 := Elkies28.K28Z027.datum827.root
  root2 := Elkies28.K28Z027.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75243, by decide⟩ ⟨75244, by decide⟩ ⟨75245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146206) = [(75243, 2), (75244, 2), (75245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum826 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum827 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum828 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum826 (mem376 Elkies28.K28Z027.datum826 hm0) ⟨75243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum827 (mem376 Elkies28.K28Z027.datum827 hm1) ⟨75244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum828 (mem376 Elkies28.K28Z027.datum828 hm2) ⟨75245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146206

namespace Row146207
local instance : Fact (Nat.Prime 955841) := ⟨Elkies28.K28Z027.datum831.prime⟩
noncomputable def split : SplitData 955841 where
  t0 := Elkies28.K28Z027.datum831.translatedRoot
  t1 := Elkies28.K28Z027.datum832.translatedRoot
  t2 := Elkies28.K28Z027.datum833.translatedRoot
  exponent := Elkies28.K28Z027.datum831.exponent
  root0 := Elkies28.K28Z027.datum831.root
  root1 := Elkies28.K28Z027.datum832.root
  root2 := Elkies28.K28Z027.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75248, by decide⟩ ⟨75249, by decide⟩ ⟨75250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146207) = [(75248, 2), (75249, 2), (75250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum831 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum832 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum833 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum831 (mem376 Elkies28.K28Z027.datum831 hm0) ⟨75248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum832 (mem376 Elkies28.K28Z027.datum832 hm1) ⟨75249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum833 (mem376 Elkies28.K28Z027.datum833 hm2) ⟨75250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146207

namespace Row146208
local instance : Fact (Nat.Prime 955901) := ⟨Elkies28.K28Z027.datum835.prime⟩
noncomputable def split : SplitData 955901 where
  t0 := Elkies28.K28Z027.datum835.translatedRoot
  t1 := Elkies28.K28Z027.datum836.translatedRoot
  t2 := Elkies28.K28Z027.datum837.translatedRoot
  exponent := Elkies28.K28Z027.datum835.exponent
  root0 := Elkies28.K28Z027.datum835.root
  root1 := Elkies28.K28Z027.datum836.root
  root2 := Elkies28.K28Z027.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75252, by decide⟩ ⟨75253, by decide⟩ ⟨75254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146208) = [(75252, 2), (75253, 2), (75254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum835 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum836 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum837 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum835 (mem376 Elkies28.K28Z027.datum835 hm0) ⟨75252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum836 (mem376 Elkies28.K28Z027.datum836 hm1) ⟨75253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum837 (mem376 Elkies28.K28Z027.datum837 hm2) ⟨75254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146208

namespace Row146209
local instance : Fact (Nat.Prime 955919) := ⟨Elkies28.K28Z027.datum838.prime⟩
noncomputable def split : SplitData 955919 where
  t0 := Elkies28.K28Z027.datum838.translatedRoot
  t1 := Elkies28.K28Z027.datum839.translatedRoot
  t2 := Elkies28.K28Z027.datum840.translatedRoot
  exponent := Elkies28.K28Z027.datum838.exponent
  root0 := Elkies28.K28Z027.datum838.root
  root1 := Elkies28.K28Z027.datum839.root
  root2 := Elkies28.K28Z027.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75255, by decide⟩ ⟨75256, by decide⟩ ⟨75257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146209) = [(75255, 2), (75256, 2), (75257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum838 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum839 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum840 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum838 (mem376 Elkies28.K28Z027.datum838 hm0) ⟨75255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum839 (mem376 Elkies28.K28Z027.datum839 hm1) ⟨75256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum840 (mem376 Elkies28.K28Z027.datum840 hm2) ⟨75257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146209

namespace Row146210
local instance : Fact (Nat.Prime 955987) := ⟨Elkies28.K28Z027.datum844.prime⟩
noncomputable def split : SplitData 955987 where
  t0 := Elkies28.K28Z027.datum844.translatedRoot
  t1 := Elkies28.K28Z027.datum845.translatedRoot
  t2 := Elkies28.K28Z027.datum846.translatedRoot
  exponent := Elkies28.K28Z027.datum844.exponent
  root0 := Elkies28.K28Z027.datum844.root
  root1 := Elkies28.K28Z027.datum845.root
  root2 := Elkies28.K28Z027.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75261, by decide⟩ ⟨75262, by decide⟩ ⟨75263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146210) = [(75261, 2), (75262, 2), (75263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum844 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum845 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum846 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum844 (mem376 Elkies28.K28Z027.datum844 hm0) ⟨75261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum845 (mem376 Elkies28.K28Z027.datum845 hm1) ⟨75262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum846 (mem376 Elkies28.K28Z027.datum846 hm2) ⟨75263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146210

namespace Row146211
local instance : Fact (Nat.Prime 956237) := ⟨Elkies28.K28Z027.datum855.prime⟩
noncomputable def split : SplitData 956237 where
  t0 := Elkies28.K28Z027.datum855.translatedRoot
  t1 := Elkies28.K28Z027.datum856.translatedRoot
  t2 := Elkies28.K28Z027.datum857.translatedRoot
  exponent := Elkies28.K28Z027.datum855.exponent
  root0 := Elkies28.K28Z027.datum855.root
  root1 := Elkies28.K28Z027.datum856.root
  root2 := Elkies28.K28Z027.datum857.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75272, by decide⟩ ⟨75273, by decide⟩ ⟨75274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146211) = [(75272, 2), (75273, 2), (75274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum855 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum856 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum857 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum855 (mem376 Elkies28.K28Z027.datum855 hm0) ⟨75272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum856 (mem376 Elkies28.K28Z027.datum856 hm1) ⟨75273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum857 (mem376 Elkies28.K28Z027.datum857 hm2) ⟨75274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146211

namespace Row146212
local instance : Fact (Nat.Prime 956311) := ⟨Elkies28.K28Z027.datum862.prime⟩
noncomputable def split : SplitData 956311 where
  t0 := Elkies28.K28Z027.datum862.translatedRoot
  t1 := Elkies28.K28Z027.datum863.translatedRoot
  t2 := Elkies28.K28Z027.datum864.translatedRoot
  exponent := Elkies28.K28Z027.datum862.exponent
  root0 := Elkies28.K28Z027.datum862.root
  root1 := Elkies28.K28Z027.datum863.root
  root2 := Elkies28.K28Z027.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75279, by decide⟩ ⟨75280, by decide⟩ ⟨75281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146212) = [(75279, 2), (75280, 2), (75281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum862 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum863 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum864 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum862 (mem376 Elkies28.K28Z027.datum862 hm0) ⟨75279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum863 (mem376 Elkies28.K28Z027.datum863 hm1) ⟨75280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum864 (mem376 Elkies28.K28Z027.datum864 hm2) ⟨75281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146212

namespace Row146213
local instance : Fact (Nat.Prime 956521) := ⟨Elkies28.K28Z027.datum876.prime⟩
noncomputable def split : SplitData 956521 where
  t0 := Elkies28.K28Z027.datum876.translatedRoot
  t1 := Elkies28.K28Z027.datum877.translatedRoot
  t2 := Elkies28.K28Z027.datum878.translatedRoot
  exponent := Elkies28.K28Z027.datum876.exponent
  root0 := Elkies28.K28Z027.datum876.root
  root1 := Elkies28.K28Z027.datum877.root
  root2 := Elkies28.K28Z027.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75293, by decide⟩ ⟨75294, by decide⟩ ⟨75295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146213) = [(75293, 2), (75294, 2), (75295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum876 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum877 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum878 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum876 (mem376 Elkies28.K28Z027.datum876 hm0) ⟨75293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum877 (mem376 Elkies28.K28Z027.datum877 hm1) ⟨75294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum878 (mem376 Elkies28.K28Z027.datum878 hm2) ⟨75295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146213

namespace Row146214
local instance : Fact (Nat.Prime 956929) := ⟨Elkies28.K28Z027.datum894.prime⟩
noncomputable def split : SplitData 956929 where
  t0 := Elkies28.K28Z027.datum894.translatedRoot
  t1 := Elkies28.K28Z027.datum895.translatedRoot
  t2 := Elkies28.K28Z027.datum896.translatedRoot
  exponent := Elkies28.K28Z027.datum894.exponent
  root0 := Elkies28.K28Z027.datum894.root
  root1 := Elkies28.K28Z027.datum895.root
  root2 := Elkies28.K28Z027.datum896.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75311, by decide⟩ ⟨75312, by decide⟩ ⟨75313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146214) = [(75311, 2), (75312, 2), (75313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum894 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum895 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum896 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum894 (mem376 Elkies28.K28Z027.datum894 hm0) ⟨75311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum895 (mem376 Elkies28.K28Z027.datum895 hm1) ⟨75312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum896 (mem376 Elkies28.K28Z027.datum896 hm2) ⟨75313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146214

namespace Row146215
local instance : Fact (Nat.Prime 956951) := ⟨Elkies28.K28Z027.datum897.prime⟩
noncomputable def split : SplitData 956951 where
  t0 := Elkies28.K28Z027.datum897.translatedRoot
  t1 := Elkies28.K28Z027.datum898.translatedRoot
  t2 := Elkies28.K28Z027.datum899.translatedRoot
  exponent := Elkies28.K28Z027.datum897.exponent
  root0 := Elkies28.K28Z027.datum897.root
  root1 := Elkies28.K28Z027.datum898.root
  root2 := Elkies28.K28Z027.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75314, by decide⟩ ⟨75315, by decide⟩ ⟨75316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146215) = [(75314, 2), (75315, 2), (75316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum897 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum898 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum899 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum897 (mem376 Elkies28.K28Z027.datum897 hm0) ⟨75314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum898 (mem376 Elkies28.K28Z027.datum898 hm1) ⟨75315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum899 (mem376 Elkies28.K28Z027.datum899 hm2) ⟨75316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146215

namespace Row146216
local instance : Fact (Nat.Prime 957109) := ⟨Elkies28.K28Z027.datum909.prime⟩
noncomputable def split : SplitData 957109 where
  t0 := Elkies28.K28Z027.datum909.translatedRoot
  t1 := Elkies28.K28Z027.datum910.translatedRoot
  t2 := Elkies28.K28Z027.datum911.translatedRoot
  exponent := Elkies28.K28Z027.datum909.exponent
  root0 := Elkies28.K28Z027.datum909.root
  root1 := Elkies28.K28Z027.datum910.root
  root2 := Elkies28.K28Z027.datum911.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75326, by decide⟩ ⟨75327, by decide⟩ ⟨75328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146216) = [(75326, 2), (75327, 2), (75328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum909 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum910 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum911 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum909 (mem376 Elkies28.K28Z027.datum909 hm0) ⟨75326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum910 (mem376 Elkies28.K28Z027.datum910 hm1) ⟨75327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum911 (mem376 Elkies28.K28Z027.datum911 hm2) ⟨75328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146216

namespace Row146217
local instance : Fact (Nat.Prime 957161) := ⟨Elkies28.K28Z027.datum913.prime⟩
noncomputable def split : SplitData 957161 where
  t0 := Elkies28.K28Z027.datum913.translatedRoot
  t1 := Elkies28.K28Z027.datum914.translatedRoot
  t2 := Elkies28.K28Z027.datum915.translatedRoot
  exponent := Elkies28.K28Z027.datum913.exponent
  root0 := Elkies28.K28Z027.datum913.root
  root1 := Elkies28.K28Z027.datum914.root
  root2 := Elkies28.K28Z027.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75330, by decide⟩ ⟨75331, by decide⟩ ⟨75332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146217) = [(75330, 2), (75331, 2), (75332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum913 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum914 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum915 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum913 (mem376 Elkies28.K28Z027.datum913 hm0) ⟨75330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum914 (mem376 Elkies28.K28Z027.datum914 hm1) ⟨75331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum915 (mem376 Elkies28.K28Z027.datum915 hm2) ⟨75332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146217

namespace Row146218
local instance : Fact (Nat.Prime 957181) := ⟨Elkies28.K28Z027.datum917.prime⟩
noncomputable def split : SplitData 957181 where
  t0 := Elkies28.K28Z027.datum917.translatedRoot
  t1 := Elkies28.K28Z027.datum918.translatedRoot
  t2 := Elkies28.K28Z027.datum919.translatedRoot
  exponent := Elkies28.K28Z027.datum917.exponent
  root0 := Elkies28.K28Z027.datum917.root
  root1 := Elkies28.K28Z027.datum918.root
  root2 := Elkies28.K28Z027.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75334, by decide⟩ ⟨75335, by decide⟩ ⟨75336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146218) = [(75334, 2), (75335, 2), (75336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum917 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum918 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum919 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum917 (mem376 Elkies28.K28Z027.datum917 hm0) ⟨75334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum918 (mem376 Elkies28.K28Z027.datum918 hm1) ⟨75335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum919 (mem376 Elkies28.K28Z027.datum919 hm2) ⟨75336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146218

namespace Row146219
local instance : Fact (Nat.Prime 957221) := ⟨Elkies28.K28Z027.datum921.prime⟩
noncomputable def split : SplitData 957221 where
  t0 := Elkies28.K28Z027.datum921.translatedRoot
  t1 := Elkies28.K28Z027.datum922.translatedRoot
  t2 := Elkies28.K28Z027.datum923.translatedRoot
  exponent := Elkies28.K28Z027.datum921.exponent
  root0 := Elkies28.K28Z027.datum921.root
  root1 := Elkies28.K28Z027.datum922.root
  root2 := Elkies28.K28Z027.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75338, by decide⟩ ⟨75339, by decide⟩ ⟨75340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146219) = [(75338, 2), (75339, 2), (75340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum921 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum922 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum923 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum921 (mem376 Elkies28.K28Z027.datum921 hm0) ⟨75338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum922 (mem376 Elkies28.K28Z027.datum922 hm1) ⟨75339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum923 (mem376 Elkies28.K28Z027.datum923 hm2) ⟨75340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146219

namespace Row146220
local instance : Fact (Nat.Prime 957247) := ⟨Elkies28.K28Z027.datum925.prime⟩
noncomputable def split : SplitData 957247 where
  t0 := Elkies28.K28Z027.datum925.translatedRoot
  t1 := Elkies28.K28Z027.datum926.translatedRoot
  t2 := Elkies28.K28Z027.datum927.translatedRoot
  exponent := Elkies28.K28Z027.datum925.exponent
  root0 := Elkies28.K28Z027.datum925.root
  root1 := Elkies28.K28Z027.datum926.root
  root2 := Elkies28.K28Z027.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75342, by decide⟩ ⟨75343, by decide⟩ ⟨75344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146220) = [(75342, 2), (75343, 2), (75344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum925 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum926 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum927 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum925 (mem376 Elkies28.K28Z027.datum925 hm0) ⟨75342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum926 (mem376 Elkies28.K28Z027.datum926 hm1) ⟨75343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum927 (mem376 Elkies28.K28Z027.datum927 hm2) ⟨75344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146220

namespace Row146221
local instance : Fact (Nat.Prime 957263) := ⟨Elkies28.K28Z027.datum928.prime⟩
noncomputable def split : SplitData 957263 where
  t0 := Elkies28.K28Z027.datum928.translatedRoot
  t1 := Elkies28.K28Z027.datum929.translatedRoot
  t2 := Elkies28.K28Z027.datum930.translatedRoot
  exponent := Elkies28.K28Z027.datum928.exponent
  root0 := Elkies28.K28Z027.datum928.root
  root1 := Elkies28.K28Z027.datum929.root
  root2 := Elkies28.K28Z027.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75345, by decide⟩ ⟨75346, by decide⟩ ⟨75347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146221) = [(75345, 2), (75346, 2), (75347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum928 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum929 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum930 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum928 (mem376 Elkies28.K28Z027.datum928 hm0) ⟨75345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum929 (mem376 Elkies28.K28Z027.datum929 hm1) ⟨75346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum930 (mem376 Elkies28.K28Z027.datum930 hm2) ⟨75347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146221

namespace Row146222
local instance : Fact (Nat.Prime 957409) := ⟨Elkies28.K28Z027.datum936.prime⟩
noncomputable def split : SplitData 957409 where
  t0 := Elkies28.K28Z027.datum936.translatedRoot
  t1 := Elkies28.K28Z027.datum937.translatedRoot
  t2 := Elkies28.K28Z027.datum938.translatedRoot
  exponent := Elkies28.K28Z027.datum936.exponent
  root0 := Elkies28.K28Z027.datum936.root
  root1 := Elkies28.K28Z027.datum937.root
  root2 := Elkies28.K28Z027.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75353, by decide⟩ ⟨75354, by decide⟩ ⟨75355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146222) = [(75353, 2), (75354, 2), (75355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum936 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum937 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum938 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum936 (mem376 Elkies28.K28Z027.datum936 hm0) ⟨75353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum937 (mem376 Elkies28.K28Z027.datum937 hm1) ⟨75354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum938 (mem376 Elkies28.K28Z027.datum938 hm2) ⟨75355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146222

namespace Row146223
local instance : Fact (Nat.Prime 957413) := ⟨Elkies28.K28Z027.datum939.prime⟩
noncomputable def split : SplitData 957413 where
  t0 := Elkies28.K28Z027.datum939.translatedRoot
  t1 := Elkies28.K28Z027.datum940.translatedRoot
  t2 := Elkies28.K28Z027.datum941.translatedRoot
  exponent := Elkies28.K28Z027.datum939.exponent
  root0 := Elkies28.K28Z027.datum939.root
  root1 := Elkies28.K28Z027.datum940.root
  root2 := Elkies28.K28Z027.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75356, by decide⟩ ⟨75357, by decide⟩ ⟨75358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146223) = [(75356, 2), (75357, 2), (75358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum939 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum940 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum941 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum939 (mem376 Elkies28.K28Z027.datum939 hm0) ⟨75356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum940 (mem376 Elkies28.K28Z027.datum940 hm1) ⟨75357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum941 (mem376 Elkies28.K28Z027.datum941 hm2) ⟨75358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146223

namespace Row146224
local instance : Fact (Nat.Prime 957419) := ⟨Elkies28.K28Z027.datum942.prime⟩
noncomputable def split : SplitData 957419 where
  t0 := Elkies28.K28Z027.datum942.translatedRoot
  t1 := Elkies28.K28Z027.datum943.translatedRoot
  t2 := Elkies28.K28Z027.datum944.translatedRoot
  exponent := Elkies28.K28Z027.datum942.exponent
  root0 := Elkies28.K28Z027.datum942.root
  root1 := Elkies28.K28Z027.datum943.root
  root2 := Elkies28.K28Z027.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75359, by decide⟩ ⟨75360, by decide⟩ ⟨75361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146224) = [(75359, 2), (75360, 2), (75361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum942 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum943 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum944 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum942 (mem376 Elkies28.K28Z027.datum942 hm0) ⟨75359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum943 (mem376 Elkies28.K28Z027.datum943 hm1) ⟨75360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum944 (mem376 Elkies28.K28Z027.datum944 hm2) ⟨75361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146224

namespace Row146225
local instance : Fact (Nat.Prime 957431) := ⟨Elkies28.K28Z027.datum945.prime⟩
noncomputable def split : SplitData 957431 where
  t0 := Elkies28.K28Z027.datum945.translatedRoot
  t1 := Elkies28.K28Z027.datum946.translatedRoot
  t2 := Elkies28.K28Z027.datum947.translatedRoot
  exponent := Elkies28.K28Z027.datum945.exponent
  root0 := Elkies28.K28Z027.datum945.root
  root1 := Elkies28.K28Z027.datum946.root
  root2 := Elkies28.K28Z027.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75362, by decide⟩ ⟨75363, by decide⟩ ⟨75364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146225) = [(75362, 2), (75363, 2), (75364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum945 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum946 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum947 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum945 (mem376 Elkies28.K28Z027.datum945 hm0) ⟨75362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum946 (mem376 Elkies28.K28Z027.datum946 hm1) ⟨75363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum947 (mem376 Elkies28.K28Z027.datum947 hm2) ⟨75364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146225

namespace Row146226
local instance : Fact (Nat.Prime 957553) := ⟨Elkies28.K28Z027.datum950.prime⟩
noncomputable def split : SplitData 957553 where
  t0 := Elkies28.K28Z027.datum950.translatedRoot
  t1 := Elkies28.K28Z027.datum951.translatedRoot
  t2 := Elkies28.K28Z027.datum952.translatedRoot
  exponent := Elkies28.K28Z027.datum950.exponent
  root0 := Elkies28.K28Z027.datum950.root
  root1 := Elkies28.K28Z027.datum951.root
  root2 := Elkies28.K28Z027.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75367, by decide⟩ ⟨75368, by decide⟩ ⟨75369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146226) = [(75367, 2), (75368, 2), (75369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum950 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum951 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum952 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum950 (mem376 Elkies28.K28Z027.datum950 hm0) ⟨75367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum951 (mem376 Elkies28.K28Z027.datum951 hm1) ⟨75368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum952 (mem376 Elkies28.K28Z027.datum952 hm2) ⟨75369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146226

namespace Row146227
local instance : Fact (Nat.Prime 957563) := ⟨Elkies28.K28Z027.datum953.prime⟩
noncomputable def split : SplitData 957563 where
  t0 := Elkies28.K28Z027.datum953.translatedRoot
  t1 := Elkies28.K28Z027.datum954.translatedRoot
  t2 := Elkies28.K28Z027.datum955.translatedRoot
  exponent := Elkies28.K28Z027.datum953.exponent
  root0 := Elkies28.K28Z027.datum953.root
  root1 := Elkies28.K28Z027.datum954.root
  root2 := Elkies28.K28Z027.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75370, by decide⟩ ⟨75371, by decide⟩ ⟨75372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146227) = [(75370, 2), (75371, 2), (75372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum953 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum954 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum955 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum953 (mem376 Elkies28.K28Z027.datum953 hm0) ⟨75370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum954 (mem376 Elkies28.K28Z027.datum954 hm1) ⟨75371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum955 (mem376 Elkies28.K28Z027.datum955 hm2) ⟨75372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146227

namespace Row146228
local instance : Fact (Nat.Prime 957703) := ⟨Elkies28.K28Z027.datum961.prime⟩
noncomputable def split : SplitData 957703 where
  t0 := Elkies28.K28Z027.datum961.translatedRoot
  t1 := Elkies28.K28Z027.datum962.translatedRoot
  t2 := Elkies28.K28Z027.datum963.translatedRoot
  exponent := Elkies28.K28Z027.datum961.exponent
  root0 := Elkies28.K28Z027.datum961.root
  root1 := Elkies28.K28Z027.datum962.root
  root2 := Elkies28.K28Z027.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75378, by decide⟩ ⟨75379, by decide⟩ ⟨75380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146228) = [(75378, 2), (75379, 2), (75380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum961 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum962 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum963 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum961 (mem376 Elkies28.K28Z027.datum961 hm0) ⟨75378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum962 (mem376 Elkies28.K28Z027.datum962 hm1) ⟨75379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum963 (mem376 Elkies28.K28Z027.datum963 hm2) ⟨75380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146228

namespace Row146229
local instance : Fact (Nat.Prime 958141) := ⟨Elkies28.K28Z027.datum975.prime⟩
noncomputable def split : SplitData 958141 where
  t0 := Elkies28.K28Z027.datum975.translatedRoot
  t1 := Elkies28.K28Z027.datum976.translatedRoot
  t2 := Elkies28.K28Z027.datum977.translatedRoot
  exponent := Elkies28.K28Z027.datum975.exponent
  root0 := Elkies28.K28Z027.datum975.root
  root1 := Elkies28.K28Z027.datum976.root
  root2 := Elkies28.K28Z027.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75392, by decide⟩ ⟨75393, by decide⟩ ⟨75394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146229) = [(75392, 2), (75393, 2), (75394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum975 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum976 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum977 ∈ Elkies28.K28C376.rawData := by simp [Elkies28.K28C376.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum975 (mem376 Elkies28.K28Z027.datum975 hm0) ⟨75392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum976 (mem376 Elkies28.K28Z027.datum976 hm1) ⟨75393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum977 (mem376 Elkies28.K28Z027.datum977 hm2) ⟨75394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146229

namespace Row146230
local instance : Fact (Nat.Prime 958343) := ⟨Elkies28.K28Z027.datum986.prime⟩
noncomputable def split : SplitData 958343 where
  t0 := Elkies28.K28Z027.datum986.translatedRoot
  t1 := Elkies28.K28Z027.datum987.translatedRoot
  t2 := Elkies28.K28Z027.datum988.translatedRoot
  exponent := Elkies28.K28Z027.datum986.exponent
  root0 := Elkies28.K28Z027.datum986.root
  root1 := Elkies28.K28Z027.datum987.root
  root2 := Elkies28.K28Z027.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75403, by decide⟩ ⟨75404, by decide⟩ ⟨75405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146230) = [(75403, 2), (75404, 2), (75405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum986 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum987 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum988 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum986 (mem377 Elkies28.K28Z027.datum986 hm0) ⟨75403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum987 (mem377 Elkies28.K28Z027.datum987 hm1) ⟨75404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum988 (mem377 Elkies28.K28Z027.datum988 hm2) ⟨75405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146230

namespace Row146231
local instance : Fact (Nat.Prime 958367) := ⟨Elkies28.K28Z027.datum992.prime⟩
noncomputable def split : SplitData 958367 where
  t0 := Elkies28.K28Z027.datum992.translatedRoot
  t1 := Elkies28.K28Z027.datum993.translatedRoot
  t2 := Elkies28.K28Z027.datum994.translatedRoot
  exponent := Elkies28.K28Z027.datum992.exponent
  root0 := Elkies28.K28Z027.datum992.root
  root1 := Elkies28.K28Z027.datum993.root
  root2 := Elkies28.K28Z027.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75409, by decide⟩ ⟨75410, by decide⟩ ⟨75411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146231) = [(75409, 2), (75410, 2), (75411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum992 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum993 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum994 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum992 (mem377 Elkies28.K28Z027.datum992 hm0) ⟨75409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum993 (mem377 Elkies28.K28Z027.datum993 hm1) ⟨75410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum994 (mem377 Elkies28.K28Z027.datum994 hm2) ⟨75411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146231

namespace Row146232
local instance : Fact (Nat.Prime 958423) := ⟨Elkies28.K28Z027.datum997.prime⟩
noncomputable def split : SplitData 958423 where
  t0 := Elkies28.K28Z027.datum997.translatedRoot
  t1 := Elkies28.K28Z027.datum998.translatedRoot
  t2 := Elkies28.K28Z027.datum999.translatedRoot
  exponent := Elkies28.K28Z027.datum997.exponent
  root0 := Elkies28.K28Z027.datum997.root
  root1 := Elkies28.K28Z027.datum998.root
  root2 := Elkies28.K28Z027.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75414, by decide⟩ ⟨75415, by decide⟩ ⟨75416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146232) = [(75414, 2), (75415, 2), (75416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum997 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum998 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum999 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum997 (mem377 Elkies28.K28Z027.datum997 hm0) ⟨75414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum998 (mem377 Elkies28.K28Z027.datum998 hm1) ⟨75415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum999 (mem377 Elkies28.K28Z027.datum999 hm2) ⟨75416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146232

namespace Row146233
local instance : Fact (Nat.Prime 958439) := ⟨Elkies28.K28Z028.datum000.prime⟩
noncomputable def split : SplitData 958439 where
  t0 := Elkies28.K28Z028.datum000.translatedRoot
  t1 := Elkies28.K28Z028.datum001.translatedRoot
  t2 := Elkies28.K28Z028.datum002.translatedRoot
  exponent := Elkies28.K28Z028.datum000.exponent
  root0 := Elkies28.K28Z028.datum000.root
  root1 := Elkies28.K28Z028.datum001.root
  root2 := Elkies28.K28Z028.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75417, by decide⟩ ⟨75418, by decide⟩ ⟨75419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146233) = [(75417, 2), (75418, 2), (75419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum000 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum001 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum002 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum000 (mem377 Elkies28.K28Z028.datum000 hm0) ⟨75417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum001 (mem377 Elkies28.K28Z028.datum001 hm1) ⟨75418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum002 (mem377 Elkies28.K28Z028.datum002 hm2) ⟨75419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146233

namespace Row146234
local instance : Fact (Nat.Prime 958553) := ⟨Elkies28.K28Z028.datum009.prime⟩
noncomputable def split : SplitData 958553 where
  t0 := Elkies28.K28Z028.datum009.translatedRoot
  t1 := Elkies28.K28Z028.datum010.translatedRoot
  t2 := Elkies28.K28Z028.datum011.translatedRoot
  exponent := Elkies28.K28Z028.datum009.exponent
  root0 := Elkies28.K28Z028.datum009.root
  root1 := Elkies28.K28Z028.datum010.root
  root2 := Elkies28.K28Z028.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75426, by decide⟩ ⟨75427, by decide⟩ ⟨75428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146234) = [(75426, 2), (75427, 2), (75428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum009 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum010 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum011 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum009 (mem377 Elkies28.K28Z028.datum009 hm0) ⟨75426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum010 (mem377 Elkies28.K28Z028.datum010 hm1) ⟨75427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum011 (mem377 Elkies28.K28Z028.datum011 hm2) ⟨75428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146234

namespace Row146235
local instance : Fact (Nat.Prime 958637) := ⟨Elkies28.K28Z028.datum015.prime⟩
noncomputable def split : SplitData 958637 where
  t0 := Elkies28.K28Z028.datum015.translatedRoot
  t1 := Elkies28.K28Z028.datum016.translatedRoot
  t2 := Elkies28.K28Z028.datum017.translatedRoot
  exponent := Elkies28.K28Z028.datum015.exponent
  root0 := Elkies28.K28Z028.datum015.root
  root1 := Elkies28.K28Z028.datum016.root
  root2 := Elkies28.K28Z028.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75432, by decide⟩ ⟨75433, by decide⟩ ⟨75434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146235) = [(75432, 2), (75433, 2), (75434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum015 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum016 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum017 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum015 (mem377 Elkies28.K28Z028.datum015 hm0) ⟨75432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum016 (mem377 Elkies28.K28Z028.datum016 hm1) ⟨75433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum017 (mem377 Elkies28.K28Z028.datum017 hm2) ⟨75434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146235

namespace Row146236
local instance : Fact (Nat.Prime 958739) := ⟨Elkies28.K28Z028.datum022.prime⟩
noncomputable def split : SplitData 958739 where
  t0 := Elkies28.K28Z028.datum022.translatedRoot
  t1 := Elkies28.K28Z028.datum023.translatedRoot
  t2 := Elkies28.K28Z028.datum024.translatedRoot
  exponent := Elkies28.K28Z028.datum022.exponent
  root0 := Elkies28.K28Z028.datum022.root
  root1 := Elkies28.K28Z028.datum023.root
  root2 := Elkies28.K28Z028.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75439, by decide⟩ ⟨75440, by decide⟩ ⟨75441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146236) = [(75439, 2), (75440, 2), (75441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum022 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum023 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum024 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum022 (mem377 Elkies28.K28Z028.datum022 hm0) ⟨75439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum023 (mem377 Elkies28.K28Z028.datum023 hm1) ⟨75440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum024 (mem377 Elkies28.K28Z028.datum024 hm2) ⟨75441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146236

namespace Row146237
local instance : Fact (Nat.Prime 958777) := ⟨Elkies28.K28Z028.datum025.prime⟩
noncomputable def split : SplitData 958777 where
  t0 := Elkies28.K28Z028.datum025.translatedRoot
  t1 := Elkies28.K28Z028.datum026.translatedRoot
  t2 := Elkies28.K28Z028.datum027.translatedRoot
  exponent := Elkies28.K28Z028.datum025.exponent
  root0 := Elkies28.K28Z028.datum025.root
  root1 := Elkies28.K28Z028.datum026.root
  root2 := Elkies28.K28Z028.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75442, by decide⟩ ⟨75443, by decide⟩ ⟨75444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146237) = [(75442, 2), (75443, 2), (75444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum025 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum026 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum027 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum025 (mem377 Elkies28.K28Z028.datum025 hm0) ⟨75442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum026 (mem377 Elkies28.K28Z028.datum026 hm1) ⟨75443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum027 (mem377 Elkies28.K28Z028.datum027 hm2) ⟨75444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146237

namespace Row146238
local instance : Fact (Nat.Prime 958871) := ⟨Elkies28.K28Z028.datum033.prime⟩
noncomputable def split : SplitData 958871 where
  t0 := Elkies28.K28Z028.datum033.translatedRoot
  t1 := Elkies28.K28Z028.datum034.translatedRoot
  t2 := Elkies28.K28Z028.datum035.translatedRoot
  exponent := Elkies28.K28Z028.datum033.exponent
  root0 := Elkies28.K28Z028.datum033.root
  root1 := Elkies28.K28Z028.datum034.root
  root2 := Elkies28.K28Z028.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75450, by decide⟩ ⟨75451, by decide⟩ ⟨75452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146238) = [(75450, 2), (75451, 2), (75452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum033 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum034 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum035 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum033 (mem377 Elkies28.K28Z028.datum033 hm0) ⟨75450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum034 (mem377 Elkies28.K28Z028.datum034 hm1) ⟨75451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum035 (mem377 Elkies28.K28Z028.datum035 hm2) ⟨75452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146238

namespace Row146239
local instance : Fact (Nat.Prime 958973) := ⟨Elkies28.K28Z028.datum042.prime⟩
noncomputable def split : SplitData 958973 where
  t0 := Elkies28.K28Z028.datum042.translatedRoot
  t1 := Elkies28.K28Z028.datum043.translatedRoot
  t2 := Elkies28.K28Z028.datum044.translatedRoot
  exponent := Elkies28.K28Z028.datum042.exponent
  root0 := Elkies28.K28Z028.datum042.root
  root1 := Elkies28.K28Z028.datum043.root
  root2 := Elkies28.K28Z028.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75459, by decide⟩ ⟨75460, by decide⟩ ⟨75461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146239) = [(75459, 2), (75460, 2), (75461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum042 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum043 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum044 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum042 (mem377 Elkies28.K28Z028.datum042 hm0) ⟨75459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum043 (mem377 Elkies28.K28Z028.datum043 hm1) ⟨75460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum044 (mem377 Elkies28.K28Z028.datum044 hm2) ⟨75461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146239

namespace Row146240
local instance : Fact (Nat.Prime 959093) := ⟨Elkies28.K28Z028.datum047.prime⟩
noncomputable def split : SplitData 959093 where
  t0 := Elkies28.K28Z028.datum047.translatedRoot
  t1 := Elkies28.K28Z028.datum048.translatedRoot
  t2 := Elkies28.K28Z028.datum049.translatedRoot
  exponent := Elkies28.K28Z028.datum047.exponent
  root0 := Elkies28.K28Z028.datum047.root
  root1 := Elkies28.K28Z028.datum048.root
  root2 := Elkies28.K28Z028.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75464, by decide⟩ ⟨75465, by decide⟩ ⟨75466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146240) = [(75464, 2), (75465, 2), (75466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum047 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum048 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum049 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum047 (mem377 Elkies28.K28Z028.datum047 hm0) ⟨75464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum048 (mem377 Elkies28.K28Z028.datum048 hm1) ⟨75465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum049 (mem377 Elkies28.K28Z028.datum049 hm2) ⟨75466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146240

namespace Row146241
local instance : Fact (Nat.Prime 959099) := ⟨Elkies28.K28Z028.datum050.prime⟩
noncomputable def split : SplitData 959099 where
  t0 := Elkies28.K28Z028.datum050.translatedRoot
  t1 := Elkies28.K28Z028.datum051.translatedRoot
  t2 := Elkies28.K28Z028.datum052.translatedRoot
  exponent := Elkies28.K28Z028.datum050.exponent
  root0 := Elkies28.K28Z028.datum050.root
  root1 := Elkies28.K28Z028.datum051.root
  root2 := Elkies28.K28Z028.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75467, by decide⟩ ⟨75468, by decide⟩ ⟨75469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146241) = [(75467, 2), (75468, 2), (75469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum050 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum051 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum052 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum050 (mem377 Elkies28.K28Z028.datum050 hm0) ⟨75467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum051 (mem377 Elkies28.K28Z028.datum051 hm1) ⟨75468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum052 (mem377 Elkies28.K28Z028.datum052 hm2) ⟨75469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146241

namespace Row146242
local instance : Fact (Nat.Prime 959267) := ⟨Elkies28.K28Z028.datum061.prime⟩
noncomputable def split : SplitData 959267 where
  t0 := Elkies28.K28Z028.datum061.translatedRoot
  t1 := Elkies28.K28Z028.datum062.translatedRoot
  t2 := Elkies28.K28Z028.datum063.translatedRoot
  exponent := Elkies28.K28Z028.datum061.exponent
  root0 := Elkies28.K28Z028.datum061.root
  root1 := Elkies28.K28Z028.datum062.root
  root2 := Elkies28.K28Z028.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75478, by decide⟩ ⟨75479, by decide⟩ ⟨75480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146242) = [(75478, 2), (75479, 2), (75480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum061 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum062 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum063 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum061 (mem377 Elkies28.K28Z028.datum061 hm0) ⟨75478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum062 (mem377 Elkies28.K28Z028.datum062 hm1) ⟨75479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum063 (mem377 Elkies28.K28Z028.datum063 hm2) ⟨75480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146242

namespace Row146243
local instance : Fact (Nat.Prime 959323) := ⟨Elkies28.K28Z028.datum064.prime⟩
noncomputable def split : SplitData 959323 where
  t0 := Elkies28.K28Z028.datum064.translatedRoot
  t1 := Elkies28.K28Z028.datum065.translatedRoot
  t2 := Elkies28.K28Z028.datum066.translatedRoot
  exponent := Elkies28.K28Z028.datum064.exponent
  root0 := Elkies28.K28Z028.datum064.root
  root1 := Elkies28.K28Z028.datum065.root
  root2 := Elkies28.K28Z028.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75481, by decide⟩ ⟨75482, by decide⟩ ⟨75483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146243) = [(75481, 2), (75482, 2), (75483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum064 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum065 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum066 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum064 (mem377 Elkies28.K28Z028.datum064 hm0) ⟨75481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum065 (mem377 Elkies28.K28Z028.datum065 hm1) ⟨75482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum066 (mem377 Elkies28.K28Z028.datum066 hm2) ⟨75483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146243

namespace Row146244
local instance : Fact (Nat.Prime 959383) := ⟨Elkies28.K28Z028.datum071.prime⟩
noncomputable def split : SplitData 959383 where
  t0 := Elkies28.K28Z028.datum071.translatedRoot
  t1 := Elkies28.K28Z028.datum072.translatedRoot
  t2 := Elkies28.K28Z028.datum073.translatedRoot
  exponent := Elkies28.K28Z028.datum071.exponent
  root0 := Elkies28.K28Z028.datum071.root
  root1 := Elkies28.K28Z028.datum072.root
  root2 := Elkies28.K28Z028.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75488, by decide⟩ ⟨75489, by decide⟩ ⟨75490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146244) = [(75488, 2), (75489, 2), (75490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum071 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum072 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum073 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum071 (mem377 Elkies28.K28Z028.datum071 hm0) ⟨75488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum072 (mem377 Elkies28.K28Z028.datum072 hm1) ⟨75489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum073 (mem377 Elkies28.K28Z028.datum073 hm2) ⟨75490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146244

namespace Row146245
local instance : Fact (Nat.Prime 959471) := ⟨Elkies28.K28Z028.datum078.prime⟩
noncomputable def split : SplitData 959471 where
  t0 := Elkies28.K28Z028.datum078.translatedRoot
  t1 := Elkies28.K28Z028.datum079.translatedRoot
  t2 := Elkies28.K28Z028.datum080.translatedRoot
  exponent := Elkies28.K28Z028.datum078.exponent
  root0 := Elkies28.K28Z028.datum078.root
  root1 := Elkies28.K28Z028.datum079.root
  root2 := Elkies28.K28Z028.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75495, by decide⟩ ⟨75496, by decide⟩ ⟨75497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146245) = [(75495, 2), (75496, 2), (75497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum078 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum079 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum080 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum078 (mem377 Elkies28.K28Z028.datum078 hm0) ⟨75495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum079 (mem377 Elkies28.K28Z028.datum079 hm1) ⟨75496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum080 (mem377 Elkies28.K28Z028.datum080 hm2) ⟨75497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146245

namespace Row146246
local instance : Fact (Nat.Prime 959773) := ⟨Elkies28.K28Z028.datum093.prime⟩
noncomputable def split : SplitData 959773 where
  t0 := Elkies28.K28Z028.datum093.translatedRoot
  t1 := Elkies28.K28Z028.datum094.translatedRoot
  t2 := Elkies28.K28Z028.datum095.translatedRoot
  exponent := Elkies28.K28Z028.datum093.exponent
  root0 := Elkies28.K28Z028.datum093.root
  root1 := Elkies28.K28Z028.datum094.root
  root2 := Elkies28.K28Z028.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75510, by decide⟩ ⟨75511, by decide⟩ ⟨75512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146246) = [(75510, 2), (75511, 2), (75512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum093 (mem377 Elkies28.K28Z028.datum093 hm0) ⟨75510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum094 (mem377 Elkies28.K28Z028.datum094 hm1) ⟨75511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum095 (mem377 Elkies28.K28Z028.datum095 hm2) ⟨75512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146246

namespace Row146247
local instance : Fact (Nat.Prime 959831) := ⟨Elkies28.K28Z028.datum097.prime⟩
noncomputable def split : SplitData 959831 where
  t0 := Elkies28.K28Z028.datum097.translatedRoot
  t1 := Elkies28.K28Z028.datum098.translatedRoot
  t2 := Elkies28.K28Z028.datum099.translatedRoot
  exponent := Elkies28.K28Z028.datum097.exponent
  root0 := Elkies28.K28Z028.datum097.root
  root1 := Elkies28.K28Z028.datum098.root
  root2 := Elkies28.K28Z028.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75514, by decide⟩ ⟨75515, by decide⟩ ⟨75516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146247) = [(75514, 2), (75515, 2), (75516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum097 (mem377 Elkies28.K28Z028.datum097 hm0) ⟨75514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum098 (mem377 Elkies28.K28Z028.datum098 hm1) ⟨75515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum099 (mem377 Elkies28.K28Z028.datum099 hm2) ⟨75516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146247

def part000 : List (Fin 149155) := [rowFin 146148, rowFin 146149, rowFin 146150, rowFin 146151, rowFin 146152, rowFin 146153, rowFin 146154, rowFin 146155, rowFin 146156, rowFin 146157]

def part001 : List (Fin 149155) := [rowFin 146158, rowFin 146159, rowFin 146160, rowFin 146161, rowFin 146162, rowFin 146163, rowFin 146164, rowFin 146165, rowFin 146166, rowFin 146167]

def part002 : List (Fin 149155) := [rowFin 146168, rowFin 146169, rowFin 146170, rowFin 146171, rowFin 146172, rowFin 146173, rowFin 146174, rowFin 146175, rowFin 146176, rowFin 146177]

def part003 : List (Fin 149155) := [rowFin 146178, rowFin 146179, rowFin 146180, rowFin 146181, rowFin 146182, rowFin 146183, rowFin 146184, rowFin 146185, rowFin 146186, rowFin 146187]

def part004 : List (Fin 149155) := [rowFin 146188, rowFin 146189, rowFin 146190, rowFin 146191, rowFin 146192, rowFin 146193, rowFin 146194, rowFin 146195, rowFin 146196, rowFin 146197]

def part005 : List (Fin 149155) := [rowFin 146198, rowFin 146199, rowFin 146200, rowFin 146201, rowFin 146202, rowFin 146203, rowFin 146204, rowFin 146205, rowFin 146206, rowFin 146207]

def part006 : List (Fin 149155) := [rowFin 146208, rowFin 146209, rowFin 146210, rowFin 146211, rowFin 146212, rowFin 146213, rowFin 146214, rowFin 146215, rowFin 146216, rowFin 146217]

def part007 : List (Fin 149155) := [rowFin 146218, rowFin 146219, rowFin 146220, rowFin 146221, rowFin 146222, rowFin 146223, rowFin 146224, rowFin 146225, rowFin 146226, rowFin 146227]

def part008 : List (Fin 149155) := [rowFin 146228, rowFin 146229, rowFin 146230, rowFin 146231, rowFin 146232, rowFin 146233, rowFin 146234, rowFin 146235, rowFin 146236, rowFin 146237]

def part009 : List (Fin 149155) := [rowFin 146238, rowFin 146239, rowFin 146240, rowFin 146241, rowFin 146242, rowFin 146243, rowFin 146244, rowFin 146245, rowFin 146246, rowFin 146247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146148.done (And.intro Row146149.done (And.intro Row146150.done (And.intro Row146151.done (And.intro Row146152.done (And.intro Row146153.done (And.intro Row146154.done (And.intro Row146155.done (And.intro Row146156.done (Row146157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146158.done (And.intro Row146159.done (And.intro Row146160.done (And.intro Row146161.done (And.intro Row146162.done (And.intro Row146163.done (And.intro Row146164.done (And.intro Row146165.done (And.intro Row146166.done (Row146167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146168.done (And.intro Row146169.done (And.intro Row146170.done (And.intro Row146171.done (And.intro Row146172.done (And.intro Row146173.done (And.intro Row146174.done (And.intro Row146175.done (And.intro Row146176.done (Row146177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146178.done (And.intro Row146179.done (And.intro Row146180.done (And.intro Row146181.done (And.intro Row146182.done (And.intro Row146183.done (And.intro Row146184.done (And.intro Row146185.done (And.intro Row146186.done (Row146187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146188.done (And.intro Row146189.done (And.intro Row146190.done (And.intro Row146191.done (And.intro Row146192.done (And.intro Row146193.done (And.intro Row146194.done (And.intro Row146195.done (And.intro Row146196.done (Row146197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146198.done (And.intro Row146199.done (And.intro Row146200.done (And.intro Row146201.done (And.intro Row146202.done (And.intro Row146203.done (And.intro Row146204.done (And.intro Row146205.done (And.intro Row146206.done (Row146207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146208.done (And.intro Row146209.done (And.intro Row146210.done (And.intro Row146211.done (And.intro Row146212.done (And.intro Row146213.done (And.intro Row146214.done (And.intro Row146215.done (And.intro Row146216.done (Row146217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146218.done (And.intro Row146219.done (And.intro Row146220.done (And.intro Row146221.done (And.intro Row146222.done (And.intro Row146223.done (And.intro Row146224.done (And.intro Row146225.done (And.intro Row146226.done (Row146227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146228.done (And.intro Row146229.done (And.intro Row146230.done (And.intro Row146231.done (And.intro Row146232.done (And.intro Row146233.done (And.intro Row146234.done (And.intro Row146235.done (And.intro Row146236.done (Row146237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146238.done (And.intro Row146239.done (And.intro Row146240.done (And.intro Row146241.done (And.intro Row146242.done (And.intro Row146243.done (And.intro Row146244.done (And.intro Row146245.done (And.intro Row146246.done (Row146247.done)))))))))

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
end Elkies28.ScalarShards.G126
