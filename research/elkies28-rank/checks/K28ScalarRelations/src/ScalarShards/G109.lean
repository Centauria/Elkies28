import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z017
import roots.K28Z018

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G109
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem324 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C324.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem325 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C325.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem326 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C326.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem327 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C327.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row144448
local instance : Fact (Nat.Prime 816131) := ⟨Elkies28.K28Z017.datum470.prime⟩
noncomputable def split : SplitData 816131 where
  t0 := Elkies28.K28Z017.datum470.translatedRoot
  t1 := Elkies28.K28Z017.datum471.translatedRoot
  t2 := Elkies28.K28Z017.datum472.translatedRoot
  exponent := Elkies28.K28Z017.datum470.exponent
  root0 := Elkies28.K28Z017.datum470.root
  root1 := Elkies28.K28Z017.datum471.root
  root2 := Elkies28.K28Z017.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64887, by decide⟩ ⟨64888, by decide⟩ ⟨64889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144448) = [(64887, 2), (64888, 2), (64889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum470 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum471 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum472 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum470 (mem324 Elkies28.K28Z017.datum470 hm0) ⟨64887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum471 (mem324 Elkies28.K28Z017.datum471 hm1) ⟨64888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum472 (mem324 Elkies28.K28Z017.datum472 hm2) ⟨64889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144448

namespace Row144449
local instance : Fact (Nat.Prime 816161) := ⟨Elkies28.K28Z017.datum474.prime⟩
noncomputable def split : SplitData 816161 where
  t0 := Elkies28.K28Z017.datum474.translatedRoot
  t1 := Elkies28.K28Z017.datum475.translatedRoot
  t2 := Elkies28.K28Z017.datum476.translatedRoot
  exponent := Elkies28.K28Z017.datum474.exponent
  root0 := Elkies28.K28Z017.datum474.root
  root1 := Elkies28.K28Z017.datum475.root
  root2 := Elkies28.K28Z017.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64891, by decide⟩ ⟨64892, by decide⟩ ⟨64893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144449) = [(64891, 2), (64892, 2), (64893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum474 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum475 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum476 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum474 (mem324 Elkies28.K28Z017.datum474 hm0) ⟨64891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum475 (mem324 Elkies28.K28Z017.datum475 hm1) ⟨64892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum476 (mem324 Elkies28.K28Z017.datum476 hm2) ⟨64893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144449

namespace Row144450
local instance : Fact (Nat.Prime 816169) := ⟨Elkies28.K28Z017.datum478.prime⟩
noncomputable def split : SplitData 816169 where
  t0 := Elkies28.K28Z017.datum478.translatedRoot
  t1 := Elkies28.K28Z017.datum479.translatedRoot
  t2 := Elkies28.K28Z017.datum480.translatedRoot
  exponent := Elkies28.K28Z017.datum478.exponent
  root0 := Elkies28.K28Z017.datum478.root
  root1 := Elkies28.K28Z017.datum479.root
  root2 := Elkies28.K28Z017.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64895, by decide⟩ ⟨64896, by decide⟩ ⟨64897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144450) = [(64895, 2), (64896, 2), (64897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum478 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum479 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum480 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum478 (mem324 Elkies28.K28Z017.datum478 hm0) ⟨64895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum479 (mem324 Elkies28.K28Z017.datum479 hm1) ⟨64896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum480 (mem324 Elkies28.K28Z017.datum480 hm2) ⟨64897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144450

namespace Row144451
local instance : Fact (Nat.Prime 816203) := ⟨Elkies28.K28Z017.datum482.prime⟩
noncomputable def split : SplitData 816203 where
  t0 := Elkies28.K28Z017.datum482.translatedRoot
  t1 := Elkies28.K28Z017.datum483.translatedRoot
  t2 := Elkies28.K28Z017.datum484.translatedRoot
  exponent := Elkies28.K28Z017.datum482.exponent
  root0 := Elkies28.K28Z017.datum482.root
  root1 := Elkies28.K28Z017.datum483.root
  root2 := Elkies28.K28Z017.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64899, by decide⟩ ⟨64900, by decide⟩ ⟨64901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144451) = [(64899, 2), (64900, 2), (64901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum482 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum483 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum484 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum482 (mem324 Elkies28.K28Z017.datum482 hm0) ⟨64899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum483 (mem324 Elkies28.K28Z017.datum483 hm1) ⟨64900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum484 (mem324 Elkies28.K28Z017.datum484 hm2) ⟨64901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144451

namespace Row144452
local instance : Fact (Nat.Prime 816209) := ⟨Elkies28.K28Z017.datum485.prime⟩
noncomputable def split : SplitData 816209 where
  t0 := Elkies28.K28Z017.datum485.translatedRoot
  t1 := Elkies28.K28Z017.datum486.translatedRoot
  t2 := Elkies28.K28Z017.datum487.translatedRoot
  exponent := Elkies28.K28Z017.datum485.exponent
  root0 := Elkies28.K28Z017.datum485.root
  root1 := Elkies28.K28Z017.datum486.root
  root2 := Elkies28.K28Z017.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64902, by decide⟩ ⟨64903, by decide⟩ ⟨64904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144452) = [(64902, 2), (64903, 2), (64904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum485 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum486 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum487 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum485 (mem324 Elkies28.K28Z017.datum485 hm0) ⟨64902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum486 (mem324 Elkies28.K28Z017.datum486 hm1) ⟨64903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum487 (mem324 Elkies28.K28Z017.datum487 hm2) ⟨64904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144452

namespace Row144453
local instance : Fact (Nat.Prime 816227) := ⟨Elkies28.K28Z017.datum488.prime⟩
noncomputable def split : SplitData 816227 where
  t0 := Elkies28.K28Z017.datum488.translatedRoot
  t1 := Elkies28.K28Z017.datum489.translatedRoot
  t2 := Elkies28.K28Z017.datum490.translatedRoot
  exponent := Elkies28.K28Z017.datum488.exponent
  root0 := Elkies28.K28Z017.datum488.root
  root1 := Elkies28.K28Z017.datum489.root
  root2 := Elkies28.K28Z017.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64905, by decide⟩ ⟨64906, by decide⟩ ⟨64907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144453) = [(64905, 2), (64906, 2), (64907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum488 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum489 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum490 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum488 (mem324 Elkies28.K28Z017.datum488 hm0) ⟨64905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum489 (mem324 Elkies28.K28Z017.datum489 hm1) ⟨64906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum490 (mem324 Elkies28.K28Z017.datum490 hm2) ⟨64907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144453

namespace Row144454
local instance : Fact (Nat.Prime 816317) := ⟨Elkies28.K28Z017.datum494.prime⟩
noncomputable def split : SplitData 816317 where
  t0 := Elkies28.K28Z017.datum494.translatedRoot
  t1 := Elkies28.K28Z017.datum495.translatedRoot
  t2 := Elkies28.K28Z017.datum496.translatedRoot
  exponent := Elkies28.K28Z017.datum494.exponent
  root0 := Elkies28.K28Z017.datum494.root
  root1 := Elkies28.K28Z017.datum495.root
  root2 := Elkies28.K28Z017.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64911, by decide⟩ ⟨64912, by decide⟩ ⟨64913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144454) = [(64911, 2), (64912, 2), (64913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum494 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum495 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum496 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum494 (mem324 Elkies28.K28Z017.datum494 hm0) ⟨64911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum495 (mem324 Elkies28.K28Z017.datum495 hm1) ⟨64912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum496 (mem324 Elkies28.K28Z017.datum496 hm2) ⟨64913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144454

namespace Row144455
local instance : Fact (Nat.Prime 816329) := ⟨Elkies28.K28Z017.datum497.prime⟩
noncomputable def split : SplitData 816329 where
  t0 := Elkies28.K28Z017.datum497.translatedRoot
  t1 := Elkies28.K28Z017.datum498.translatedRoot
  t2 := Elkies28.K28Z017.datum499.translatedRoot
  exponent := Elkies28.K28Z017.datum497.exponent
  root0 := Elkies28.K28Z017.datum497.root
  root1 := Elkies28.K28Z017.datum498.root
  root2 := Elkies28.K28Z017.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64914, by decide⟩ ⟨64915, by decide⟩ ⟨64916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144455) = [(64914, 2), (64915, 2), (64916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum497 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum498 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum499 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum497 (mem324 Elkies28.K28Z017.datum497 hm0) ⟨64914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum498 (mem324 Elkies28.K28Z017.datum498 hm1) ⟨64915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum499 (mem324 Elkies28.K28Z017.datum499 hm2) ⟨64916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144455

namespace Row144456
local instance : Fact (Nat.Prime 816341) := ⟨Elkies28.K28Z017.datum500.prime⟩
noncomputable def split : SplitData 816341 where
  t0 := Elkies28.K28Z017.datum500.translatedRoot
  t1 := Elkies28.K28Z017.datum501.translatedRoot
  t2 := Elkies28.K28Z017.datum502.translatedRoot
  exponent := Elkies28.K28Z017.datum500.exponent
  root0 := Elkies28.K28Z017.datum500.root
  root1 := Elkies28.K28Z017.datum501.root
  root2 := Elkies28.K28Z017.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64917, by decide⟩ ⟨64918, by decide⟩ ⟨64919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144456) = [(64917, 2), (64918, 2), (64919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum500 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum501 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum502 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum500 (mem324 Elkies28.K28Z017.datum500 hm0) ⟨64917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum501 (mem324 Elkies28.K28Z017.datum501 hm1) ⟨64918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum502 (mem324 Elkies28.K28Z017.datum502 hm2) ⟨64919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144456

namespace Row144457
local instance : Fact (Nat.Prime 816353) := ⟨Elkies28.K28Z017.datum503.prime⟩
noncomputable def split : SplitData 816353 where
  t0 := Elkies28.K28Z017.datum503.translatedRoot
  t1 := Elkies28.K28Z017.datum504.translatedRoot
  t2 := Elkies28.K28Z017.datum505.translatedRoot
  exponent := Elkies28.K28Z017.datum503.exponent
  root0 := Elkies28.K28Z017.datum503.root
  root1 := Elkies28.K28Z017.datum504.root
  root2 := Elkies28.K28Z017.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64920, by decide⟩ ⟨64921, by decide⟩ ⟨64922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144457) = [(64920, 2), (64921, 2), (64922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum503 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum504 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum505 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum503 (mem324 Elkies28.K28Z017.datum503 hm0) ⟨64920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum504 (mem324 Elkies28.K28Z017.datum504 hm1) ⟨64921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum505 (mem324 Elkies28.K28Z017.datum505 hm2) ⟨64922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144457

namespace Row144458
local instance : Fact (Nat.Prime 816377) := ⟨Elkies28.K28Z017.datum507.prime⟩
noncomputable def split : SplitData 816377 where
  t0 := Elkies28.K28Z017.datum507.translatedRoot
  t1 := Elkies28.K28Z017.datum508.translatedRoot
  t2 := Elkies28.K28Z017.datum509.translatedRoot
  exponent := Elkies28.K28Z017.datum507.exponent
  root0 := Elkies28.K28Z017.datum507.root
  root1 := Elkies28.K28Z017.datum508.root
  root2 := Elkies28.K28Z017.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64924, by decide⟩ ⟨64925, by decide⟩ ⟨64926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144458) = [(64924, 2), (64925, 2), (64926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum507 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum508 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum509 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum507 (mem324 Elkies28.K28Z017.datum507 hm0) ⟨64924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum508 (mem324 Elkies28.K28Z017.datum508 hm1) ⟨64925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum509 (mem324 Elkies28.K28Z017.datum509 hm2) ⟨64926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144458

namespace Row144459
local instance : Fact (Nat.Prime 816539) := ⟨Elkies28.K28Z017.datum514.prime⟩
noncomputable def split : SplitData 816539 where
  t0 := Elkies28.K28Z017.datum514.translatedRoot
  t1 := Elkies28.K28Z017.datum515.translatedRoot
  t2 := Elkies28.K28Z017.datum516.translatedRoot
  exponent := Elkies28.K28Z017.datum514.exponent
  root0 := Elkies28.K28Z017.datum514.root
  root1 := Elkies28.K28Z017.datum515.root
  root2 := Elkies28.K28Z017.datum516.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64931, by decide⟩ ⟨64932, by decide⟩ ⟨64933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144459) = [(64931, 2), (64932, 2), (64933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum514 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum515 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum516 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum514 (mem324 Elkies28.K28Z017.datum514 hm0) ⟨64931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum515 (mem324 Elkies28.K28Z017.datum515 hm1) ⟨64932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum516 (mem324 Elkies28.K28Z017.datum516 hm2) ⟨64933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144459

namespace Row144460
local instance : Fact (Nat.Prime 816547) := ⟨Elkies28.K28Z017.datum517.prime⟩
noncomputable def split : SplitData 816547 where
  t0 := Elkies28.K28Z017.datum517.translatedRoot
  t1 := Elkies28.K28Z017.datum518.translatedRoot
  t2 := Elkies28.K28Z017.datum519.translatedRoot
  exponent := Elkies28.K28Z017.datum517.exponent
  root0 := Elkies28.K28Z017.datum517.root
  root1 := Elkies28.K28Z017.datum518.root
  root2 := Elkies28.K28Z017.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64934, by decide⟩ ⟨64935, by decide⟩ ⟨64936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144460) = [(64934, 2), (64935, 2), (64936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum517 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum518 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum519 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum517 (mem324 Elkies28.K28Z017.datum517 hm0) ⟨64934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum518 (mem324 Elkies28.K28Z017.datum518 hm1) ⟨64935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum519 (mem324 Elkies28.K28Z017.datum519 hm2) ⟨64936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144460

namespace Row144461
local instance : Fact (Nat.Prime 816587) := ⟨Elkies28.K28Z017.datum521.prime⟩
noncomputable def split : SplitData 816587 where
  t0 := Elkies28.K28Z017.datum521.translatedRoot
  t1 := Elkies28.K28Z017.datum522.translatedRoot
  t2 := Elkies28.K28Z017.datum523.translatedRoot
  exponent := Elkies28.K28Z017.datum521.exponent
  root0 := Elkies28.K28Z017.datum521.root
  root1 := Elkies28.K28Z017.datum522.root
  root2 := Elkies28.K28Z017.datum523.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64938, by decide⟩ ⟨64939, by decide⟩ ⟨64940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144461) = [(64938, 2), (64939, 2), (64940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum521 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum522 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum523 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum521 (mem324 Elkies28.K28Z017.datum521 hm0) ⟨64938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum522 (mem324 Elkies28.K28Z017.datum522 hm1) ⟨64939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum523 (mem324 Elkies28.K28Z017.datum523 hm2) ⟨64940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144461

namespace Row144462
local instance : Fact (Nat.Prime 816691) := ⟨Elkies28.K28Z017.datum526.prime⟩
noncomputable def split : SplitData 816691 where
  t0 := Elkies28.K28Z017.datum526.translatedRoot
  t1 := Elkies28.K28Z017.datum527.translatedRoot
  t2 := Elkies28.K28Z017.datum528.translatedRoot
  exponent := Elkies28.K28Z017.datum526.exponent
  root0 := Elkies28.K28Z017.datum526.root
  root1 := Elkies28.K28Z017.datum527.root
  root2 := Elkies28.K28Z017.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64943, by decide⟩ ⟨64944, by decide⟩ ⟨64945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144462) = [(64943, 2), (64944, 2), (64945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum526 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum527 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum528 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum526 (mem324 Elkies28.K28Z017.datum526 hm0) ⟨64943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum527 (mem324 Elkies28.K28Z017.datum527 hm1) ⟨64944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum528 (mem324 Elkies28.K28Z017.datum528 hm2) ⟨64945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144462

namespace Row144463
local instance : Fact (Nat.Prime 816743) := ⟨Elkies28.K28Z017.datum529.prime⟩
noncomputable def split : SplitData 816743 where
  t0 := Elkies28.K28Z017.datum529.translatedRoot
  t1 := Elkies28.K28Z017.datum530.translatedRoot
  t2 := Elkies28.K28Z017.datum531.translatedRoot
  exponent := Elkies28.K28Z017.datum529.exponent
  root0 := Elkies28.K28Z017.datum529.root
  root1 := Elkies28.K28Z017.datum530.root
  root2 := Elkies28.K28Z017.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64946, by decide⟩ ⟨64947, by decide⟩ ⟨64948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144463) = [(64946, 2), (64947, 2), (64948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum529 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum530 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum531 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum529 (mem324 Elkies28.K28Z017.datum529 hm0) ⟨64946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum530 (mem324 Elkies28.K28Z017.datum530 hm1) ⟨64947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum531 (mem324 Elkies28.K28Z017.datum531 hm2) ⟨64948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144463

namespace Row144464
local instance : Fact (Nat.Prime 816769) := ⟨Elkies28.K28Z017.datum533.prime⟩
noncomputable def split : SplitData 816769 where
  t0 := Elkies28.K28Z017.datum533.translatedRoot
  t1 := Elkies28.K28Z017.datum534.translatedRoot
  t2 := Elkies28.K28Z017.datum535.translatedRoot
  exponent := Elkies28.K28Z017.datum533.exponent
  root0 := Elkies28.K28Z017.datum533.root
  root1 := Elkies28.K28Z017.datum534.root
  root2 := Elkies28.K28Z017.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64950, by decide⟩ ⟨64951, by decide⟩ ⟨64952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144464) = [(64950, 2), (64951, 2), (64952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum533 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum534 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum535 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum533 (mem324 Elkies28.K28Z017.datum533 hm0) ⟨64950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum534 (mem324 Elkies28.K28Z017.datum534 hm1) ⟨64951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum535 (mem324 Elkies28.K28Z017.datum535 hm2) ⟨64952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144464

namespace Row144465
local instance : Fact (Nat.Prime 817013) := ⟨Elkies28.K28Z017.datum550.prime⟩
noncomputable def split : SplitData 817013 where
  t0 := Elkies28.K28Z017.datum550.translatedRoot
  t1 := Elkies28.K28Z017.datum551.translatedRoot
  t2 := Elkies28.K28Z017.datum552.translatedRoot
  exponent := Elkies28.K28Z017.datum550.exponent
  root0 := Elkies28.K28Z017.datum550.root
  root1 := Elkies28.K28Z017.datum551.root
  root2 := Elkies28.K28Z017.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64967, by decide⟩ ⟨64968, by decide⟩ ⟨64969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144465) = [(64967, 2), (64968, 2), (64969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum550 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum551 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum552 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum550 (mem324 Elkies28.K28Z017.datum550 hm0) ⟨64967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum551 (mem324 Elkies28.K28Z017.datum551 hm1) ⟨64968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum552 (mem324 Elkies28.K28Z017.datum552 hm2) ⟨64969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144465

namespace Row144466
local instance : Fact (Nat.Prime 817051) := ⟨Elkies28.K28Z017.datum555.prime⟩
noncomputable def split : SplitData 817051 where
  t0 := Elkies28.K28Z017.datum555.translatedRoot
  t1 := Elkies28.K28Z017.datum556.translatedRoot
  t2 := Elkies28.K28Z017.datum557.translatedRoot
  exponent := Elkies28.K28Z017.datum555.exponent
  root0 := Elkies28.K28Z017.datum555.root
  root1 := Elkies28.K28Z017.datum556.root
  root2 := Elkies28.K28Z017.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64972, by decide⟩ ⟨64973, by decide⟩ ⟨64974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144466) = [(64972, 2), (64973, 2), (64974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum555 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum556 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum557 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum555 (mem324 Elkies28.K28Z017.datum555 hm0) ⟨64972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum556 (mem324 Elkies28.K28Z017.datum556 hm1) ⟨64973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum557 (mem324 Elkies28.K28Z017.datum557 hm2) ⟨64974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144466

namespace Row144467
local instance : Fact (Nat.Prime 817127) := ⟨Elkies28.K28Z017.datum563.prime⟩
noncomputable def split : SplitData 817127 where
  t0 := Elkies28.K28Z017.datum563.translatedRoot
  t1 := Elkies28.K28Z017.datum564.translatedRoot
  t2 := Elkies28.K28Z017.datum565.translatedRoot
  exponent := Elkies28.K28Z017.datum563.exponent
  root0 := Elkies28.K28Z017.datum563.root
  root1 := Elkies28.K28Z017.datum564.root
  root2 := Elkies28.K28Z017.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64980, by decide⟩ ⟨64981, by decide⟩ ⟨64982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144467) = [(64980, 2), (64981, 2), (64982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum563 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum564 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum565 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum563 (mem324 Elkies28.K28Z017.datum563 hm0) ⟨64980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum564 (mem324 Elkies28.K28Z017.datum564 hm1) ⟨64981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum565 (mem324 Elkies28.K28Z017.datum565 hm2) ⟨64982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144467

namespace Row144468
local instance : Fact (Nat.Prime 817151) := ⟨Elkies28.K28Z017.datum567.prime⟩
noncomputable def split : SplitData 817151 where
  t0 := Elkies28.K28Z017.datum567.translatedRoot
  t1 := Elkies28.K28Z017.datum568.translatedRoot
  t2 := Elkies28.K28Z017.datum569.translatedRoot
  exponent := Elkies28.K28Z017.datum567.exponent
  root0 := Elkies28.K28Z017.datum567.root
  root1 := Elkies28.K28Z017.datum568.root
  root2 := Elkies28.K28Z017.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64984, by decide⟩ ⟨64985, by decide⟩ ⟨64986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144468) = [(64984, 2), (64985, 2), (64986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum567 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum568 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum569 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum567 (mem324 Elkies28.K28Z017.datum567 hm0) ⟨64984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum568 (mem324 Elkies28.K28Z017.datum568 hm1) ⟨64985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum569 (mem324 Elkies28.K28Z017.datum569 hm2) ⟨64986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144468

namespace Row144469
local instance : Fact (Nat.Prime 817277) := ⟨Elkies28.K28Z017.datum575.prime⟩
noncomputable def split : SplitData 817277 where
  t0 := Elkies28.K28Z017.datum575.translatedRoot
  t1 := Elkies28.K28Z017.datum576.translatedRoot
  t2 := Elkies28.K28Z017.datum577.translatedRoot
  exponent := Elkies28.K28Z017.datum575.exponent
  root0 := Elkies28.K28Z017.datum575.root
  root1 := Elkies28.K28Z017.datum576.root
  root2 := Elkies28.K28Z017.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64992, by decide⟩ ⟨64993, by decide⟩ ⟨64994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144469) = [(64992, 2), (64993, 2), (64994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum575 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum576 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum577 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum575 (mem324 Elkies28.K28Z017.datum575 hm0) ⟨64992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum576 (mem324 Elkies28.K28Z017.datum576 hm1) ⟨64993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum577 (mem324 Elkies28.K28Z017.datum577 hm2) ⟨64994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144469

namespace Row144470
local instance : Fact (Nat.Prime 817409) := ⟨Elkies28.K28Z017.datum584.prime⟩
noncomputable def split : SplitData 817409 where
  t0 := Elkies28.K28Z017.datum584.translatedRoot
  t1 := Elkies28.K28Z017.datum585.translatedRoot
  t2 := Elkies28.K28Z017.datum586.translatedRoot
  exponent := Elkies28.K28Z017.datum584.exponent
  root0 := Elkies28.K28Z017.datum584.root
  root1 := Elkies28.K28Z017.datum585.root
  root2 := Elkies28.K28Z017.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65001, by decide⟩ ⟨65002, by decide⟩ ⟨65003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144470) = [(65001, 2), (65002, 2), (65003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum584 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum585 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum586 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum584 (mem325 Elkies28.K28Z017.datum584 hm0) ⟨65001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum585 (mem325 Elkies28.K28Z017.datum585 hm1) ⟨65002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum586 (mem325 Elkies28.K28Z017.datum586 hm2) ⟨65003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144470

namespace Row144471
local instance : Fact (Nat.Prime 817567) := ⟨Elkies28.K28Z017.datum592.prime⟩
noncomputable def split : SplitData 817567 where
  t0 := Elkies28.K28Z017.datum592.translatedRoot
  t1 := Elkies28.K28Z017.datum593.translatedRoot
  t2 := Elkies28.K28Z017.datum594.translatedRoot
  exponent := Elkies28.K28Z017.datum592.exponent
  root0 := Elkies28.K28Z017.datum592.root
  root1 := Elkies28.K28Z017.datum593.root
  root2 := Elkies28.K28Z017.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65009, by decide⟩ ⟨65010, by decide⟩ ⟨65011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144471) = [(65009, 2), (65010, 2), (65011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum592 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum593 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum594 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum592 (mem325 Elkies28.K28Z017.datum592 hm0) ⟨65009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum593 (mem325 Elkies28.K28Z017.datum593 hm1) ⟨65010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum594 (mem325 Elkies28.K28Z017.datum594 hm2) ⟨65011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144471

namespace Row144472
local instance : Fact (Nat.Prime 817709) := ⟨Elkies28.K28Z017.datum601.prime⟩
noncomputable def split : SplitData 817709 where
  t0 := Elkies28.K28Z017.datum601.translatedRoot
  t1 := Elkies28.K28Z017.datum602.translatedRoot
  t2 := Elkies28.K28Z017.datum603.translatedRoot
  exponent := Elkies28.K28Z017.datum601.exponent
  root0 := Elkies28.K28Z017.datum601.root
  root1 := Elkies28.K28Z017.datum602.root
  root2 := Elkies28.K28Z017.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65018, by decide⟩ ⟨65019, by decide⟩ ⟨65020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144472) = [(65018, 2), (65019, 2), (65020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum601 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum602 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum603 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum601 (mem325 Elkies28.K28Z017.datum601 hm0) ⟨65018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum602 (mem325 Elkies28.K28Z017.datum602 hm1) ⟨65019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum603 (mem325 Elkies28.K28Z017.datum603 hm2) ⟨65020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144472

namespace Row144473
local instance : Fact (Nat.Prime 817721) := ⟨Elkies28.K28Z017.datum605.prime⟩
noncomputable def split : SplitData 817721 where
  t0 := Elkies28.K28Z017.datum605.translatedRoot
  t1 := Elkies28.K28Z017.datum606.translatedRoot
  t2 := Elkies28.K28Z017.datum607.translatedRoot
  exponent := Elkies28.K28Z017.datum605.exponent
  root0 := Elkies28.K28Z017.datum605.root
  root1 := Elkies28.K28Z017.datum606.root
  root2 := Elkies28.K28Z017.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65022, by decide⟩ ⟨65023, by decide⟩ ⟨65024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144473) = [(65022, 2), (65023, 2), (65024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum605 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum606 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum607 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum605 (mem325 Elkies28.K28Z017.datum605 hm0) ⟨65022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum606 (mem325 Elkies28.K28Z017.datum606 hm1) ⟨65023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum607 (mem325 Elkies28.K28Z017.datum607 hm2) ⟨65024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144473

namespace Row144474
local instance : Fact (Nat.Prime 817723) := ⟨Elkies28.K28Z017.datum608.prime⟩
noncomputable def split : SplitData 817723 where
  t0 := Elkies28.K28Z017.datum608.translatedRoot
  t1 := Elkies28.K28Z017.datum609.translatedRoot
  t2 := Elkies28.K28Z017.datum610.translatedRoot
  exponent := Elkies28.K28Z017.datum608.exponent
  root0 := Elkies28.K28Z017.datum608.root
  root1 := Elkies28.K28Z017.datum609.root
  root2 := Elkies28.K28Z017.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65025, by decide⟩ ⟨65026, by decide⟩ ⟨65027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144474) = [(65025, 2), (65026, 2), (65027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum608 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum609 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum610 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum608 (mem325 Elkies28.K28Z017.datum608 hm0) ⟨65025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum609 (mem325 Elkies28.K28Z017.datum609 hm1) ⟨65026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum610 (mem325 Elkies28.K28Z017.datum610 hm2) ⟨65027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144474

namespace Row144475
local instance : Fact (Nat.Prime 817727) := ⟨Elkies28.K28Z017.datum611.prime⟩
noncomputable def split : SplitData 817727 where
  t0 := Elkies28.K28Z017.datum611.translatedRoot
  t1 := Elkies28.K28Z017.datum612.translatedRoot
  t2 := Elkies28.K28Z017.datum613.translatedRoot
  exponent := Elkies28.K28Z017.datum611.exponent
  root0 := Elkies28.K28Z017.datum611.root
  root1 := Elkies28.K28Z017.datum612.root
  root2 := Elkies28.K28Z017.datum613.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65028, by decide⟩ ⟨65029, by decide⟩ ⟨65030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144475) = [(65028, 2), (65029, 2), (65030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum611 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum612 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum613 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum611 (mem325 Elkies28.K28Z017.datum611 hm0) ⟨65028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum612 (mem325 Elkies28.K28Z017.datum612 hm1) ⟨65029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum613 (mem325 Elkies28.K28Z017.datum613 hm2) ⟨65030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144475

namespace Row144476
local instance : Fact (Nat.Prime 817787) := ⟨Elkies28.K28Z017.datum616.prime⟩
noncomputable def split : SplitData 817787 where
  t0 := Elkies28.K28Z017.datum616.translatedRoot
  t1 := Elkies28.K28Z017.datum617.translatedRoot
  t2 := Elkies28.K28Z017.datum618.translatedRoot
  exponent := Elkies28.K28Z017.datum616.exponent
  root0 := Elkies28.K28Z017.datum616.root
  root1 := Elkies28.K28Z017.datum617.root
  root2 := Elkies28.K28Z017.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65033, by decide⟩ ⟨65034, by decide⟩ ⟨65035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144476) = [(65033, 2), (65034, 2), (65035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum616 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum617 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum618 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum616 (mem325 Elkies28.K28Z017.datum616 hm0) ⟨65033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum617 (mem325 Elkies28.K28Z017.datum617 hm1) ⟨65034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum618 (mem325 Elkies28.K28Z017.datum618 hm2) ⟨65035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144476

namespace Row144477
local instance : Fact (Nat.Prime 817933) := ⟨Elkies28.K28Z017.datum626.prime⟩
noncomputable def split : SplitData 817933 where
  t0 := Elkies28.K28Z017.datum626.translatedRoot
  t1 := Elkies28.K28Z017.datum627.translatedRoot
  t2 := Elkies28.K28Z017.datum628.translatedRoot
  exponent := Elkies28.K28Z017.datum626.exponent
  root0 := Elkies28.K28Z017.datum626.root
  root1 := Elkies28.K28Z017.datum627.root
  root2 := Elkies28.K28Z017.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65043, by decide⟩ ⟨65044, by decide⟩ ⟨65045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144477) = [(65043, 2), (65044, 2), (65045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum626 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum627 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum628 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum626 (mem325 Elkies28.K28Z017.datum626 hm0) ⟨65043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum627 (mem325 Elkies28.K28Z017.datum627 hm1) ⟨65044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum628 (mem325 Elkies28.K28Z017.datum628 hm2) ⟨65045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144477

namespace Row144478
local instance : Fact (Nat.Prime 818219) := ⟨Elkies28.K28Z017.datum639.prime⟩
noncomputable def split : SplitData 818219 where
  t0 := Elkies28.K28Z017.datum639.translatedRoot
  t1 := Elkies28.K28Z017.datum640.translatedRoot
  t2 := Elkies28.K28Z017.datum641.translatedRoot
  exponent := Elkies28.K28Z017.datum639.exponent
  root0 := Elkies28.K28Z017.datum639.root
  root1 := Elkies28.K28Z017.datum640.root
  root2 := Elkies28.K28Z017.datum641.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65056, by decide⟩ ⟨65057, by decide⟩ ⟨65058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144478) = [(65056, 2), (65057, 2), (65058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum639 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum640 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum641 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum639 (mem325 Elkies28.K28Z017.datum639 hm0) ⟨65056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum640 (mem325 Elkies28.K28Z017.datum640 hm1) ⟨65057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum641 (mem325 Elkies28.K28Z017.datum641 hm2) ⟨65058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144478

namespace Row144479
local instance : Fact (Nat.Prime 818239) := ⟨Elkies28.K28Z017.datum642.prime⟩
noncomputable def split : SplitData 818239 where
  t0 := Elkies28.K28Z017.datum642.translatedRoot
  t1 := Elkies28.K28Z017.datum643.translatedRoot
  t2 := Elkies28.K28Z017.datum644.translatedRoot
  exponent := Elkies28.K28Z017.datum642.exponent
  root0 := Elkies28.K28Z017.datum642.root
  root1 := Elkies28.K28Z017.datum643.root
  root2 := Elkies28.K28Z017.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65059, by decide⟩ ⟨65060, by decide⟩ ⟨65061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144479) = [(65059, 2), (65060, 2), (65061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum642 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum643 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum644 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum642 (mem325 Elkies28.K28Z017.datum642 hm0) ⟨65059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum643 (mem325 Elkies28.K28Z017.datum643 hm1) ⟨65060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum644 (mem325 Elkies28.K28Z017.datum644 hm2) ⟨65061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144479

namespace Row144480
local instance : Fact (Nat.Prime 818309) := ⟨Elkies28.K28Z017.datum649.prime⟩
noncomputable def split : SplitData 818309 where
  t0 := Elkies28.K28Z017.datum649.translatedRoot
  t1 := Elkies28.K28Z017.datum650.translatedRoot
  t2 := Elkies28.K28Z017.datum651.translatedRoot
  exponent := Elkies28.K28Z017.datum649.exponent
  root0 := Elkies28.K28Z017.datum649.root
  root1 := Elkies28.K28Z017.datum650.root
  root2 := Elkies28.K28Z017.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65066, by decide⟩ ⟨65067, by decide⟩ ⟨65068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144480) = [(65066, 2), (65067, 2), (65068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum649 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum650 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum651 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum649 (mem325 Elkies28.K28Z017.datum649 hm0) ⟨65066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum650 (mem325 Elkies28.K28Z017.datum650 hm1) ⟨65067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum651 (mem325 Elkies28.K28Z017.datum651 hm2) ⟨65068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144480

namespace Row144481
local instance : Fact (Nat.Prime 818339) := ⟨Elkies28.K28Z017.datum652.prime⟩
noncomputable def split : SplitData 818339 where
  t0 := Elkies28.K28Z017.datum652.translatedRoot
  t1 := Elkies28.K28Z017.datum653.translatedRoot
  t2 := Elkies28.K28Z017.datum654.translatedRoot
  exponent := Elkies28.K28Z017.datum652.exponent
  root0 := Elkies28.K28Z017.datum652.root
  root1 := Elkies28.K28Z017.datum653.root
  root2 := Elkies28.K28Z017.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65069, by decide⟩ ⟨65070, by decide⟩ ⟨65071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144481) = [(65069, 2), (65070, 2), (65071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum652 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum653 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum654 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum652 (mem325 Elkies28.K28Z017.datum652 hm0) ⟨65069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum653 (mem325 Elkies28.K28Z017.datum653 hm1) ⟨65070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum654 (mem325 Elkies28.K28Z017.datum654 hm2) ⟨65071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144481

namespace Row144482
local instance : Fact (Nat.Prime 818353) := ⟨Elkies28.K28Z017.datum656.prime⟩
noncomputable def split : SplitData 818353 where
  t0 := Elkies28.K28Z017.datum656.translatedRoot
  t1 := Elkies28.K28Z017.datum657.translatedRoot
  t2 := Elkies28.K28Z017.datum658.translatedRoot
  exponent := Elkies28.K28Z017.datum656.exponent
  root0 := Elkies28.K28Z017.datum656.root
  root1 := Elkies28.K28Z017.datum657.root
  root2 := Elkies28.K28Z017.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65073, by decide⟩ ⟨65074, by decide⟩ ⟨65075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144482) = [(65073, 2), (65074, 2), (65075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum656 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum657 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum658 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum656 (mem325 Elkies28.K28Z017.datum656 hm0) ⟨65073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum657 (mem325 Elkies28.K28Z017.datum657 hm1) ⟨65074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum658 (mem325 Elkies28.K28Z017.datum658 hm2) ⟨65075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144482

namespace Row144483
local instance : Fact (Nat.Prime 818359) := ⟨Elkies28.K28Z017.datum659.prime⟩
noncomputable def split : SplitData 818359 where
  t0 := Elkies28.K28Z017.datum659.translatedRoot
  t1 := Elkies28.K28Z017.datum660.translatedRoot
  t2 := Elkies28.K28Z017.datum661.translatedRoot
  exponent := Elkies28.K28Z017.datum659.exponent
  root0 := Elkies28.K28Z017.datum659.root
  root1 := Elkies28.K28Z017.datum660.root
  root2 := Elkies28.K28Z017.datum661.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65076, by decide⟩ ⟨65077, by decide⟩ ⟨65078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144483) = [(65076, 2), (65077, 2), (65078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum659 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum660 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum661 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum659 (mem325 Elkies28.K28Z017.datum659 hm0) ⟨65076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum660 (mem325 Elkies28.K28Z017.datum660 hm1) ⟨65077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum661 (mem325 Elkies28.K28Z017.datum661 hm2) ⟨65078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144483

namespace Row144484
local instance : Fact (Nat.Prime 818393) := ⟨Elkies28.K28Z017.datum664.prime⟩
noncomputable def split : SplitData 818393 where
  t0 := Elkies28.K28Z017.datum664.translatedRoot
  t1 := Elkies28.K28Z017.datum665.translatedRoot
  t2 := Elkies28.K28Z017.datum666.translatedRoot
  exponent := Elkies28.K28Z017.datum664.exponent
  root0 := Elkies28.K28Z017.datum664.root
  root1 := Elkies28.K28Z017.datum665.root
  root2 := Elkies28.K28Z017.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65081, by decide⟩ ⟨65082, by decide⟩ ⟨65083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144484) = [(65081, 2), (65082, 2), (65083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum664 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum665 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum666 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum664 (mem325 Elkies28.K28Z017.datum664 hm0) ⟨65081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum665 (mem325 Elkies28.K28Z017.datum665 hm1) ⟨65082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum666 (mem325 Elkies28.K28Z017.datum666 hm2) ⟨65083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144484

namespace Row144485
local instance : Fact (Nat.Prime 818509) := ⟨Elkies28.K28Z017.datum668.prime⟩
noncomputable def split : SplitData 818509 where
  t0 := Elkies28.K28Z017.datum668.translatedRoot
  t1 := Elkies28.K28Z017.datum669.translatedRoot
  t2 := Elkies28.K28Z017.datum670.translatedRoot
  exponent := Elkies28.K28Z017.datum668.exponent
  root0 := Elkies28.K28Z017.datum668.root
  root1 := Elkies28.K28Z017.datum669.root
  root2 := Elkies28.K28Z017.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65085, by decide⟩ ⟨65086, by decide⟩ ⟨65087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144485) = [(65085, 2), (65086, 2), (65087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum668 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum669 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum670 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum668 (mem325 Elkies28.K28Z017.datum668 hm0) ⟨65085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum669 (mem325 Elkies28.K28Z017.datum669 hm1) ⟨65086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum670 (mem325 Elkies28.K28Z017.datum670 hm2) ⟨65087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144485

namespace Row144486
local instance : Fact (Nat.Prime 818683) := ⟨Elkies28.K28Z017.datum676.prime⟩
noncomputable def split : SplitData 818683 where
  t0 := Elkies28.K28Z017.datum676.translatedRoot
  t1 := Elkies28.K28Z017.datum677.translatedRoot
  t2 := Elkies28.K28Z017.datum678.translatedRoot
  exponent := Elkies28.K28Z017.datum676.exponent
  root0 := Elkies28.K28Z017.datum676.root
  root1 := Elkies28.K28Z017.datum677.root
  root2 := Elkies28.K28Z017.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65093, by decide⟩ ⟨65094, by decide⟩ ⟨65095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144486) = [(65093, 2), (65094, 2), (65095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum676 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum677 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum678 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum676 (mem325 Elkies28.K28Z017.datum676 hm0) ⟨65093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum677 (mem325 Elkies28.K28Z017.datum677 hm1) ⟨65094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum678 (mem325 Elkies28.K28Z017.datum678 hm2) ⟨65095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144486

namespace Row144487
local instance : Fact (Nat.Prime 818689) := ⟨Elkies28.K28Z017.datum680.prime⟩
noncomputable def split : SplitData 818689 where
  t0 := Elkies28.K28Z017.datum680.translatedRoot
  t1 := Elkies28.K28Z017.datum681.translatedRoot
  t2 := Elkies28.K28Z017.datum682.translatedRoot
  exponent := Elkies28.K28Z017.datum680.exponent
  root0 := Elkies28.K28Z017.datum680.root
  root1 := Elkies28.K28Z017.datum681.root
  root2 := Elkies28.K28Z017.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65097, by decide⟩ ⟨65098, by decide⟩ ⟨65099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144487) = [(65097, 2), (65098, 2), (65099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum680 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum681 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum682 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum680 (mem325 Elkies28.K28Z017.datum680 hm0) ⟨65097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum681 (mem325 Elkies28.K28Z017.datum681 hm1) ⟨65098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum682 (mem325 Elkies28.K28Z017.datum682 hm2) ⟨65099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144487

namespace Row144488
local instance : Fact (Nat.Prime 818821) := ⟨Elkies28.K28Z017.datum687.prime⟩
noncomputable def split : SplitData 818821 where
  t0 := Elkies28.K28Z017.datum687.translatedRoot
  t1 := Elkies28.K28Z017.datum688.translatedRoot
  t2 := Elkies28.K28Z017.datum689.translatedRoot
  exponent := Elkies28.K28Z017.datum687.exponent
  root0 := Elkies28.K28Z017.datum687.root
  root1 := Elkies28.K28Z017.datum688.root
  root2 := Elkies28.K28Z017.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65104, by decide⟩ ⟨65105, by decide⟩ ⟨65106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144488) = [(65104, 2), (65105, 2), (65106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum687 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum688 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum689 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum687 (mem325 Elkies28.K28Z017.datum687 hm0) ⟨65104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum688 (mem325 Elkies28.K28Z017.datum688 hm1) ⟨65105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum689 (mem325 Elkies28.K28Z017.datum689 hm2) ⟨65106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144488

namespace Row144489
local instance : Fact (Nat.Prime 818969) := ⟨Elkies28.K28Z017.datum693.prime⟩
noncomputable def split : SplitData 818969 where
  t0 := Elkies28.K28Z017.datum693.translatedRoot
  t1 := Elkies28.K28Z017.datum694.translatedRoot
  t2 := Elkies28.K28Z017.datum695.translatedRoot
  exponent := Elkies28.K28Z017.datum693.exponent
  root0 := Elkies28.K28Z017.datum693.root
  root1 := Elkies28.K28Z017.datum694.root
  root2 := Elkies28.K28Z017.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65110, by decide⟩ ⟨65111, by decide⟩ ⟨65112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144489) = [(65110, 2), (65111, 2), (65112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum693 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum694 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum695 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum693 (mem325 Elkies28.K28Z017.datum693 hm0) ⟨65110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum694 (mem325 Elkies28.K28Z017.datum694 hm1) ⟨65111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum695 (mem325 Elkies28.K28Z017.datum695 hm2) ⟨65112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144489

namespace Row144490
local instance : Fact (Nat.Prime 819001) := ⟨Elkies28.K28Z017.datum696.prime⟩
noncomputable def split : SplitData 819001 where
  t0 := Elkies28.K28Z017.datum696.translatedRoot
  t1 := Elkies28.K28Z017.datum697.translatedRoot
  t2 := Elkies28.K28Z017.datum698.translatedRoot
  exponent := Elkies28.K28Z017.datum696.exponent
  root0 := Elkies28.K28Z017.datum696.root
  root1 := Elkies28.K28Z017.datum697.root
  root2 := Elkies28.K28Z017.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65113, by decide⟩ ⟨65114, by decide⟩ ⟨65115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144490) = [(65113, 2), (65114, 2), (65115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum696 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum697 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum698 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum696 (mem325 Elkies28.K28Z017.datum696 hm0) ⟨65113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum697 (mem325 Elkies28.K28Z017.datum697 hm1) ⟨65114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum698 (mem325 Elkies28.K28Z017.datum698 hm2) ⟨65115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144490

namespace Row144491
local instance : Fact (Nat.Prime 819037) := ⟨Elkies28.K28Z017.datum702.prime⟩
noncomputable def split : SplitData 819037 where
  t0 := Elkies28.K28Z017.datum702.translatedRoot
  t1 := Elkies28.K28Z017.datum703.translatedRoot
  t2 := Elkies28.K28Z017.datum704.translatedRoot
  exponent := Elkies28.K28Z017.datum702.exponent
  root0 := Elkies28.K28Z017.datum702.root
  root1 := Elkies28.K28Z017.datum703.root
  root2 := Elkies28.K28Z017.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65119, by decide⟩ ⟨65120, by decide⟩ ⟨65121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144491) = [(65119, 2), (65120, 2), (65121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum702 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum703 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum704 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum702 (mem325 Elkies28.K28Z017.datum702 hm0) ⟨65119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum703 (mem325 Elkies28.K28Z017.datum703 hm1) ⟨65120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum704 (mem325 Elkies28.K28Z017.datum704 hm2) ⟨65121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144491

namespace Row144492
local instance : Fact (Nat.Prime 819101) := ⟨Elkies28.K28Z017.datum707.prime⟩
noncomputable def split : SplitData 819101 where
  t0 := Elkies28.K28Z017.datum707.translatedRoot
  t1 := Elkies28.K28Z017.datum708.translatedRoot
  t2 := Elkies28.K28Z017.datum709.translatedRoot
  exponent := Elkies28.K28Z017.datum707.exponent
  root0 := Elkies28.K28Z017.datum707.root
  root1 := Elkies28.K28Z017.datum708.root
  root2 := Elkies28.K28Z017.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65124, by decide⟩ ⟨65125, by decide⟩ ⟨65126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144492) = [(65124, 2), (65125, 2), (65126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum707 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum708 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum709 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum707 (mem325 Elkies28.K28Z017.datum707 hm0) ⟨65124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum708 (mem325 Elkies28.K28Z017.datum708 hm1) ⟨65125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum709 (mem325 Elkies28.K28Z017.datum709 hm2) ⟨65126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144492

namespace Row144493
local instance : Fact (Nat.Prime 819131) := ⟨Elkies28.K28Z017.datum710.prime⟩
noncomputable def split : SplitData 819131 where
  t0 := Elkies28.K28Z017.datum710.translatedRoot
  t1 := Elkies28.K28Z017.datum711.translatedRoot
  t2 := Elkies28.K28Z017.datum712.translatedRoot
  exponent := Elkies28.K28Z017.datum710.exponent
  root0 := Elkies28.K28Z017.datum710.root
  root1 := Elkies28.K28Z017.datum711.root
  root2 := Elkies28.K28Z017.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65127, by decide⟩ ⟨65128, by decide⟩ ⟨65129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144493) = [(65127, 2), (65128, 2), (65129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum710 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum711 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum712 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum710 (mem325 Elkies28.K28Z017.datum710 hm0) ⟨65127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum711 (mem325 Elkies28.K28Z017.datum711 hm1) ⟨65128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum712 (mem325 Elkies28.K28Z017.datum712 hm2) ⟨65129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144493

namespace Row144494
local instance : Fact (Nat.Prime 819149) := ⟨Elkies28.K28Z017.datum713.prime⟩
noncomputable def split : SplitData 819149 where
  t0 := Elkies28.K28Z017.datum713.translatedRoot
  t1 := Elkies28.K28Z017.datum714.translatedRoot
  t2 := Elkies28.K28Z017.datum715.translatedRoot
  exponent := Elkies28.K28Z017.datum713.exponent
  root0 := Elkies28.K28Z017.datum713.root
  root1 := Elkies28.K28Z017.datum714.root
  root2 := Elkies28.K28Z017.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65130, by decide⟩ ⟨65131, by decide⟩ ⟨65132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144494) = [(65130, 2), (65131, 2), (65132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum713 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum714 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum715 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum713 (mem325 Elkies28.K28Z017.datum713 hm0) ⟨65130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum714 (mem325 Elkies28.K28Z017.datum714 hm1) ⟨65131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum715 (mem325 Elkies28.K28Z017.datum715 hm2) ⟨65132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144494

namespace Row144495
local instance : Fact (Nat.Prime 819173) := ⟨Elkies28.K28Z017.datum718.prime⟩
noncomputable def split : SplitData 819173 where
  t0 := Elkies28.K28Z017.datum718.translatedRoot
  t1 := Elkies28.K28Z017.datum719.translatedRoot
  t2 := Elkies28.K28Z017.datum720.translatedRoot
  exponent := Elkies28.K28Z017.datum718.exponent
  root0 := Elkies28.K28Z017.datum718.root
  root1 := Elkies28.K28Z017.datum719.root
  root2 := Elkies28.K28Z017.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65135, by decide⟩ ⟨65136, by decide⟩ ⟨65137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144495) = [(65135, 2), (65136, 2), (65137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum718 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum719 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum720 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum718 (mem325 Elkies28.K28Z017.datum718 hm0) ⟨65135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum719 (mem325 Elkies28.K28Z017.datum719 hm1) ⟨65136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum720 (mem325 Elkies28.K28Z017.datum720 hm2) ⟨65137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144495

namespace Row144496
local instance : Fact (Nat.Prime 819263) := ⟨Elkies28.K28Z017.datum727.prime⟩
noncomputable def split : SplitData 819263 where
  t0 := Elkies28.K28Z017.datum727.translatedRoot
  t1 := Elkies28.K28Z017.datum728.translatedRoot
  t2 := Elkies28.K28Z017.datum729.translatedRoot
  exponent := Elkies28.K28Z017.datum727.exponent
  root0 := Elkies28.K28Z017.datum727.root
  root1 := Elkies28.K28Z017.datum728.root
  root2 := Elkies28.K28Z017.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65144, by decide⟩ ⟨65145, by decide⟩ ⟨65146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144496) = [(65144, 2), (65145, 2), (65146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum727 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum728 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum729 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum727 (mem325 Elkies28.K28Z017.datum727 hm0) ⟨65144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum728 (mem325 Elkies28.K28Z017.datum728 hm1) ⟨65145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum729 (mem325 Elkies28.K28Z017.datum729 hm2) ⟨65146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144496

namespace Row144497
local instance : Fact (Nat.Prime 819271) := ⟨Elkies28.K28Z017.datum730.prime⟩
noncomputable def split : SplitData 819271 where
  t0 := Elkies28.K28Z017.datum730.translatedRoot
  t1 := Elkies28.K28Z017.datum731.translatedRoot
  t2 := Elkies28.K28Z017.datum732.translatedRoot
  exponent := Elkies28.K28Z017.datum730.exponent
  root0 := Elkies28.K28Z017.datum730.root
  root1 := Elkies28.K28Z017.datum731.root
  root2 := Elkies28.K28Z017.datum732.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65147, by decide⟩ ⟨65148, by decide⟩ ⟨65149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144497) = [(65147, 2), (65148, 2), (65149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum730 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum731 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum732 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum730 (mem325 Elkies28.K28Z017.datum730 hm0) ⟨65147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum731 (mem325 Elkies28.K28Z017.datum731 hm1) ⟨65148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum732 (mem325 Elkies28.K28Z017.datum732 hm2) ⟨65149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144497

namespace Row144498
local instance : Fact (Nat.Prime 819289) := ⟨Elkies28.K28Z017.datum733.prime⟩
noncomputable def split : SplitData 819289 where
  t0 := Elkies28.K28Z017.datum733.translatedRoot
  t1 := Elkies28.K28Z017.datum734.translatedRoot
  t2 := Elkies28.K28Z017.datum735.translatedRoot
  exponent := Elkies28.K28Z017.datum733.exponent
  root0 := Elkies28.K28Z017.datum733.root
  root1 := Elkies28.K28Z017.datum734.root
  root2 := Elkies28.K28Z017.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65150, by decide⟩ ⟨65151, by decide⟩ ⟨65152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144498) = [(65150, 2), (65151, 2), (65152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum733 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum734 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum735 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum733 (mem325 Elkies28.K28Z017.datum733 hm0) ⟨65150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum734 (mem325 Elkies28.K28Z017.datum734 hm1) ⟨65151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum735 (mem325 Elkies28.K28Z017.datum735 hm2) ⟨65152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144498

namespace Row144499
local instance : Fact (Nat.Prime 819389) := ⟨Elkies28.K28Z017.datum740.prime⟩
noncomputable def split : SplitData 819389 where
  t0 := Elkies28.K28Z017.datum740.translatedRoot
  t1 := Elkies28.K28Z017.datum741.translatedRoot
  t2 := Elkies28.K28Z017.datum742.translatedRoot
  exponent := Elkies28.K28Z017.datum740.exponent
  root0 := Elkies28.K28Z017.datum740.root
  root1 := Elkies28.K28Z017.datum741.root
  root2 := Elkies28.K28Z017.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65157, by decide⟩ ⟨65158, by decide⟩ ⟨65159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144499) = [(65157, 2), (65158, 2), (65159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum740 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum741 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum742 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum740 (mem325 Elkies28.K28Z017.datum740 hm0) ⟨65157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum741 (mem325 Elkies28.K28Z017.datum741 hm1) ⟨65158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum742 (mem325 Elkies28.K28Z017.datum742 hm2) ⟨65159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144499

namespace Row144500
local instance : Fact (Nat.Prime 819409) := ⟨Elkies28.K28Z017.datum743.prime⟩
noncomputable def split : SplitData 819409 where
  t0 := Elkies28.K28Z017.datum743.translatedRoot
  t1 := Elkies28.K28Z017.datum744.translatedRoot
  t2 := Elkies28.K28Z017.datum745.translatedRoot
  exponent := Elkies28.K28Z017.datum743.exponent
  root0 := Elkies28.K28Z017.datum743.root
  root1 := Elkies28.K28Z017.datum744.root
  root2 := Elkies28.K28Z017.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65160, by decide⟩ ⟨65161, by decide⟩ ⟨65162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144500) = [(65160, 2), (65161, 2), (65162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum743 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum744 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum745 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum743 (mem325 Elkies28.K28Z017.datum743 hm0) ⟨65160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum744 (mem325 Elkies28.K28Z017.datum744 hm1) ⟨65161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum745 (mem325 Elkies28.K28Z017.datum745 hm2) ⟨65162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144500

namespace Row144501
local instance : Fact (Nat.Prime 819419) := ⟨Elkies28.K28Z017.datum746.prime⟩
noncomputable def split : SplitData 819419 where
  t0 := Elkies28.K28Z017.datum746.translatedRoot
  t1 := Elkies28.K28Z017.datum747.translatedRoot
  t2 := Elkies28.K28Z017.datum748.translatedRoot
  exponent := Elkies28.K28Z017.datum746.exponent
  root0 := Elkies28.K28Z017.datum746.root
  root1 := Elkies28.K28Z017.datum747.root
  root2 := Elkies28.K28Z017.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65163, by decide⟩ ⟨65164, by decide⟩ ⟨65165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144501) = [(65163, 2), (65164, 2), (65165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum746 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum747 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum748 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum746 (mem325 Elkies28.K28Z017.datum746 hm0) ⟨65163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum747 (mem325 Elkies28.K28Z017.datum747 hm1) ⟨65164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum748 (mem325 Elkies28.K28Z017.datum748 hm2) ⟨65165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144501

namespace Row144502
local instance : Fact (Nat.Prime 819443) := ⟨Elkies28.K28Z017.datum750.prime⟩
noncomputable def split : SplitData 819443 where
  t0 := Elkies28.K28Z017.datum750.translatedRoot
  t1 := Elkies28.K28Z017.datum751.translatedRoot
  t2 := Elkies28.K28Z017.datum752.translatedRoot
  exponent := Elkies28.K28Z017.datum750.exponent
  root0 := Elkies28.K28Z017.datum750.root
  root1 := Elkies28.K28Z017.datum751.root
  root2 := Elkies28.K28Z017.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65167, by decide⟩ ⟨65168, by decide⟩ ⟨65169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144502) = [(65167, 2), (65168, 2), (65169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum750 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum751 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum752 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum750 (mem325 Elkies28.K28Z017.datum750 hm0) ⟨65167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum751 (mem325 Elkies28.K28Z017.datum751 hm1) ⟨65168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum752 (mem325 Elkies28.K28Z017.datum752 hm2) ⟨65169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144502

namespace Row144503
local instance : Fact (Nat.Prime 819487) := ⟨Elkies28.K28Z017.datum756.prime⟩
noncomputable def split : SplitData 819487 where
  t0 := Elkies28.K28Z017.datum756.translatedRoot
  t1 := Elkies28.K28Z017.datum757.translatedRoot
  t2 := Elkies28.K28Z017.datum758.translatedRoot
  exponent := Elkies28.K28Z017.datum756.exponent
  root0 := Elkies28.K28Z017.datum756.root
  root1 := Elkies28.K28Z017.datum757.root
  root2 := Elkies28.K28Z017.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65173, by decide⟩ ⟨65174, by decide⟩ ⟨65175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144503) = [(65173, 2), (65174, 2), (65175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum756 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum757 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum758 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum756 (mem325 Elkies28.K28Z017.datum756 hm0) ⟨65173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum757 (mem325 Elkies28.K28Z017.datum757 hm1) ⟨65174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum758 (mem325 Elkies28.K28Z017.datum758 hm2) ⟨65175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144503

namespace Row144504
local instance : Fact (Nat.Prime 819491) := ⟨Elkies28.K28Z017.datum759.prime⟩
noncomputable def split : SplitData 819491 where
  t0 := Elkies28.K28Z017.datum759.translatedRoot
  t1 := Elkies28.K28Z017.datum760.translatedRoot
  t2 := Elkies28.K28Z017.datum761.translatedRoot
  exponent := Elkies28.K28Z017.datum759.exponent
  root0 := Elkies28.K28Z017.datum759.root
  root1 := Elkies28.K28Z017.datum760.root
  root2 := Elkies28.K28Z017.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65176, by decide⟩ ⟨65177, by decide⟩ ⟨65178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144504) = [(65176, 2), (65177, 2), (65178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum759 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum760 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum761 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum759 (mem325 Elkies28.K28Z017.datum759 hm0) ⟨65176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum760 (mem325 Elkies28.K28Z017.datum760 hm1) ⟨65177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum761 (mem325 Elkies28.K28Z017.datum761 hm2) ⟨65178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144504

namespace Row144505
local instance : Fact (Nat.Prime 819493) := ⟨Elkies28.K28Z017.datum762.prime⟩
noncomputable def split : SplitData 819493 where
  t0 := Elkies28.K28Z017.datum762.translatedRoot
  t1 := Elkies28.K28Z017.datum763.translatedRoot
  t2 := Elkies28.K28Z017.datum764.translatedRoot
  exponent := Elkies28.K28Z017.datum762.exponent
  root0 := Elkies28.K28Z017.datum762.root
  root1 := Elkies28.K28Z017.datum763.root
  root2 := Elkies28.K28Z017.datum764.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65179, by decide⟩ ⟨65180, by decide⟩ ⟨65181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144505) = [(65179, 2), (65180, 2), (65181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum762 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum763 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum764 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum762 (mem325 Elkies28.K28Z017.datum762 hm0) ⟨65179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum763 (mem325 Elkies28.K28Z017.datum763 hm1) ⟨65180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum764 (mem325 Elkies28.K28Z017.datum764 hm2) ⟨65181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144505

namespace Row144506
local instance : Fact (Nat.Prime 819593) := ⟨Elkies28.K28Z017.datum769.prime⟩
noncomputable def split : SplitData 819593 where
  t0 := Elkies28.K28Z017.datum769.translatedRoot
  t1 := Elkies28.K28Z017.datum770.translatedRoot
  t2 := Elkies28.K28Z017.datum771.translatedRoot
  exponent := Elkies28.K28Z017.datum769.exponent
  root0 := Elkies28.K28Z017.datum769.root
  root1 := Elkies28.K28Z017.datum770.root
  root2 := Elkies28.K28Z017.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65186, by decide⟩ ⟨65187, by decide⟩ ⟨65188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144506) = [(65186, 2), (65187, 2), (65188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum769 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum770 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum771 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum769 (mem325 Elkies28.K28Z017.datum769 hm0) ⟨65186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum770 (mem325 Elkies28.K28Z017.datum770 hm1) ⟨65187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum771 (mem325 Elkies28.K28Z017.datum771 hm2) ⟨65188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144506

namespace Row144507
local instance : Fact (Nat.Prime 819617) := ⟨Elkies28.K28Z017.datum773.prime⟩
noncomputable def split : SplitData 819617 where
  t0 := Elkies28.K28Z017.datum773.translatedRoot
  t1 := Elkies28.K28Z017.datum774.translatedRoot
  t2 := Elkies28.K28Z017.datum775.translatedRoot
  exponent := Elkies28.K28Z017.datum773.exponent
  root0 := Elkies28.K28Z017.datum773.root
  root1 := Elkies28.K28Z017.datum774.root
  root2 := Elkies28.K28Z017.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65190, by decide⟩ ⟨65191, by decide⟩ ⟨65192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144507) = [(65190, 2), (65191, 2), (65192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum773 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum774 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum775 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum773 (mem325 Elkies28.K28Z017.datum773 hm0) ⟨65190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum774 (mem325 Elkies28.K28Z017.datum774 hm1) ⟨65191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum775 (mem325 Elkies28.K28Z017.datum775 hm2) ⟨65192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144507

namespace Row144508
local instance : Fact (Nat.Prime 819691) := ⟨Elkies28.K28Z017.datum779.prime⟩
noncomputable def split : SplitData 819691 where
  t0 := Elkies28.K28Z017.datum779.translatedRoot
  t1 := Elkies28.K28Z017.datum780.translatedRoot
  t2 := Elkies28.K28Z017.datum781.translatedRoot
  exponent := Elkies28.K28Z017.datum779.exponent
  root0 := Elkies28.K28Z017.datum779.root
  root1 := Elkies28.K28Z017.datum780.root
  root2 := Elkies28.K28Z017.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65196, by decide⟩ ⟨65197, by decide⟩ ⟨65198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144508) = [(65196, 2), (65197, 2), (65198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum779 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum780 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum781 ∈ Elkies28.K28C325.rawData := by simp [Elkies28.K28C325.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum779 (mem325 Elkies28.K28Z017.datum779 hm0) ⟨65196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum780 (mem325 Elkies28.K28Z017.datum780 hm1) ⟨65197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum781 (mem325 Elkies28.K28Z017.datum781 hm2) ⟨65198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144508

namespace Row144509
local instance : Fact (Nat.Prime 819827) := ⟨Elkies28.K28Z017.datum790.prime⟩
noncomputable def split : SplitData 819827 where
  t0 := Elkies28.K28Z017.datum790.translatedRoot
  t1 := Elkies28.K28Z017.datum791.translatedRoot
  t2 := Elkies28.K28Z017.datum792.translatedRoot
  exponent := Elkies28.K28Z017.datum790.exponent
  root0 := Elkies28.K28Z017.datum790.root
  root1 := Elkies28.K28Z017.datum791.root
  root2 := Elkies28.K28Z017.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65207, by decide⟩ ⟨65208, by decide⟩ ⟨65209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144509) = [(65207, 2), (65208, 2), (65209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum790 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum791 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum792 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum790 (mem326 Elkies28.K28Z017.datum790 hm0) ⟨65207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum791 (mem326 Elkies28.K28Z017.datum791 hm1) ⟨65208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum792 (mem326 Elkies28.K28Z017.datum792 hm2) ⟨65209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144509

namespace Row144510
local instance : Fact (Nat.Prime 819913) := ⟨Elkies28.K28Z017.datum796.prime⟩
noncomputable def split : SplitData 819913 where
  t0 := Elkies28.K28Z017.datum796.translatedRoot
  t1 := Elkies28.K28Z017.datum797.translatedRoot
  t2 := Elkies28.K28Z017.datum798.translatedRoot
  exponent := Elkies28.K28Z017.datum796.exponent
  root0 := Elkies28.K28Z017.datum796.root
  root1 := Elkies28.K28Z017.datum797.root
  root2 := Elkies28.K28Z017.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65213, by decide⟩ ⟨65214, by decide⟩ ⟨65215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144510) = [(65213, 2), (65214, 2), (65215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum796 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum797 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum798 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum796 (mem326 Elkies28.K28Z017.datum796 hm0) ⟨65213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum797 (mem326 Elkies28.K28Z017.datum797 hm1) ⟨65214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum798 (mem326 Elkies28.K28Z017.datum798 hm2) ⟨65215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144510

namespace Row144511
local instance : Fact (Nat.Prime 819937) := ⟨Elkies28.K28Z017.datum799.prime⟩
noncomputable def split : SplitData 819937 where
  t0 := Elkies28.K28Z017.datum799.translatedRoot
  t1 := Elkies28.K28Z017.datum800.translatedRoot
  t2 := Elkies28.K28Z017.datum801.translatedRoot
  exponent := Elkies28.K28Z017.datum799.exponent
  root0 := Elkies28.K28Z017.datum799.root
  root1 := Elkies28.K28Z017.datum800.root
  root2 := Elkies28.K28Z017.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65216, by decide⟩ ⟨65217, by decide⟩ ⟨65218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144511) = [(65216, 2), (65217, 2), (65218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum799 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum800 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum801 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum799 (mem326 Elkies28.K28Z017.datum799 hm0) ⟨65216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum800 (mem326 Elkies28.K28Z017.datum800 hm1) ⟨65217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum801 (mem326 Elkies28.K28Z017.datum801 hm2) ⟨65218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144511

namespace Row144512
local instance : Fact (Nat.Prime 820037) := ⟨Elkies28.K28Z017.datum803.prime⟩
noncomputable def split : SplitData 820037 where
  t0 := Elkies28.K28Z017.datum803.translatedRoot
  t1 := Elkies28.K28Z017.datum804.translatedRoot
  t2 := Elkies28.K28Z017.datum805.translatedRoot
  exponent := Elkies28.K28Z017.datum803.exponent
  root0 := Elkies28.K28Z017.datum803.root
  root1 := Elkies28.K28Z017.datum804.root
  root2 := Elkies28.K28Z017.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65220, by decide⟩ ⟨65221, by decide⟩ ⟨65222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144512) = [(65220, 2), (65221, 2), (65222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum803 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum804 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum805 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum803 (mem326 Elkies28.K28Z017.datum803 hm0) ⟨65220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum804 (mem326 Elkies28.K28Z017.datum804 hm1) ⟨65221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum805 (mem326 Elkies28.K28Z017.datum805 hm2) ⟨65222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144512

namespace Row144513
local instance : Fact (Nat.Prime 820273) := ⟨Elkies28.K28Z017.datum817.prime⟩
noncomputable def split : SplitData 820273 where
  t0 := Elkies28.K28Z017.datum817.translatedRoot
  t1 := Elkies28.K28Z017.datum818.translatedRoot
  t2 := Elkies28.K28Z017.datum819.translatedRoot
  exponent := Elkies28.K28Z017.datum817.exponent
  root0 := Elkies28.K28Z017.datum817.root
  root1 := Elkies28.K28Z017.datum818.root
  root2 := Elkies28.K28Z017.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65234, by decide⟩ ⟨65235, by decide⟩ ⟨65236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144513) = [(65234, 2), (65235, 2), (65236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum817 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum818 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum819 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum817 (mem326 Elkies28.K28Z017.datum817 hm0) ⟨65234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum818 (mem326 Elkies28.K28Z017.datum818 hm1) ⟨65235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum819 (mem326 Elkies28.K28Z017.datum819 hm2) ⟨65236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144513

namespace Row144514
local instance : Fact (Nat.Prime 820333) := ⟨Elkies28.K28Z017.datum823.prime⟩
noncomputable def split : SplitData 820333 where
  t0 := Elkies28.K28Z017.datum823.translatedRoot
  t1 := Elkies28.K28Z017.datum824.translatedRoot
  t2 := Elkies28.K28Z017.datum825.translatedRoot
  exponent := Elkies28.K28Z017.datum823.exponent
  root0 := Elkies28.K28Z017.datum823.root
  root1 := Elkies28.K28Z017.datum824.root
  root2 := Elkies28.K28Z017.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65240, by decide⟩ ⟨65241, by decide⟩ ⟨65242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144514) = [(65240, 2), (65241, 2), (65242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum823 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum824 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum825 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum823 (mem326 Elkies28.K28Z017.datum823 hm0) ⟨65240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum824 (mem326 Elkies28.K28Z017.datum824 hm1) ⟨65241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum825 (mem326 Elkies28.K28Z017.datum825 hm2) ⟨65242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144514

namespace Row144515
local instance : Fact (Nat.Prime 820399) := ⟨Elkies28.K28Z017.datum829.prime⟩
noncomputable def split : SplitData 820399 where
  t0 := Elkies28.K28Z017.datum829.translatedRoot
  t1 := Elkies28.K28Z017.datum830.translatedRoot
  t2 := Elkies28.K28Z017.datum831.translatedRoot
  exponent := Elkies28.K28Z017.datum829.exponent
  root0 := Elkies28.K28Z017.datum829.root
  root1 := Elkies28.K28Z017.datum830.root
  root2 := Elkies28.K28Z017.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65246, by decide⟩ ⟨65247, by decide⟩ ⟨65248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144515) = [(65246, 2), (65247, 2), (65248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum829 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum830 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum831 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum829 (mem326 Elkies28.K28Z017.datum829 hm0) ⟨65246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum830 (mem326 Elkies28.K28Z017.datum830 hm1) ⟨65247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum831 (mem326 Elkies28.K28Z017.datum831 hm2) ⟨65248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144515

namespace Row144516
local instance : Fact (Nat.Prime 820537) := ⟨Elkies28.K28Z017.datum835.prime⟩
noncomputable def split : SplitData 820537 where
  t0 := Elkies28.K28Z017.datum835.translatedRoot
  t1 := Elkies28.K28Z017.datum836.translatedRoot
  t2 := Elkies28.K28Z017.datum837.translatedRoot
  exponent := Elkies28.K28Z017.datum835.exponent
  root0 := Elkies28.K28Z017.datum835.root
  root1 := Elkies28.K28Z017.datum836.root
  root2 := Elkies28.K28Z017.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65252, by decide⟩ ⟨65253, by decide⟩ ⟨65254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144516) = [(65252, 2), (65253, 2), (65254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum835 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum836 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum837 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum835 (mem326 Elkies28.K28Z017.datum835 hm0) ⟨65252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum836 (mem326 Elkies28.K28Z017.datum836 hm1) ⟨65253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum837 (mem326 Elkies28.K28Z017.datum837 hm2) ⟨65254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144516

namespace Row144517
local instance : Fact (Nat.Prime 820577) := ⟨Elkies28.K28Z017.datum839.prime⟩
noncomputable def split : SplitData 820577 where
  t0 := Elkies28.K28Z017.datum839.translatedRoot
  t1 := Elkies28.K28Z017.datum840.translatedRoot
  t2 := Elkies28.K28Z017.datum841.translatedRoot
  exponent := Elkies28.K28Z017.datum839.exponent
  root0 := Elkies28.K28Z017.datum839.root
  root1 := Elkies28.K28Z017.datum840.root
  root2 := Elkies28.K28Z017.datum841.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65256, by decide⟩ ⟨65257, by decide⟩ ⟨65258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144517) = [(65256, 2), (65257, 2), (65258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum839 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum840 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum841 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum839 (mem326 Elkies28.K28Z017.datum839 hm0) ⟨65256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum840 (mem326 Elkies28.K28Z017.datum840 hm1) ⟨65257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum841 (mem326 Elkies28.K28Z017.datum841 hm2) ⟨65258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144517

namespace Row144518
local instance : Fact (Nat.Prime 820649) := ⟨Elkies28.K28Z017.datum845.prime⟩
noncomputable def split : SplitData 820649 where
  t0 := Elkies28.K28Z017.datum845.translatedRoot
  t1 := Elkies28.K28Z017.datum846.translatedRoot
  t2 := Elkies28.K28Z017.datum847.translatedRoot
  exponent := Elkies28.K28Z017.datum845.exponent
  root0 := Elkies28.K28Z017.datum845.root
  root1 := Elkies28.K28Z017.datum846.root
  root2 := Elkies28.K28Z017.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65262, by decide⟩ ⟨65263, by decide⟩ ⟨65264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144518) = [(65262, 2), (65263, 2), (65264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum845 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum846 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum847 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum845 (mem326 Elkies28.K28Z017.datum845 hm0) ⟨65262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum846 (mem326 Elkies28.K28Z017.datum846 hm1) ⟨65263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum847 (mem326 Elkies28.K28Z017.datum847 hm2) ⟨65264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144518

namespace Row144519
local instance : Fact (Nat.Prime 820691) := ⟨Elkies28.K28Z017.datum850.prime⟩
noncomputable def split : SplitData 820691 where
  t0 := Elkies28.K28Z017.datum850.translatedRoot
  t1 := Elkies28.K28Z017.datum851.translatedRoot
  t2 := Elkies28.K28Z017.datum852.translatedRoot
  exponent := Elkies28.K28Z017.datum850.exponent
  root0 := Elkies28.K28Z017.datum850.root
  root1 := Elkies28.K28Z017.datum851.root
  root2 := Elkies28.K28Z017.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65267, by decide⟩ ⟨65268, by decide⟩ ⟨65269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144519) = [(65267, 2), (65268, 2), (65269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum850 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum851 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum852 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum850 (mem326 Elkies28.K28Z017.datum850 hm0) ⟨65267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum851 (mem326 Elkies28.K28Z017.datum851 hm1) ⟨65268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum852 (mem326 Elkies28.K28Z017.datum852 hm2) ⟨65269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144519

namespace Row144520
local instance : Fact (Nat.Prime 820733) := ⟨Elkies28.K28Z017.datum854.prime⟩
noncomputable def split : SplitData 820733 where
  t0 := Elkies28.K28Z017.datum854.translatedRoot
  t1 := Elkies28.K28Z017.datum855.translatedRoot
  t2 := Elkies28.K28Z017.datum856.translatedRoot
  exponent := Elkies28.K28Z017.datum854.exponent
  root0 := Elkies28.K28Z017.datum854.root
  root1 := Elkies28.K28Z017.datum855.root
  root2 := Elkies28.K28Z017.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65271, by decide⟩ ⟨65272, by decide⟩ ⟨65273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144520) = [(65271, 2), (65272, 2), (65273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum854 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum855 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum856 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum854 (mem326 Elkies28.K28Z017.datum854 hm0) ⟨65271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum855 (mem326 Elkies28.K28Z017.datum855 hm1) ⟨65272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum856 (mem326 Elkies28.K28Z017.datum856 hm2) ⟨65273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144520

namespace Row144521
local instance : Fact (Nat.Prime 820747) := ⟨Elkies28.K28Z017.datum857.prime⟩
noncomputable def split : SplitData 820747 where
  t0 := Elkies28.K28Z017.datum857.translatedRoot
  t1 := Elkies28.K28Z017.datum858.translatedRoot
  t2 := Elkies28.K28Z017.datum859.translatedRoot
  exponent := Elkies28.K28Z017.datum857.exponent
  root0 := Elkies28.K28Z017.datum857.root
  root1 := Elkies28.K28Z017.datum858.root
  root2 := Elkies28.K28Z017.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65274, by decide⟩ ⟨65275, by decide⟩ ⟨65276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144521) = [(65274, 2), (65275, 2), (65276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum857 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum858 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum859 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum857 (mem326 Elkies28.K28Z017.datum857 hm0) ⟨65274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum858 (mem326 Elkies28.K28Z017.datum858 hm1) ⟨65275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum859 (mem326 Elkies28.K28Z017.datum859 hm2) ⟨65276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144521

namespace Row144522
local instance : Fact (Nat.Prime 820957) := ⟨Elkies28.K28Z017.datum870.prime⟩
noncomputable def split : SplitData 820957 where
  t0 := Elkies28.K28Z017.datum870.translatedRoot
  t1 := Elkies28.K28Z017.datum871.translatedRoot
  t2 := Elkies28.K28Z017.datum872.translatedRoot
  exponent := Elkies28.K28Z017.datum870.exponent
  root0 := Elkies28.K28Z017.datum870.root
  root1 := Elkies28.K28Z017.datum871.root
  root2 := Elkies28.K28Z017.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65287, by decide⟩ ⟨65288, by decide⟩ ⟨65289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144522) = [(65287, 2), (65288, 2), (65289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum870 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum871 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum872 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum870 (mem326 Elkies28.K28Z017.datum870 hm0) ⟨65287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum871 (mem326 Elkies28.K28Z017.datum871 hm1) ⟨65288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum872 (mem326 Elkies28.K28Z017.datum872 hm2) ⟨65289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144522

namespace Row144523
local instance : Fact (Nat.Prime 821027) := ⟨Elkies28.K28Z017.datum877.prime⟩
noncomputable def split : SplitData 821027 where
  t0 := Elkies28.K28Z017.datum877.translatedRoot
  t1 := Elkies28.K28Z017.datum878.translatedRoot
  t2 := Elkies28.K28Z017.datum879.translatedRoot
  exponent := Elkies28.K28Z017.datum877.exponent
  root0 := Elkies28.K28Z017.datum877.root
  root1 := Elkies28.K28Z017.datum878.root
  root2 := Elkies28.K28Z017.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65294, by decide⟩ ⟨65295, by decide⟩ ⟨65296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144523) = [(65294, 2), (65295, 2), (65296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum877 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum878 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum879 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum877 (mem326 Elkies28.K28Z017.datum877 hm0) ⟨65294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum878 (mem326 Elkies28.K28Z017.datum878 hm1) ⟨65295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum879 (mem326 Elkies28.K28Z017.datum879 hm2) ⟨65296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144523

namespace Row144524
local instance : Fact (Nat.Prime 821101) := ⟨Elkies28.K28Z017.datum884.prime⟩
noncomputable def split : SplitData 821101 where
  t0 := Elkies28.K28Z017.datum884.translatedRoot
  t1 := Elkies28.K28Z017.datum885.translatedRoot
  t2 := Elkies28.K28Z017.datum886.translatedRoot
  exponent := Elkies28.K28Z017.datum884.exponent
  root0 := Elkies28.K28Z017.datum884.root
  root1 := Elkies28.K28Z017.datum885.root
  root2 := Elkies28.K28Z017.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65301, by decide⟩ ⟨65302, by decide⟩ ⟨65303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144524) = [(65301, 2), (65302, 2), (65303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum884 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum885 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum886 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum884 (mem326 Elkies28.K28Z017.datum884 hm0) ⟨65301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum885 (mem326 Elkies28.K28Z017.datum885 hm1) ⟨65302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum886 (mem326 Elkies28.K28Z017.datum886 hm2) ⟨65303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144524

namespace Row144525
local instance : Fact (Nat.Prime 821113) := ⟨Elkies28.K28Z017.datum887.prime⟩
noncomputable def split : SplitData 821113 where
  t0 := Elkies28.K28Z017.datum887.translatedRoot
  t1 := Elkies28.K28Z017.datum888.translatedRoot
  t2 := Elkies28.K28Z017.datum889.translatedRoot
  exponent := Elkies28.K28Z017.datum887.exponent
  root0 := Elkies28.K28Z017.datum887.root
  root1 := Elkies28.K28Z017.datum888.root
  root2 := Elkies28.K28Z017.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65304, by decide⟩ ⟨65305, by decide⟩ ⟨65306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144525) = [(65304, 2), (65305, 2), (65306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum887 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum888 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum889 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum887 (mem326 Elkies28.K28Z017.datum887 hm0) ⟨65304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum888 (mem326 Elkies28.K28Z017.datum888 hm1) ⟨65305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum889 (mem326 Elkies28.K28Z017.datum889 hm2) ⟨65306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144525

namespace Row144526
local instance : Fact (Nat.Prime 821167) := ⟨Elkies28.K28Z017.datum893.prime⟩
noncomputable def split : SplitData 821167 where
  t0 := Elkies28.K28Z017.datum893.translatedRoot
  t1 := Elkies28.K28Z017.datum894.translatedRoot
  t2 := Elkies28.K28Z017.datum895.translatedRoot
  exponent := Elkies28.K28Z017.datum893.exponent
  root0 := Elkies28.K28Z017.datum893.root
  root1 := Elkies28.K28Z017.datum894.root
  root2 := Elkies28.K28Z017.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65310, by decide⟩ ⟨65311, by decide⟩ ⟨65312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144526) = [(65310, 2), (65311, 2), (65312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum893 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum894 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum895 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum893 (mem326 Elkies28.K28Z017.datum893 hm0) ⟨65310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum894 (mem326 Elkies28.K28Z017.datum894 hm1) ⟨65311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum895 (mem326 Elkies28.K28Z017.datum895 hm2) ⟨65312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144526

namespace Row144527
local instance : Fact (Nat.Prime 821207) := ⟨Elkies28.K28Z017.datum897.prime⟩
noncomputable def split : SplitData 821207 where
  t0 := Elkies28.K28Z017.datum897.translatedRoot
  t1 := Elkies28.K28Z017.datum898.translatedRoot
  t2 := Elkies28.K28Z017.datum899.translatedRoot
  exponent := Elkies28.K28Z017.datum897.exponent
  root0 := Elkies28.K28Z017.datum897.root
  root1 := Elkies28.K28Z017.datum898.root
  root2 := Elkies28.K28Z017.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65314, by decide⟩ ⟨65315, by decide⟩ ⟨65316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144527) = [(65314, 2), (65315, 2), (65316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum897 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum898 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum899 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum897 (mem326 Elkies28.K28Z017.datum897 hm0) ⟨65314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum898 (mem326 Elkies28.K28Z017.datum898 hm1) ⟨65315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum899 (mem326 Elkies28.K28Z017.datum899 hm2) ⟨65316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144527

namespace Row144528
local instance : Fact (Nat.Prime 821209) := ⟨Elkies28.K28Z017.datum900.prime⟩
noncomputable def split : SplitData 821209 where
  t0 := Elkies28.K28Z017.datum900.translatedRoot
  t1 := Elkies28.K28Z017.datum901.translatedRoot
  t2 := Elkies28.K28Z017.datum902.translatedRoot
  exponent := Elkies28.K28Z017.datum900.exponent
  root0 := Elkies28.K28Z017.datum900.root
  root1 := Elkies28.K28Z017.datum901.root
  root2 := Elkies28.K28Z017.datum902.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65317, by decide⟩ ⟨65318, by decide⟩ ⟨65319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144528) = [(65317, 2), (65318, 2), (65319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum900 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum901 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum902 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum900 (mem326 Elkies28.K28Z017.datum900 hm0) ⟨65317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum901 (mem326 Elkies28.K28Z017.datum901 hm1) ⟨65318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum902 (mem326 Elkies28.K28Z017.datum902 hm2) ⟨65319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144528

namespace Row144529
local instance : Fact (Nat.Prime 821291) := ⟨Elkies28.K28Z017.datum905.prime⟩
noncomputable def split : SplitData 821291 where
  t0 := Elkies28.K28Z017.datum905.translatedRoot
  t1 := Elkies28.K28Z017.datum906.translatedRoot
  t2 := Elkies28.K28Z017.datum907.translatedRoot
  exponent := Elkies28.K28Z017.datum905.exponent
  root0 := Elkies28.K28Z017.datum905.root
  root1 := Elkies28.K28Z017.datum906.root
  root2 := Elkies28.K28Z017.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65322, by decide⟩ ⟨65323, by decide⟩ ⟨65324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144529) = [(65322, 2), (65323, 2), (65324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum905 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum906 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum907 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum905 (mem326 Elkies28.K28Z017.datum905 hm0) ⟨65322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum906 (mem326 Elkies28.K28Z017.datum906 hm1) ⟨65323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum907 (mem326 Elkies28.K28Z017.datum907 hm2) ⟨65324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144529

namespace Row144530
local instance : Fact (Nat.Prime 821477) := ⟨Elkies28.K28Z017.datum915.prime⟩
noncomputable def split : SplitData 821477 where
  t0 := Elkies28.K28Z017.datum915.translatedRoot
  t1 := Elkies28.K28Z017.datum916.translatedRoot
  t2 := Elkies28.K28Z017.datum917.translatedRoot
  exponent := Elkies28.K28Z017.datum915.exponent
  root0 := Elkies28.K28Z017.datum915.root
  root1 := Elkies28.K28Z017.datum916.root
  root2 := Elkies28.K28Z017.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65332, by decide⟩ ⟨65333, by decide⟩ ⟨65334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144530) = [(65332, 2), (65333, 2), (65334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum915 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum916 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum917 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum915 (mem326 Elkies28.K28Z017.datum915 hm0) ⟨65332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum916 (mem326 Elkies28.K28Z017.datum916 hm1) ⟨65333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum917 (mem326 Elkies28.K28Z017.datum917 hm2) ⟨65334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144530

namespace Row144531
local instance : Fact (Nat.Prime 821507) := ⟨Elkies28.K28Z017.datum920.prime⟩
noncomputable def split : SplitData 821507 where
  t0 := Elkies28.K28Z017.datum920.translatedRoot
  t1 := Elkies28.K28Z017.datum921.translatedRoot
  t2 := Elkies28.K28Z017.datum922.translatedRoot
  exponent := Elkies28.K28Z017.datum920.exponent
  root0 := Elkies28.K28Z017.datum920.root
  root1 := Elkies28.K28Z017.datum921.root
  root2 := Elkies28.K28Z017.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65337, by decide⟩ ⟨65338, by decide⟩ ⟨65339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144531) = [(65337, 2), (65338, 2), (65339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum920 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum921 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum922 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum920 (mem326 Elkies28.K28Z017.datum920 hm0) ⟨65337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum921 (mem326 Elkies28.K28Z017.datum921 hm1) ⟨65338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum922 (mem326 Elkies28.K28Z017.datum922 hm2) ⟨65339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144531

namespace Row144532
local instance : Fact (Nat.Prime 821551) := ⟨Elkies28.K28Z017.datum924.prime⟩
noncomputable def split : SplitData 821551 where
  t0 := Elkies28.K28Z017.datum924.translatedRoot
  t1 := Elkies28.K28Z017.datum925.translatedRoot
  t2 := Elkies28.K28Z017.datum926.translatedRoot
  exponent := Elkies28.K28Z017.datum924.exponent
  root0 := Elkies28.K28Z017.datum924.root
  root1 := Elkies28.K28Z017.datum925.root
  root2 := Elkies28.K28Z017.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65341, by decide⟩ ⟨65342, by decide⟩ ⟨65343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144532) = [(65341, 2), (65342, 2), (65343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum924 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum925 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum926 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum924 (mem326 Elkies28.K28Z017.datum924 hm0) ⟨65341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum925 (mem326 Elkies28.K28Z017.datum925 hm1) ⟨65342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum926 (mem326 Elkies28.K28Z017.datum926 hm2) ⟨65343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144532

namespace Row144533
local instance : Fact (Nat.Prime 821573) := ⟨Elkies28.K28Z017.datum927.prime⟩
noncomputable def split : SplitData 821573 where
  t0 := Elkies28.K28Z017.datum927.translatedRoot
  t1 := Elkies28.K28Z017.datum928.translatedRoot
  t2 := Elkies28.K28Z017.datum929.translatedRoot
  exponent := Elkies28.K28Z017.datum927.exponent
  root0 := Elkies28.K28Z017.datum927.root
  root1 := Elkies28.K28Z017.datum928.root
  root2 := Elkies28.K28Z017.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65344, by decide⟩ ⟨65345, by decide⟩ ⟨65346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144533) = [(65344, 2), (65345, 2), (65346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum927 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum928 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum929 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum927 (mem326 Elkies28.K28Z017.datum927 hm0) ⟨65344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum928 (mem326 Elkies28.K28Z017.datum928 hm1) ⟨65345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum929 (mem326 Elkies28.K28Z017.datum929 hm2) ⟨65346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144533

namespace Row144534
local instance : Fact (Nat.Prime 821663) := ⟨Elkies28.K28Z017.datum933.prime⟩
noncomputable def split : SplitData 821663 where
  t0 := Elkies28.K28Z017.datum933.translatedRoot
  t1 := Elkies28.K28Z017.datum934.translatedRoot
  t2 := Elkies28.K28Z017.datum935.translatedRoot
  exponent := Elkies28.K28Z017.datum933.exponent
  root0 := Elkies28.K28Z017.datum933.root
  root1 := Elkies28.K28Z017.datum934.root
  root2 := Elkies28.K28Z017.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65350, by decide⟩ ⟨65351, by decide⟩ ⟨65352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144534) = [(65350, 2), (65351, 2), (65352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum933 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum934 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum935 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum933 (mem326 Elkies28.K28Z017.datum933 hm0) ⟨65350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum934 (mem326 Elkies28.K28Z017.datum934 hm1) ⟨65351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum935 (mem326 Elkies28.K28Z017.datum935 hm2) ⟨65352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144534

namespace Row144535
local instance : Fact (Nat.Prime 821801) := ⟨Elkies28.K28Z017.datum939.prime⟩
noncomputable def split : SplitData 821801 where
  t0 := Elkies28.K28Z017.datum939.translatedRoot
  t1 := Elkies28.K28Z017.datum940.translatedRoot
  t2 := Elkies28.K28Z017.datum941.translatedRoot
  exponent := Elkies28.K28Z017.datum939.exponent
  root0 := Elkies28.K28Z017.datum939.root
  root1 := Elkies28.K28Z017.datum940.root
  root2 := Elkies28.K28Z017.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65356, by decide⟩ ⟨65357, by decide⟩ ⟨65358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144535) = [(65356, 2), (65357, 2), (65358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum939 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum940 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum941 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum939 (mem326 Elkies28.K28Z017.datum939 hm0) ⟨65356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum940 (mem326 Elkies28.K28Z017.datum940 hm1) ⟨65357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum941 (mem326 Elkies28.K28Z017.datum941 hm2) ⟨65358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144535

namespace Row144536
local instance : Fact (Nat.Prime 821819) := ⟨Elkies28.K28Z017.datum944.prime⟩
noncomputable def split : SplitData 821819 where
  t0 := Elkies28.K28Z017.datum944.translatedRoot
  t1 := Elkies28.K28Z017.datum945.translatedRoot
  t2 := Elkies28.K28Z017.datum946.translatedRoot
  exponent := Elkies28.K28Z017.datum944.exponent
  root0 := Elkies28.K28Z017.datum944.root
  root1 := Elkies28.K28Z017.datum945.root
  root2 := Elkies28.K28Z017.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65361, by decide⟩ ⟨65362, by decide⟩ ⟨65363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144536) = [(65361, 2), (65362, 2), (65363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum944 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum945 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum946 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum944 (mem326 Elkies28.K28Z017.datum944 hm0) ⟨65361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum945 (mem326 Elkies28.K28Z017.datum945 hm1) ⟨65362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum946 (mem326 Elkies28.K28Z017.datum946 hm2) ⟨65363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144536

namespace Row144537
local instance : Fact (Nat.Prime 821857) := ⟨Elkies28.K28Z017.datum949.prime⟩
noncomputable def split : SplitData 821857 where
  t0 := Elkies28.K28Z017.datum949.translatedRoot
  t1 := Elkies28.K28Z017.datum950.translatedRoot
  t2 := Elkies28.K28Z017.datum951.translatedRoot
  exponent := Elkies28.K28Z017.datum949.exponent
  root0 := Elkies28.K28Z017.datum949.root
  root1 := Elkies28.K28Z017.datum950.root
  root2 := Elkies28.K28Z017.datum951.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65366, by decide⟩ ⟨65367, by decide⟩ ⟨65368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144537) = [(65366, 2), (65367, 2), (65368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum949 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum950 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum951 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum949 (mem326 Elkies28.K28Z017.datum949 hm0) ⟨65366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum950 (mem326 Elkies28.K28Z017.datum950 hm1) ⟨65367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum951 (mem326 Elkies28.K28Z017.datum951 hm2) ⟨65368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144537

namespace Row144538
local instance : Fact (Nat.Prime 822007) := ⟨Elkies28.K28Z017.datum957.prime⟩
noncomputable def split : SplitData 822007 where
  t0 := Elkies28.K28Z017.datum957.translatedRoot
  t1 := Elkies28.K28Z017.datum958.translatedRoot
  t2 := Elkies28.K28Z017.datum959.translatedRoot
  exponent := Elkies28.K28Z017.datum957.exponent
  root0 := Elkies28.K28Z017.datum957.root
  root1 := Elkies28.K28Z017.datum958.root
  root2 := Elkies28.K28Z017.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65374, by decide⟩ ⟨65375, by decide⟩ ⟨65376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144538) = [(65374, 2), (65375, 2), (65376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum957 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum958 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum959 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum957 (mem326 Elkies28.K28Z017.datum957 hm0) ⟨65374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum958 (mem326 Elkies28.K28Z017.datum958 hm1) ⟨65375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum959 (mem326 Elkies28.K28Z017.datum959 hm2) ⟨65376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144538

namespace Row144539
local instance : Fact (Nat.Prime 822013) := ⟨Elkies28.K28Z017.datum961.prime⟩
noncomputable def split : SplitData 822013 where
  t0 := Elkies28.K28Z017.datum961.translatedRoot
  t1 := Elkies28.K28Z017.datum962.translatedRoot
  t2 := Elkies28.K28Z017.datum963.translatedRoot
  exponent := Elkies28.K28Z017.datum961.exponent
  root0 := Elkies28.K28Z017.datum961.root
  root1 := Elkies28.K28Z017.datum962.root
  root2 := Elkies28.K28Z017.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65378, by decide⟩ ⟨65379, by decide⟩ ⟨65380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144539) = [(65378, 2), (65379, 2), (65380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum961 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum962 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum963 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum961 (mem326 Elkies28.K28Z017.datum961 hm0) ⟨65378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum962 (mem326 Elkies28.K28Z017.datum962 hm1) ⟨65379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum963 (mem326 Elkies28.K28Z017.datum963 hm2) ⟨65380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144539

namespace Row144540
local instance : Fact (Nat.Prime 822067) := ⟨Elkies28.K28Z017.datum966.prime⟩
noncomputable def split : SplitData 822067 where
  t0 := Elkies28.K28Z017.datum966.translatedRoot
  t1 := Elkies28.K28Z017.datum967.translatedRoot
  t2 := Elkies28.K28Z017.datum968.translatedRoot
  exponent := Elkies28.K28Z017.datum966.exponent
  root0 := Elkies28.K28Z017.datum966.root
  root1 := Elkies28.K28Z017.datum967.root
  root2 := Elkies28.K28Z017.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65383, by decide⟩ ⟨65384, by decide⟩ ⟨65385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144540) = [(65383, 2), (65384, 2), (65385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum966 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum967 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum968 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum966 (mem326 Elkies28.K28Z017.datum966 hm0) ⟨65383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum967 (mem326 Elkies28.K28Z017.datum967 hm1) ⟨65384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum968 (mem326 Elkies28.K28Z017.datum968 hm2) ⟨65385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144540

namespace Row144541
local instance : Fact (Nat.Prime 822079) := ⟨Elkies28.K28Z017.datum969.prime⟩
noncomputable def split : SplitData 822079 where
  t0 := Elkies28.K28Z017.datum969.translatedRoot
  t1 := Elkies28.K28Z017.datum970.translatedRoot
  t2 := Elkies28.K28Z017.datum971.translatedRoot
  exponent := Elkies28.K28Z017.datum969.exponent
  root0 := Elkies28.K28Z017.datum969.root
  root1 := Elkies28.K28Z017.datum970.root
  root2 := Elkies28.K28Z017.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65386, by decide⟩ ⟨65387, by decide⟩ ⟨65388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144541) = [(65386, 2), (65387, 2), (65388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum969 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum970 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum971 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum969 (mem326 Elkies28.K28Z017.datum969 hm0) ⟨65386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum970 (mem326 Elkies28.K28Z017.datum970 hm1) ⟨65387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum971 (mem326 Elkies28.K28Z017.datum971 hm2) ⟨65388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144541

namespace Row144542
local instance : Fact (Nat.Prime 822229) := ⟨Elkies28.K28Z017.datum977.prime⟩
noncomputable def split : SplitData 822229 where
  t0 := Elkies28.K28Z017.datum977.translatedRoot
  t1 := Elkies28.K28Z017.datum978.translatedRoot
  t2 := Elkies28.K28Z017.datum979.translatedRoot
  exponent := Elkies28.K28Z017.datum977.exponent
  root0 := Elkies28.K28Z017.datum977.root
  root1 := Elkies28.K28Z017.datum978.root
  root2 := Elkies28.K28Z017.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65394, by decide⟩ ⟨65395, by decide⟩ ⟨65396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144542) = [(65394, 2), (65395, 2), (65396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum977 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum978 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum979 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum977 (mem326 Elkies28.K28Z017.datum977 hm0) ⟨65394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum978 (mem326 Elkies28.K28Z017.datum978 hm1) ⟨65395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum979 (mem326 Elkies28.K28Z017.datum979 hm2) ⟨65396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144542

namespace Row144543
local instance : Fact (Nat.Prime 822253) := ⟨Elkies28.K28Z017.datum981.prime⟩
noncomputable def split : SplitData 822253 where
  t0 := Elkies28.K28Z017.datum981.translatedRoot
  t1 := Elkies28.K28Z017.datum982.translatedRoot
  t2 := Elkies28.K28Z017.datum983.translatedRoot
  exponent := Elkies28.K28Z017.datum981.exponent
  root0 := Elkies28.K28Z017.datum981.root
  root1 := Elkies28.K28Z017.datum982.root
  root2 := Elkies28.K28Z017.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65398, by decide⟩ ⟨65399, by decide⟩ ⟨65400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144543) = [(65398, 2), (65399, 2), (65400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum981 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum982 ∈ Elkies28.K28C326.rawData := by simp [Elkies28.K28C326.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum983 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum981 (mem326 Elkies28.K28Z017.datum981 hm0) ⟨65398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum982 (mem326 Elkies28.K28Z017.datum982 hm1) ⟨65399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum983 (mem327 Elkies28.K28Z017.datum983 hm2) ⟨65400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144543

namespace Row144544
local instance : Fact (Nat.Prime 822361) := ⟨Elkies28.K28Z017.datum989.prime⟩
noncomputable def split : SplitData 822361 where
  t0 := Elkies28.K28Z017.datum989.translatedRoot
  t1 := Elkies28.K28Z017.datum990.translatedRoot
  t2 := Elkies28.K28Z017.datum991.translatedRoot
  exponent := Elkies28.K28Z017.datum989.exponent
  root0 := Elkies28.K28Z017.datum989.root
  root1 := Elkies28.K28Z017.datum990.root
  root2 := Elkies28.K28Z017.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65406, by decide⟩ ⟨65407, by decide⟩ ⟨65408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144544) = [(65406, 2), (65407, 2), (65408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum989 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum990 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum991 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum989 (mem327 Elkies28.K28Z017.datum989 hm0) ⟨65406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum990 (mem327 Elkies28.K28Z017.datum990 hm1) ⟨65407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum991 (mem327 Elkies28.K28Z017.datum991 hm2) ⟨65408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144544

namespace Row144545
local instance : Fact (Nat.Prime 822383) := ⟨Elkies28.K28Z017.datum993.prime⟩
noncomputable def split : SplitData 822383 where
  t0 := Elkies28.K28Z017.datum993.translatedRoot
  t1 := Elkies28.K28Z017.datum994.translatedRoot
  t2 := Elkies28.K28Z017.datum995.translatedRoot
  exponent := Elkies28.K28Z017.datum993.exponent
  root0 := Elkies28.K28Z017.datum993.root
  root1 := Elkies28.K28Z017.datum994.root
  root2 := Elkies28.K28Z017.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65410, by decide⟩ ⟨65411, by decide⟩ ⟨65412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144545) = [(65410, 2), (65411, 2), (65412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum993 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum994 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum995 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum993 (mem327 Elkies28.K28Z017.datum993 hm0) ⟨65410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum994 (mem327 Elkies28.K28Z017.datum994 hm1) ⟨65411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum995 (mem327 Elkies28.K28Z017.datum995 hm2) ⟨65412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144545

namespace Row144546
local instance : Fact (Nat.Prime 822541) := ⟨Elkies28.K28Z017.datum999.prime⟩
noncomputable def split : SplitData 822541 where
  t0 := Elkies28.K28Z017.datum999.translatedRoot
  t1 := Elkies28.K28Z018.datum000.translatedRoot
  t2 := Elkies28.K28Z018.datum001.translatedRoot
  exponent := Elkies28.K28Z017.datum999.exponent
  root0 := Elkies28.K28Z017.datum999.root
  root1 := Elkies28.K28Z018.datum000.root
  root2 := Elkies28.K28Z018.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65416, by decide⟩ ⟨65417, by decide⟩ ⟨65418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144546) = [(65416, 2), (65417, 2), (65418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum999 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum000 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum001 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum999 (mem327 Elkies28.K28Z017.datum999 hm0) ⟨65416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum000 (mem327 Elkies28.K28Z018.datum000 hm1) ⟨65417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum001 (mem327 Elkies28.K28Z018.datum001 hm2) ⟨65418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144546

namespace Row144547
local instance : Fact (Nat.Prime 822587) := ⟨Elkies28.K28Z018.datum004.prime⟩
noncomputable def split : SplitData 822587 where
  t0 := Elkies28.K28Z018.datum004.translatedRoot
  t1 := Elkies28.K28Z018.datum005.translatedRoot
  t2 := Elkies28.K28Z018.datum006.translatedRoot
  exponent := Elkies28.K28Z018.datum004.exponent
  root0 := Elkies28.K28Z018.datum004.root
  root1 := Elkies28.K28Z018.datum005.root
  root2 := Elkies28.K28Z018.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65421, by decide⟩ ⟨65422, by decide⟩ ⟨65423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144547) = [(65421, 2), (65422, 2), (65423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum004 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum005 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum006 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum004 (mem327 Elkies28.K28Z018.datum004 hm0) ⟨65421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum005 (mem327 Elkies28.K28Z018.datum005 hm1) ⟨65422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum006 (mem327 Elkies28.K28Z018.datum006 hm2) ⟨65423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144547

def part000 : List (Fin 149155) := [rowFin 144448, rowFin 144449, rowFin 144450, rowFin 144451, rowFin 144452, rowFin 144453, rowFin 144454, rowFin 144455, rowFin 144456, rowFin 144457]

def part001 : List (Fin 149155) := [rowFin 144458, rowFin 144459, rowFin 144460, rowFin 144461, rowFin 144462, rowFin 144463, rowFin 144464, rowFin 144465, rowFin 144466, rowFin 144467]

def part002 : List (Fin 149155) := [rowFin 144468, rowFin 144469, rowFin 144470, rowFin 144471, rowFin 144472, rowFin 144473, rowFin 144474, rowFin 144475, rowFin 144476, rowFin 144477]

def part003 : List (Fin 149155) := [rowFin 144478, rowFin 144479, rowFin 144480, rowFin 144481, rowFin 144482, rowFin 144483, rowFin 144484, rowFin 144485, rowFin 144486, rowFin 144487]

def part004 : List (Fin 149155) := [rowFin 144488, rowFin 144489, rowFin 144490, rowFin 144491, rowFin 144492, rowFin 144493, rowFin 144494, rowFin 144495, rowFin 144496, rowFin 144497]

def part005 : List (Fin 149155) := [rowFin 144498, rowFin 144499, rowFin 144500, rowFin 144501, rowFin 144502, rowFin 144503, rowFin 144504, rowFin 144505, rowFin 144506, rowFin 144507]

def part006 : List (Fin 149155) := [rowFin 144508, rowFin 144509, rowFin 144510, rowFin 144511, rowFin 144512, rowFin 144513, rowFin 144514, rowFin 144515, rowFin 144516, rowFin 144517]

def part007 : List (Fin 149155) := [rowFin 144518, rowFin 144519, rowFin 144520, rowFin 144521, rowFin 144522, rowFin 144523, rowFin 144524, rowFin 144525, rowFin 144526, rowFin 144527]

def part008 : List (Fin 149155) := [rowFin 144528, rowFin 144529, rowFin 144530, rowFin 144531, rowFin 144532, rowFin 144533, rowFin 144534, rowFin 144535, rowFin 144536, rowFin 144537]

def part009 : List (Fin 149155) := [rowFin 144538, rowFin 144539, rowFin 144540, rowFin 144541, rowFin 144542, rowFin 144543, rowFin 144544, rowFin 144545, rowFin 144546, rowFin 144547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144448.done (And.intro Row144449.done (And.intro Row144450.done (And.intro Row144451.done (And.intro Row144452.done (And.intro Row144453.done (And.intro Row144454.done (And.intro Row144455.done (And.intro Row144456.done (Row144457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144458.done (And.intro Row144459.done (And.intro Row144460.done (And.intro Row144461.done (And.intro Row144462.done (And.intro Row144463.done (And.intro Row144464.done (And.intro Row144465.done (And.intro Row144466.done (Row144467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144468.done (And.intro Row144469.done (And.intro Row144470.done (And.intro Row144471.done (And.intro Row144472.done (And.intro Row144473.done (And.intro Row144474.done (And.intro Row144475.done (And.intro Row144476.done (Row144477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144478.done (And.intro Row144479.done (And.intro Row144480.done (And.intro Row144481.done (And.intro Row144482.done (And.intro Row144483.done (And.intro Row144484.done (And.intro Row144485.done (And.intro Row144486.done (Row144487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144488.done (And.intro Row144489.done (And.intro Row144490.done (And.intro Row144491.done (And.intro Row144492.done (And.intro Row144493.done (And.intro Row144494.done (And.intro Row144495.done (And.intro Row144496.done (Row144497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144498.done (And.intro Row144499.done (And.intro Row144500.done (And.intro Row144501.done (And.intro Row144502.done (And.intro Row144503.done (And.intro Row144504.done (And.intro Row144505.done (And.intro Row144506.done (Row144507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144508.done (And.intro Row144509.done (And.intro Row144510.done (And.intro Row144511.done (And.intro Row144512.done (And.intro Row144513.done (And.intro Row144514.done (And.intro Row144515.done (And.intro Row144516.done (Row144517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144518.done (And.intro Row144519.done (And.intro Row144520.done (And.intro Row144521.done (And.intro Row144522.done (And.intro Row144523.done (And.intro Row144524.done (And.intro Row144525.done (And.intro Row144526.done (Row144527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144528.done (And.intro Row144529.done (And.intro Row144530.done (And.intro Row144531.done (And.intro Row144532.done (And.intro Row144533.done (And.intro Row144534.done (And.intro Row144535.done (And.intro Row144536.done (Row144537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144538.done (And.intro Row144539.done (And.intro Row144540.done (And.intro Row144541.done (And.intro Row144542.done (And.intro Row144543.done (And.intro Row144544.done (And.intro Row144545.done (And.intro Row144546.done (Row144547.done)))))))))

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
end Elkies28.ScalarShards.G109
