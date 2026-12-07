import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z024
import roots.K28Z025

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G121
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem359 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C359.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

private lemma mem360 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C360.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))

private lemma mem361 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C361.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem362 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C362.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row145648
local instance : Fact (Nat.Prime 909547) := ⟨Elkies28.K28Z024.datum471.prime⟩
noncomputable def split : SplitData 909547 where
  t0 := Elkies28.K28Z024.datum471.translatedRoot
  t1 := Elkies28.K28Z024.datum472.translatedRoot
  t2 := Elkies28.K28Z024.datum473.translatedRoot
  exponent := Elkies28.K28Z024.datum471.exponent
  root0 := Elkies28.K28Z024.datum471.root
  root1 := Elkies28.K28Z024.datum472.root
  root2 := Elkies28.K28Z024.datum473.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71888, by decide⟩ ⟨71889, by decide⟩ ⟨71890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145648) = [(71888, 2), (71889, 2), (71890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum471 (mem359 Elkies28.K28Z024.datum471 hm0) ⟨71888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum472 (mem359 Elkies28.K28Z024.datum472 hm1) ⟨71889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum473 (mem359 Elkies28.K28Z024.datum473 hm2) ⟨71890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145648

namespace Row145649
local instance : Fact (Nat.Prime 909611) := ⟨Elkies28.K28Z024.datum474.prime⟩
noncomputable def split : SplitData 909611 where
  t0 := Elkies28.K28Z024.datum474.translatedRoot
  t1 := Elkies28.K28Z024.datum475.translatedRoot
  t2 := Elkies28.K28Z024.datum476.translatedRoot
  exponent := Elkies28.K28Z024.datum474.exponent
  root0 := Elkies28.K28Z024.datum474.root
  root1 := Elkies28.K28Z024.datum475.root
  root2 := Elkies28.K28Z024.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71891, by decide⟩ ⟨71892, by decide⟩ ⟨71893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145649) = [(71891, 2), (71892, 2), (71893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum474 (mem359 Elkies28.K28Z024.datum474 hm0) ⟨71891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum475 (mem359 Elkies28.K28Z024.datum475 hm1) ⟨71892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum476 (mem359 Elkies28.K28Z024.datum476 hm2) ⟨71893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145649

namespace Row145650
local instance : Fact (Nat.Prime 909679) := ⟨Elkies28.K28Z024.datum478.prime⟩
noncomputable def split : SplitData 909679 where
  t0 := Elkies28.K28Z024.datum478.translatedRoot
  t1 := Elkies28.K28Z024.datum479.translatedRoot
  t2 := Elkies28.K28Z024.datum480.translatedRoot
  exponent := Elkies28.K28Z024.datum478.exponent
  root0 := Elkies28.K28Z024.datum478.root
  root1 := Elkies28.K28Z024.datum479.root
  root2 := Elkies28.K28Z024.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71895, by decide⟩ ⟨71896, by decide⟩ ⟨71897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145650) = [(71895, 2), (71896, 2), (71897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum478 (mem359 Elkies28.K28Z024.datum478 hm0) ⟨71895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum479 (mem359 Elkies28.K28Z024.datum479 hm1) ⟨71896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum480 (mem359 Elkies28.K28Z024.datum480 hm2) ⟨71897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145650

namespace Row145651
local instance : Fact (Nat.Prime 909683) := ⟨Elkies28.K28Z024.datum481.prime⟩
noncomputable def split : SplitData 909683 where
  t0 := Elkies28.K28Z024.datum481.translatedRoot
  t1 := Elkies28.K28Z024.datum482.translatedRoot
  t2 := Elkies28.K28Z024.datum483.translatedRoot
  exponent := Elkies28.K28Z024.datum481.exponent
  root0 := Elkies28.K28Z024.datum481.root
  root1 := Elkies28.K28Z024.datum482.root
  root2 := Elkies28.K28Z024.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71898, by decide⟩ ⟨71899, by decide⟩ ⟨71900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145651) = [(71898, 2), (71899, 2), (71900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum481 (mem359 Elkies28.K28Z024.datum481 hm0) ⟨71898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum482 (mem359 Elkies28.K28Z024.datum482 hm1) ⟨71899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum483 (mem359 Elkies28.K28Z024.datum483 hm2) ⟨71900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145651

namespace Row145652
local instance : Fact (Nat.Prime 909787) := ⟨Elkies28.K28Z024.datum490.prime⟩
noncomputable def split : SplitData 909787 where
  t0 := Elkies28.K28Z024.datum490.translatedRoot
  t1 := Elkies28.K28Z024.datum491.translatedRoot
  t2 := Elkies28.K28Z024.datum492.translatedRoot
  exponent := Elkies28.K28Z024.datum490.exponent
  root0 := Elkies28.K28Z024.datum490.root
  root1 := Elkies28.K28Z024.datum491.root
  root2 := Elkies28.K28Z024.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71907, by decide⟩ ⟨71908, by decide⟩ ⟨71909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145652) = [(71907, 2), (71908, 2), (71909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum490 (mem359 Elkies28.K28Z024.datum490 hm0) ⟨71907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum491 (mem359 Elkies28.K28Z024.datum491 hm1) ⟨71908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum492 (mem359 Elkies28.K28Z024.datum492 hm2) ⟨71909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145652

namespace Row145653
local instance : Fact (Nat.Prime 909803) := ⟨Elkies28.K28Z024.datum493.prime⟩
noncomputable def split : SplitData 909803 where
  t0 := Elkies28.K28Z024.datum493.translatedRoot
  t1 := Elkies28.K28Z024.datum494.translatedRoot
  t2 := Elkies28.K28Z024.datum495.translatedRoot
  exponent := Elkies28.K28Z024.datum493.exponent
  root0 := Elkies28.K28Z024.datum493.root
  root1 := Elkies28.K28Z024.datum494.root
  root2 := Elkies28.K28Z024.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71910, by decide⟩ ⟨71911, by decide⟩ ⟨71912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145653) = [(71910, 2), (71911, 2), (71912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum493 (mem359 Elkies28.K28Z024.datum493 hm0) ⟨71910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum494 (mem359 Elkies28.K28Z024.datum494 hm1) ⟨71911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum495 (mem359 Elkies28.K28Z024.datum495 hm2) ⟨71912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145653

namespace Row145654
local instance : Fact (Nat.Prime 909889) := ⟨Elkies28.K28Z024.datum500.prime⟩
noncomputable def split : SplitData 909889 where
  t0 := Elkies28.K28Z024.datum500.translatedRoot
  t1 := Elkies28.K28Z024.datum501.translatedRoot
  t2 := Elkies28.K28Z024.datum502.translatedRoot
  exponent := Elkies28.K28Z024.datum500.exponent
  root0 := Elkies28.K28Z024.datum500.root
  root1 := Elkies28.K28Z024.datum501.root
  root2 := Elkies28.K28Z024.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71917, by decide⟩ ⟨71918, by decide⟩ ⟨71919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145654) = [(71917, 2), (71918, 2), (71919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum500 (mem359 Elkies28.K28Z024.datum500 hm0) ⟨71917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum501 (mem359 Elkies28.K28Z024.datum501 hm1) ⟨71918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum502 (mem359 Elkies28.K28Z024.datum502 hm2) ⟨71919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145654

namespace Row145655
local instance : Fact (Nat.Prime 909911) := ⟨Elkies28.K28Z024.datum506.prime⟩
noncomputable def split : SplitData 909911 where
  t0 := Elkies28.K28Z024.datum506.translatedRoot
  t1 := Elkies28.K28Z024.datum507.translatedRoot
  t2 := Elkies28.K28Z024.datum508.translatedRoot
  exponent := Elkies28.K28Z024.datum506.exponent
  root0 := Elkies28.K28Z024.datum506.root
  root1 := Elkies28.K28Z024.datum507.root
  root2 := Elkies28.K28Z024.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71923, by decide⟩ ⟨71924, by decide⟩ ⟨71925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145655) = [(71923, 2), (71924, 2), (71925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum506 (mem359 Elkies28.K28Z024.datum506 hm0) ⟨71923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum507 (mem359 Elkies28.K28Z024.datum507 hm1) ⟨71924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum508 (mem359 Elkies28.K28Z024.datum508 hm2) ⟨71925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145655

namespace Row145656
local instance : Fact (Nat.Prime 909971) := ⟨Elkies28.K28Z024.datum510.prime⟩
noncomputable def split : SplitData 909971 where
  t0 := Elkies28.K28Z024.datum510.translatedRoot
  t1 := Elkies28.K28Z024.datum511.translatedRoot
  t2 := Elkies28.K28Z024.datum512.translatedRoot
  exponent := Elkies28.K28Z024.datum510.exponent
  root0 := Elkies28.K28Z024.datum510.root
  root1 := Elkies28.K28Z024.datum511.root
  root2 := Elkies28.K28Z024.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71927, by decide⟩ ⟨71928, by decide⟩ ⟨71929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145656) = [(71927, 2), (71928, 2), (71929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum510 (mem359 Elkies28.K28Z024.datum510 hm0) ⟨71927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum511 (mem359 Elkies28.K28Z024.datum511 hm1) ⟨71928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum512 (mem359 Elkies28.K28Z024.datum512 hm2) ⟨71929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145656

namespace Row145657
local instance : Fact (Nat.Prime 910031) := ⟨Elkies28.K28Z024.datum516.prime⟩
noncomputable def split : SplitData 910031 where
  t0 := Elkies28.K28Z024.datum516.translatedRoot
  t1 := Elkies28.K28Z024.datum517.translatedRoot
  t2 := Elkies28.K28Z024.datum518.translatedRoot
  exponent := Elkies28.K28Z024.datum516.exponent
  root0 := Elkies28.K28Z024.datum516.root
  root1 := Elkies28.K28Z024.datum517.root
  root2 := Elkies28.K28Z024.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71933, by decide⟩ ⟨71934, by decide⟩ ⟨71935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145657) = [(71933, 2), (71934, 2), (71935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum516 (mem359 Elkies28.K28Z024.datum516 hm0) ⟨71933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum517 (mem359 Elkies28.K28Z024.datum517 hm1) ⟨71934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum518 (mem359 Elkies28.K28Z024.datum518 hm2) ⟨71935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145657

namespace Row145658
local instance : Fact (Nat.Prime 910099) := ⟨Elkies28.K28Z024.datum520.prime⟩
noncomputable def split : SplitData 910099 where
  t0 := Elkies28.K28Z024.datum520.translatedRoot
  t1 := Elkies28.K28Z024.datum521.translatedRoot
  t2 := Elkies28.K28Z024.datum522.translatedRoot
  exponent := Elkies28.K28Z024.datum520.exponent
  root0 := Elkies28.K28Z024.datum520.root
  root1 := Elkies28.K28Z024.datum521.root
  root2 := Elkies28.K28Z024.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71937, by decide⟩ ⟨71938, by decide⟩ ⟨71939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145658) = [(71937, 2), (71938, 2), (71939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum520 (mem359 Elkies28.K28Z024.datum520 hm0) ⟨71937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum521 (mem359 Elkies28.K28Z024.datum521 hm1) ⟨71938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum522 (mem359 Elkies28.K28Z024.datum522 hm2) ⟨71939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145658

namespace Row145659
local instance : Fact (Nat.Prime 910177) := ⟨Elkies28.K28Z024.datum528.prime⟩
noncomputable def split : SplitData 910177 where
  t0 := Elkies28.K28Z024.datum528.translatedRoot
  t1 := Elkies28.K28Z024.datum529.translatedRoot
  t2 := Elkies28.K28Z024.datum530.translatedRoot
  exponent := Elkies28.K28Z024.datum528.exponent
  root0 := Elkies28.K28Z024.datum528.root
  root1 := Elkies28.K28Z024.datum529.root
  root2 := Elkies28.K28Z024.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71945, by decide⟩ ⟨71946, by decide⟩ ⟨71947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145659) = [(71945, 2), (71946, 2), (71947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum528 (mem359 Elkies28.K28Z024.datum528 hm0) ⟨71945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum529 (mem359 Elkies28.K28Z024.datum529 hm1) ⟨71946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum530 (mem359 Elkies28.K28Z024.datum530 hm2) ⟨71947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145659

namespace Row145660
local instance : Fact (Nat.Prime 910307) := ⟨Elkies28.K28Z024.datum536.prime⟩
noncomputable def split : SplitData 910307 where
  t0 := Elkies28.K28Z024.datum536.translatedRoot
  t1 := Elkies28.K28Z024.datum537.translatedRoot
  t2 := Elkies28.K28Z024.datum538.translatedRoot
  exponent := Elkies28.K28Z024.datum536.exponent
  root0 := Elkies28.K28Z024.datum536.root
  root1 := Elkies28.K28Z024.datum537.root
  root2 := Elkies28.K28Z024.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71953, by decide⟩ ⟨71954, by decide⟩ ⟨71955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145660) = [(71953, 2), (71954, 2), (71955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum536 (mem359 Elkies28.K28Z024.datum536 hm0) ⟨71953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum537 (mem359 Elkies28.K28Z024.datum537 hm1) ⟨71954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum538 (mem359 Elkies28.K28Z024.datum538 hm2) ⟨71955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145660

namespace Row145661
local instance : Fact (Nat.Prime 910451) := ⟨Elkies28.K28Z024.datum542.prime⟩
noncomputable def split : SplitData 910451 where
  t0 := Elkies28.K28Z024.datum542.translatedRoot
  t1 := Elkies28.K28Z024.datum543.translatedRoot
  t2 := Elkies28.K28Z024.datum544.translatedRoot
  exponent := Elkies28.K28Z024.datum542.exponent
  root0 := Elkies28.K28Z024.datum542.root
  root1 := Elkies28.K28Z024.datum543.root
  root2 := Elkies28.K28Z024.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71959, by decide⟩ ⟨71960, by decide⟩ ⟨71961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145661) = [(71959, 2), (71960, 2), (71961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum542 (mem359 Elkies28.K28Z024.datum542 hm0) ⟨71959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum543 (mem359 Elkies28.K28Z024.datum543 hm1) ⟨71960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum544 (mem359 Elkies28.K28Z024.datum544 hm2) ⟨71961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145661

namespace Row145662
local instance : Fact (Nat.Prime 910471) := ⟨Elkies28.K28Z024.datum545.prime⟩
noncomputable def split : SplitData 910471 where
  t0 := Elkies28.K28Z024.datum545.translatedRoot
  t1 := Elkies28.K28Z024.datum546.translatedRoot
  t2 := Elkies28.K28Z024.datum547.translatedRoot
  exponent := Elkies28.K28Z024.datum545.exponent
  root0 := Elkies28.K28Z024.datum545.root
  root1 := Elkies28.K28Z024.datum546.root
  root2 := Elkies28.K28Z024.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71962, by decide⟩ ⟨71963, by decide⟩ ⟨71964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145662) = [(71962, 2), (71963, 2), (71964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum545 (mem359 Elkies28.K28Z024.datum545 hm0) ⟨71962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum546 (mem359 Elkies28.K28Z024.datum546 hm1) ⟨71963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum547 (mem359 Elkies28.K28Z024.datum547 hm2) ⟨71964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145662

namespace Row145663
local instance : Fact (Nat.Prime 910631) := ⟨Elkies28.K28Z024.datum554.prime⟩
noncomputable def split : SplitData 910631 where
  t0 := Elkies28.K28Z024.datum554.translatedRoot
  t1 := Elkies28.K28Z024.datum555.translatedRoot
  t2 := Elkies28.K28Z024.datum556.translatedRoot
  exponent := Elkies28.K28Z024.datum554.exponent
  root0 := Elkies28.K28Z024.datum554.root
  root1 := Elkies28.K28Z024.datum555.root
  root2 := Elkies28.K28Z024.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71971, by decide⟩ ⟨71972, by decide⟩ ⟨71973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145663) = [(71971, 2), (71972, 2), (71973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum554 (mem359 Elkies28.K28Z024.datum554 hm0) ⟨71971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum555 (mem359 Elkies28.K28Z024.datum555 hm1) ⟨71972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum556 (mem359 Elkies28.K28Z024.datum556 hm2) ⟨71973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145663

namespace Row145664
local instance : Fact (Nat.Prime 910691) := ⟨Elkies28.K28Z024.datum558.prime⟩
noncomputable def split : SplitData 910691 where
  t0 := Elkies28.K28Z024.datum558.translatedRoot
  t1 := Elkies28.K28Z024.datum559.translatedRoot
  t2 := Elkies28.K28Z024.datum560.translatedRoot
  exponent := Elkies28.K28Z024.datum558.exponent
  root0 := Elkies28.K28Z024.datum558.root
  root1 := Elkies28.K28Z024.datum559.root
  root2 := Elkies28.K28Z024.datum560.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71975, by decide⟩ ⟨71976, by decide⟩ ⟨71977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145664) = [(71975, 2), (71976, 2), (71977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum558 (mem359 Elkies28.K28Z024.datum558 hm0) ⟨71975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum559 (mem359 Elkies28.K28Z024.datum559 hm1) ⟨71976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum560 (mem359 Elkies28.K28Z024.datum560 hm2) ⟨71977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145664

namespace Row145665
local instance : Fact (Nat.Prime 910747) := ⟨Elkies28.K28Z024.datum561.prime⟩
noncomputable def split : SplitData 910747 where
  t0 := Elkies28.K28Z024.datum561.translatedRoot
  t1 := Elkies28.K28Z024.datum562.translatedRoot
  t2 := Elkies28.K28Z024.datum563.translatedRoot
  exponent := Elkies28.K28Z024.datum561.exponent
  root0 := Elkies28.K28Z024.datum561.root
  root1 := Elkies28.K28Z024.datum562.root
  root2 := Elkies28.K28Z024.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71978, by decide⟩ ⟨71979, by decide⟩ ⟨71980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145665) = [(71978, 2), (71979, 2), (71980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum561 (mem359 Elkies28.K28Z024.datum561 hm0) ⟨71978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum562 (mem359 Elkies28.K28Z024.datum562 hm1) ⟨71979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum563 (mem359 Elkies28.K28Z024.datum563 hm2) ⟨71980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145665

namespace Row145666
local instance : Fact (Nat.Prime 910817) := ⟨Elkies28.K28Z024.datum568.prime⟩
noncomputable def split : SplitData 910817 where
  t0 := Elkies28.K28Z024.datum568.translatedRoot
  t1 := Elkies28.K28Z024.datum569.translatedRoot
  t2 := Elkies28.K28Z024.datum570.translatedRoot
  exponent := Elkies28.K28Z024.datum568.exponent
  root0 := Elkies28.K28Z024.datum568.root
  root1 := Elkies28.K28Z024.datum569.root
  root2 := Elkies28.K28Z024.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71985, by decide⟩ ⟨71986, by decide⟩ ⟨71987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145666) = [(71985, 2), (71986, 2), (71987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum568 (mem359 Elkies28.K28Z024.datum568 hm0) ⟨71985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum569 (mem359 Elkies28.K28Z024.datum569 hm1) ⟨71986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum570 (mem359 Elkies28.K28Z024.datum570 hm2) ⟨71987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145666

namespace Row145667
local instance : Fact (Nat.Prime 910939) := ⟨Elkies28.K28Z024.datum574.prime⟩
noncomputable def split : SplitData 910939 where
  t0 := Elkies28.K28Z024.datum574.translatedRoot
  t1 := Elkies28.K28Z024.datum575.translatedRoot
  t2 := Elkies28.K28Z024.datum576.translatedRoot
  exponent := Elkies28.K28Z024.datum574.exponent
  root0 := Elkies28.K28Z024.datum574.root
  root1 := Elkies28.K28Z024.datum575.root
  root2 := Elkies28.K28Z024.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71991, by decide⟩ ⟨71992, by decide⟩ ⟨71993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145667) = [(71991, 2), (71992, 2), (71993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum574 (mem359 Elkies28.K28Z024.datum574 hm0) ⟨71991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum575 (mem359 Elkies28.K28Z024.datum575 hm1) ⟨71992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum576 (mem359 Elkies28.K28Z024.datum576 hm2) ⟨71993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145667

namespace Row145668
local instance : Fact (Nat.Prime 911023) := ⟨Elkies28.K28Z024.datum580.prime⟩
noncomputable def split : SplitData 911023 where
  t0 := Elkies28.K28Z024.datum580.translatedRoot
  t1 := Elkies28.K28Z024.datum581.translatedRoot
  t2 := Elkies28.K28Z024.datum582.translatedRoot
  exponent := Elkies28.K28Z024.datum580.exponent
  root0 := Elkies28.K28Z024.datum580.root
  root1 := Elkies28.K28Z024.datum581.root
  root2 := Elkies28.K28Z024.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71997, by decide⟩ ⟨71998, by decide⟩ ⟨71999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145668) = [(71997, 2), (71998, 2), (71999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum580 (mem359 Elkies28.K28Z024.datum580 hm0) ⟨71997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum581 (mem359 Elkies28.K28Z024.datum581 hm1) ⟨71998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum582 (mem359 Elkies28.K28Z024.datum582 hm2) ⟨71999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145668

namespace Row145669
local instance : Fact (Nat.Prime 911033) := ⟨Elkies28.K28Z024.datum583.prime⟩
noncomputable def split : SplitData 911033 where
  t0 := Elkies28.K28Z024.datum583.translatedRoot
  t1 := Elkies28.K28Z024.datum584.translatedRoot
  t2 := Elkies28.K28Z024.datum585.translatedRoot
  exponent := Elkies28.K28Z024.datum583.exponent
  root0 := Elkies28.K28Z024.datum583.root
  root1 := Elkies28.K28Z024.datum584.root
  root2 := Elkies28.K28Z024.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72000, by decide⟩ ⟨72001, by decide⟩ ⟨72002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145669) = [(72000, 2), (72001, 2), (72002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum583 (mem360 Elkies28.K28Z024.datum583 hm0) ⟨72000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum584 (mem360 Elkies28.K28Z024.datum584 hm1) ⟨72001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum585 (mem360 Elkies28.K28Z024.datum585 hm2) ⟨72002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145669

namespace Row145670
local instance : Fact (Nat.Prime 911101) := ⟨Elkies28.K28Z024.datum590.prime⟩
noncomputable def split : SplitData 911101 where
  t0 := Elkies28.K28Z024.datum590.translatedRoot
  t1 := Elkies28.K28Z024.datum591.translatedRoot
  t2 := Elkies28.K28Z024.datum592.translatedRoot
  exponent := Elkies28.K28Z024.datum590.exponent
  root0 := Elkies28.K28Z024.datum590.root
  root1 := Elkies28.K28Z024.datum591.root
  root2 := Elkies28.K28Z024.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72007, by decide⟩ ⟨72008, by decide⟩ ⟨72009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145670) = [(72007, 2), (72008, 2), (72009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum590 (mem360 Elkies28.K28Z024.datum590 hm0) ⟨72007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum591 (mem360 Elkies28.K28Z024.datum591 hm1) ⟨72008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum592 (mem360 Elkies28.K28Z024.datum592 hm2) ⟨72009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145670

namespace Row145671
local instance : Fact (Nat.Prime 911159) := ⟨Elkies28.K28Z024.datum596.prime⟩
noncomputable def split : SplitData 911159 where
  t0 := Elkies28.K28Z024.datum596.translatedRoot
  t1 := Elkies28.K28Z024.datum597.translatedRoot
  t2 := Elkies28.K28Z024.datum598.translatedRoot
  exponent := Elkies28.K28Z024.datum596.exponent
  root0 := Elkies28.K28Z024.datum596.root
  root1 := Elkies28.K28Z024.datum597.root
  root2 := Elkies28.K28Z024.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72013, by decide⟩ ⟨72014, by decide⟩ ⟨72015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145671) = [(72013, 2), (72014, 2), (72015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum596 (mem360 Elkies28.K28Z024.datum596 hm0) ⟨72013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum597 (mem360 Elkies28.K28Z024.datum597 hm1) ⟨72014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum598 (mem360 Elkies28.K28Z024.datum598 hm2) ⟨72015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145671

namespace Row145672
local instance : Fact (Nat.Prime 911171) := ⟨Elkies28.K28Z024.datum600.prime⟩
noncomputable def split : SplitData 911171 where
  t0 := Elkies28.K28Z024.datum600.translatedRoot
  t1 := Elkies28.K28Z024.datum601.translatedRoot
  t2 := Elkies28.K28Z024.datum602.translatedRoot
  exponent := Elkies28.K28Z024.datum600.exponent
  root0 := Elkies28.K28Z024.datum600.root
  root1 := Elkies28.K28Z024.datum601.root
  root2 := Elkies28.K28Z024.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72017, by decide⟩ ⟨72018, by decide⟩ ⟨72019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145672) = [(72017, 2), (72018, 2), (72019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum600 (mem360 Elkies28.K28Z024.datum600 hm0) ⟨72017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum601 (mem360 Elkies28.K28Z024.datum601 hm1) ⟨72018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum602 (mem360 Elkies28.K28Z024.datum602 hm2) ⟨72019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145672

namespace Row145673
local instance : Fact (Nat.Prime 911173) := ⟨Elkies28.K28Z024.datum603.prime⟩
noncomputable def split : SplitData 911173 where
  t0 := Elkies28.K28Z024.datum603.translatedRoot
  t1 := Elkies28.K28Z024.datum604.translatedRoot
  t2 := Elkies28.K28Z024.datum605.translatedRoot
  exponent := Elkies28.K28Z024.datum603.exponent
  root0 := Elkies28.K28Z024.datum603.root
  root1 := Elkies28.K28Z024.datum604.root
  root2 := Elkies28.K28Z024.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72020, by decide⟩ ⟨72021, by decide⟩ ⟨72022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145673) = [(72020, 2), (72021, 2), (72022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum603 (mem360 Elkies28.K28Z024.datum603 hm0) ⟨72020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum604 (mem360 Elkies28.K28Z024.datum604 hm1) ⟨72021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum605 (mem360 Elkies28.K28Z024.datum605 hm2) ⟨72022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145673

namespace Row145674
local instance : Fact (Nat.Prime 911227) := ⟨Elkies28.K28Z024.datum607.prime⟩
noncomputable def split : SplitData 911227 where
  t0 := Elkies28.K28Z024.datum607.translatedRoot
  t1 := Elkies28.K28Z024.datum608.translatedRoot
  t2 := Elkies28.K28Z024.datum609.translatedRoot
  exponent := Elkies28.K28Z024.datum607.exponent
  root0 := Elkies28.K28Z024.datum607.root
  root1 := Elkies28.K28Z024.datum608.root
  root2 := Elkies28.K28Z024.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72024, by decide⟩ ⟨72025, by decide⟩ ⟨72026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145674) = [(72024, 2), (72025, 2), (72026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum607 (mem360 Elkies28.K28Z024.datum607 hm0) ⟨72024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum608 (mem360 Elkies28.K28Z024.datum608 hm1) ⟨72025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum609 (mem360 Elkies28.K28Z024.datum609 hm2) ⟨72026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145674

namespace Row145675
local instance : Fact (Nat.Prime 911311) := ⟨Elkies28.K28Z024.datum616.prime⟩
noncomputable def split : SplitData 911311 where
  t0 := Elkies28.K28Z024.datum616.translatedRoot
  t1 := Elkies28.K28Z024.datum617.translatedRoot
  t2 := Elkies28.K28Z024.datum618.translatedRoot
  exponent := Elkies28.K28Z024.datum616.exponent
  root0 := Elkies28.K28Z024.datum616.root
  root1 := Elkies28.K28Z024.datum617.root
  root2 := Elkies28.K28Z024.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72033, by decide⟩ ⟨72034, by decide⟩ ⟨72035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145675) = [(72033, 2), (72034, 2), (72035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum616 (mem360 Elkies28.K28Z024.datum616 hm0) ⟨72033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum617 (mem360 Elkies28.K28Z024.datum617 hm1) ⟨72034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum618 (mem360 Elkies28.K28Z024.datum618 hm2) ⟨72035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145675

namespace Row145676
local instance : Fact (Nat.Prime 911341) := ⟨Elkies28.K28Z024.datum621.prime⟩
noncomputable def split : SplitData 911341 where
  t0 := Elkies28.K28Z024.datum621.translatedRoot
  t1 := Elkies28.K28Z024.datum622.translatedRoot
  t2 := Elkies28.K28Z024.datum623.translatedRoot
  exponent := Elkies28.K28Z024.datum621.exponent
  root0 := Elkies28.K28Z024.datum621.root
  root1 := Elkies28.K28Z024.datum622.root
  root2 := Elkies28.K28Z024.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72038, by decide⟩ ⟨72039, by decide⟩ ⟨72040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145676) = [(72038, 2), (72039, 2), (72040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum621 (mem360 Elkies28.K28Z024.datum621 hm0) ⟨72038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum622 (mem360 Elkies28.K28Z024.datum622 hm1) ⟨72039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum623 (mem360 Elkies28.K28Z024.datum623 hm2) ⟨72040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145676

namespace Row145677
local instance : Fact (Nat.Prime 911413) := ⟨Elkies28.K28Z024.datum625.prime⟩
noncomputable def split : SplitData 911413 where
  t0 := Elkies28.K28Z024.datum625.translatedRoot
  t1 := Elkies28.K28Z024.datum626.translatedRoot
  t2 := Elkies28.K28Z024.datum627.translatedRoot
  exponent := Elkies28.K28Z024.datum625.exponent
  root0 := Elkies28.K28Z024.datum625.root
  root1 := Elkies28.K28Z024.datum626.root
  root2 := Elkies28.K28Z024.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72042, by decide⟩ ⟨72043, by decide⟩ ⟨72044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145677) = [(72042, 2), (72043, 2), (72044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum625 (mem360 Elkies28.K28Z024.datum625 hm0) ⟨72042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum626 (mem360 Elkies28.K28Z024.datum626 hm1) ⟨72043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum627 (mem360 Elkies28.K28Z024.datum627 hm2) ⟨72044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145677

namespace Row145678
local instance : Fact (Nat.Prime 911549) := ⟨Elkies28.K28Z024.datum630.prime⟩
noncomputable def split : SplitData 911549 where
  t0 := Elkies28.K28Z024.datum630.translatedRoot
  t1 := Elkies28.K28Z024.datum631.translatedRoot
  t2 := Elkies28.K28Z024.datum632.translatedRoot
  exponent := Elkies28.K28Z024.datum630.exponent
  root0 := Elkies28.K28Z024.datum630.root
  root1 := Elkies28.K28Z024.datum631.root
  root2 := Elkies28.K28Z024.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72047, by decide⟩ ⟨72048, by decide⟩ ⟨72049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145678) = [(72047, 2), (72048, 2), (72049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum630 (mem360 Elkies28.K28Z024.datum630 hm0) ⟨72047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum631 (mem360 Elkies28.K28Z024.datum631 hm1) ⟨72048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum632 (mem360 Elkies28.K28Z024.datum632 hm2) ⟨72049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145678

namespace Row145679
local instance : Fact (Nat.Prime 911683) := ⟨Elkies28.K28Z024.datum636.prime⟩
noncomputable def split : SplitData 911683 where
  t0 := Elkies28.K28Z024.datum636.translatedRoot
  t1 := Elkies28.K28Z024.datum637.translatedRoot
  t2 := Elkies28.K28Z024.datum638.translatedRoot
  exponent := Elkies28.K28Z024.datum636.exponent
  root0 := Elkies28.K28Z024.datum636.root
  root1 := Elkies28.K28Z024.datum637.root
  root2 := Elkies28.K28Z024.datum638.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72053, by decide⟩ ⟨72054, by decide⟩ ⟨72055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145679) = [(72053, 2), (72054, 2), (72055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum636 (mem360 Elkies28.K28Z024.datum636 hm0) ⟨72053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum637 (mem360 Elkies28.K28Z024.datum637 hm1) ⟨72054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum638 (mem360 Elkies28.K28Z024.datum638 hm2) ⟨72055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145679

namespace Row145680
local instance : Fact (Nat.Prime 912031) := ⟨Elkies28.K28Z024.datum652.prime⟩
noncomputable def split : SplitData 912031 where
  t0 := Elkies28.K28Z024.datum652.translatedRoot
  t1 := Elkies28.K28Z024.datum653.translatedRoot
  t2 := Elkies28.K28Z024.datum654.translatedRoot
  exponent := Elkies28.K28Z024.datum652.exponent
  root0 := Elkies28.K28Z024.datum652.root
  root1 := Elkies28.K28Z024.datum653.root
  root2 := Elkies28.K28Z024.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72069, by decide⟩ ⟨72070, by decide⟩ ⟨72071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145680) = [(72069, 2), (72070, 2), (72071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum652 (mem360 Elkies28.K28Z024.datum652 hm0) ⟨72069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum653 (mem360 Elkies28.K28Z024.datum653 hm1) ⟨72070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum654 (mem360 Elkies28.K28Z024.datum654 hm2) ⟨72071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145680

namespace Row145681
local instance : Fact (Nat.Prime 912047) := ⟨Elkies28.K28Z024.datum655.prime⟩
noncomputable def split : SplitData 912047 where
  t0 := Elkies28.K28Z024.datum655.translatedRoot
  t1 := Elkies28.K28Z024.datum656.translatedRoot
  t2 := Elkies28.K28Z024.datum657.translatedRoot
  exponent := Elkies28.K28Z024.datum655.exponent
  root0 := Elkies28.K28Z024.datum655.root
  root1 := Elkies28.K28Z024.datum656.root
  root2 := Elkies28.K28Z024.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72072, by decide⟩ ⟨72073, by decide⟩ ⟨72074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145681) = [(72072, 2), (72073, 2), (72074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum655 (mem360 Elkies28.K28Z024.datum655 hm0) ⟨72072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum656 (mem360 Elkies28.K28Z024.datum656 hm1) ⟨72073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum657 (mem360 Elkies28.K28Z024.datum657 hm2) ⟨72074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145681

namespace Row145682
local instance : Fact (Nat.Prime 912053) := ⟨Elkies28.K28Z024.datum659.prime⟩
noncomputable def split : SplitData 912053 where
  t0 := Elkies28.K28Z024.datum659.translatedRoot
  t1 := Elkies28.K28Z024.datum660.translatedRoot
  t2 := Elkies28.K28Z024.datum661.translatedRoot
  exponent := Elkies28.K28Z024.datum659.exponent
  root0 := Elkies28.K28Z024.datum659.root
  root1 := Elkies28.K28Z024.datum660.root
  root2 := Elkies28.K28Z024.datum661.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72076, by decide⟩ ⟨72077, by decide⟩ ⟨72078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145682) = [(72076, 2), (72077, 2), (72078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum659 (mem360 Elkies28.K28Z024.datum659 hm0) ⟨72076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum660 (mem360 Elkies28.K28Z024.datum660 hm1) ⟨72077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum661 (mem360 Elkies28.K28Z024.datum661 hm2) ⟨72078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145682

namespace Row145683
local instance : Fact (Nat.Prime 912089) := ⟨Elkies28.K28Z024.datum664.prime⟩
noncomputable def split : SplitData 912089 where
  t0 := Elkies28.K28Z024.datum664.translatedRoot
  t1 := Elkies28.K28Z024.datum665.translatedRoot
  t2 := Elkies28.K28Z024.datum666.translatedRoot
  exponent := Elkies28.K28Z024.datum664.exponent
  root0 := Elkies28.K28Z024.datum664.root
  root1 := Elkies28.K28Z024.datum665.root
  root2 := Elkies28.K28Z024.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72081, by decide⟩ ⟨72082, by decide⟩ ⟨72083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145683) = [(72081, 2), (72082, 2), (72083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum664 (mem360 Elkies28.K28Z024.datum664 hm0) ⟨72081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum665 (mem360 Elkies28.K28Z024.datum665 hm1) ⟨72082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum666 (mem360 Elkies28.K28Z024.datum666 hm2) ⟨72083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145683

namespace Row145684
local instance : Fact (Nat.Prime 912173) := ⟨Elkies28.K28Z024.datum668.prime⟩
noncomputable def split : SplitData 912173 where
  t0 := Elkies28.K28Z024.datum668.translatedRoot
  t1 := Elkies28.K28Z024.datum669.translatedRoot
  t2 := Elkies28.K28Z024.datum670.translatedRoot
  exponent := Elkies28.K28Z024.datum668.exponent
  root0 := Elkies28.K28Z024.datum668.root
  root1 := Elkies28.K28Z024.datum669.root
  root2 := Elkies28.K28Z024.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72085, by decide⟩ ⟨72086, by decide⟩ ⟨72087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145684) = [(72085, 2), (72086, 2), (72087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum668 (mem360 Elkies28.K28Z024.datum668 hm0) ⟨72085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum669 (mem360 Elkies28.K28Z024.datum669 hm1) ⟨72086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum670 (mem360 Elkies28.K28Z024.datum670 hm2) ⟨72087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145684

namespace Row145685
local instance : Fact (Nat.Prime 912239) := ⟨Elkies28.K28Z024.datum674.prime⟩
noncomputable def split : SplitData 912239 where
  t0 := Elkies28.K28Z024.datum674.translatedRoot
  t1 := Elkies28.K28Z024.datum675.translatedRoot
  t2 := Elkies28.K28Z024.datum676.translatedRoot
  exponent := Elkies28.K28Z024.datum674.exponent
  root0 := Elkies28.K28Z024.datum674.root
  root1 := Elkies28.K28Z024.datum675.root
  root2 := Elkies28.K28Z024.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72091, by decide⟩ ⟨72092, by decide⟩ ⟨72093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145685) = [(72091, 2), (72092, 2), (72093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum674 (mem360 Elkies28.K28Z024.datum674 hm0) ⟨72091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum675 (mem360 Elkies28.K28Z024.datum675 hm1) ⟨72092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum676 (mem360 Elkies28.K28Z024.datum676 hm2) ⟨72093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145685

namespace Row145686
local instance : Fact (Nat.Prime 912337) := ⟨Elkies28.K28Z024.datum678.prime⟩
noncomputable def split : SplitData 912337 where
  t0 := Elkies28.K28Z024.datum678.translatedRoot
  t1 := Elkies28.K28Z024.datum679.translatedRoot
  t2 := Elkies28.K28Z024.datum680.translatedRoot
  exponent := Elkies28.K28Z024.datum678.exponent
  root0 := Elkies28.K28Z024.datum678.root
  root1 := Elkies28.K28Z024.datum679.root
  root2 := Elkies28.K28Z024.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72095, by decide⟩ ⟨72096, by decide⟩ ⟨72097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145686) = [(72095, 2), (72096, 2), (72097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum678 (mem360 Elkies28.K28Z024.datum678 hm0) ⟨72095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum679 (mem360 Elkies28.K28Z024.datum679 hm1) ⟨72096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum680 (mem360 Elkies28.K28Z024.datum680 hm2) ⟨72097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145686

namespace Row145687
local instance : Fact (Nat.Prime 912391) := ⟨Elkies28.K28Z024.datum682.prime⟩
noncomputable def split : SplitData 912391 where
  t0 := Elkies28.K28Z024.datum682.translatedRoot
  t1 := Elkies28.K28Z024.datum683.translatedRoot
  t2 := Elkies28.K28Z024.datum684.translatedRoot
  exponent := Elkies28.K28Z024.datum682.exponent
  root0 := Elkies28.K28Z024.datum682.root
  root1 := Elkies28.K28Z024.datum683.root
  root2 := Elkies28.K28Z024.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72099, by decide⟩ ⟨72100, by decide⟩ ⟨72101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145687) = [(72099, 2), (72100, 2), (72101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum682 (mem360 Elkies28.K28Z024.datum682 hm0) ⟨72099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum683 (mem360 Elkies28.K28Z024.datum683 hm1) ⟨72100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum684 (mem360 Elkies28.K28Z024.datum684 hm2) ⟨72101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145687

namespace Row145688
local instance : Fact (Nat.Prime 912451) := ⟨Elkies28.K28Z024.datum687.prime⟩
noncomputable def split : SplitData 912451 where
  t0 := Elkies28.K28Z024.datum687.translatedRoot
  t1 := Elkies28.K28Z024.datum688.translatedRoot
  t2 := Elkies28.K28Z024.datum689.translatedRoot
  exponent := Elkies28.K28Z024.datum687.exponent
  root0 := Elkies28.K28Z024.datum687.root
  root1 := Elkies28.K28Z024.datum688.root
  root2 := Elkies28.K28Z024.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72104, by decide⟩ ⟨72105, by decide⟩ ⟨72106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145688) = [(72104, 2), (72105, 2), (72106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum687 (mem360 Elkies28.K28Z024.datum687 hm0) ⟨72104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum688 (mem360 Elkies28.K28Z024.datum688 hm1) ⟨72105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum689 (mem360 Elkies28.K28Z024.datum689 hm2) ⟨72106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145688

namespace Row145689
local instance : Fact (Nat.Prime 912497) := ⟨Elkies28.K28Z024.datum693.prime⟩
noncomputable def split : SplitData 912497 where
  t0 := Elkies28.K28Z024.datum693.translatedRoot
  t1 := Elkies28.K28Z024.datum694.translatedRoot
  t2 := Elkies28.K28Z024.datum695.translatedRoot
  exponent := Elkies28.K28Z024.datum693.exponent
  root0 := Elkies28.K28Z024.datum693.root
  root1 := Elkies28.K28Z024.datum694.root
  root2 := Elkies28.K28Z024.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72110, by decide⟩ ⟨72111, by decide⟩ ⟨72112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145689) = [(72110, 2), (72111, 2), (72112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum693 (mem360 Elkies28.K28Z024.datum693 hm0) ⟨72110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum694 (mem360 Elkies28.K28Z024.datum694 hm1) ⟨72111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum695 (mem360 Elkies28.K28Z024.datum695 hm2) ⟨72112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145689

namespace Row145690
local instance : Fact (Nat.Prime 912511) := ⟨Elkies28.K28Z024.datum696.prime⟩
noncomputable def split : SplitData 912511 where
  t0 := Elkies28.K28Z024.datum696.translatedRoot
  t1 := Elkies28.K28Z024.datum697.translatedRoot
  t2 := Elkies28.K28Z024.datum698.translatedRoot
  exponent := Elkies28.K28Z024.datum696.exponent
  root0 := Elkies28.K28Z024.datum696.root
  root1 := Elkies28.K28Z024.datum697.root
  root2 := Elkies28.K28Z024.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72113, by decide⟩ ⟨72114, by decide⟩ ⟨72115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145690) = [(72113, 2), (72114, 2), (72115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum696 (mem360 Elkies28.K28Z024.datum696 hm0) ⟨72113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum697 (mem360 Elkies28.K28Z024.datum697 hm1) ⟨72114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum698 (mem360 Elkies28.K28Z024.datum698 hm2) ⟨72115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145690

namespace Row145691
local instance : Fact (Nat.Prime 912853) := ⟨Elkies28.K28Z024.datum708.prime⟩
noncomputable def split : SplitData 912853 where
  t0 := Elkies28.K28Z024.datum708.translatedRoot
  t1 := Elkies28.K28Z024.datum709.translatedRoot
  t2 := Elkies28.K28Z024.datum710.translatedRoot
  exponent := Elkies28.K28Z024.datum708.exponent
  root0 := Elkies28.K28Z024.datum708.root
  root1 := Elkies28.K28Z024.datum709.root
  root2 := Elkies28.K28Z024.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72125, by decide⟩ ⟨72126, by decide⟩ ⟨72127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145691) = [(72125, 2), (72126, 2), (72127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum708 (mem360 Elkies28.K28Z024.datum708 hm0) ⟨72125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum709 (mem360 Elkies28.K28Z024.datum709 hm1) ⟨72126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum710 (mem360 Elkies28.K28Z024.datum710 hm2) ⟨72127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145691

namespace Row145692
local instance : Fact (Nat.Prime 912911) := ⟨Elkies28.K28Z024.datum712.prime⟩
noncomputable def split : SplitData 912911 where
  t0 := Elkies28.K28Z024.datum712.translatedRoot
  t1 := Elkies28.K28Z024.datum713.translatedRoot
  t2 := Elkies28.K28Z024.datum714.translatedRoot
  exponent := Elkies28.K28Z024.datum712.exponent
  root0 := Elkies28.K28Z024.datum712.root
  root1 := Elkies28.K28Z024.datum713.root
  root2 := Elkies28.K28Z024.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72129, by decide⟩ ⟨72130, by decide⟩ ⟨72131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145692) = [(72129, 2), (72130, 2), (72131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum712 (mem360 Elkies28.K28Z024.datum712 hm0) ⟨72129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum713 (mem360 Elkies28.K28Z024.datum713 hm1) ⟨72130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum714 (mem360 Elkies28.K28Z024.datum714 hm2) ⟨72131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145692

namespace Row145693
local instance : Fact (Nat.Prime 912973) := ⟨Elkies28.K28Z024.datum720.prime⟩
noncomputable def split : SplitData 912973 where
  t0 := Elkies28.K28Z024.datum720.translatedRoot
  t1 := Elkies28.K28Z024.datum721.translatedRoot
  t2 := Elkies28.K28Z024.datum722.translatedRoot
  exponent := Elkies28.K28Z024.datum720.exponent
  root0 := Elkies28.K28Z024.datum720.root
  root1 := Elkies28.K28Z024.datum721.root
  root2 := Elkies28.K28Z024.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72137, by decide⟩ ⟨72138, by decide⟩ ⟨72139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145693) = [(72137, 2), (72138, 2), (72139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum720 (mem360 Elkies28.K28Z024.datum720 hm0) ⟨72137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum721 (mem360 Elkies28.K28Z024.datum721 hm1) ⟨72138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum722 (mem360 Elkies28.K28Z024.datum722 hm2) ⟨72139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145693

namespace Row145694
local instance : Fact (Nat.Prime 912979) := ⟨Elkies28.K28Z024.datum723.prime⟩
noncomputable def split : SplitData 912979 where
  t0 := Elkies28.K28Z024.datum723.translatedRoot
  t1 := Elkies28.K28Z024.datum724.translatedRoot
  t2 := Elkies28.K28Z024.datum725.translatedRoot
  exponent := Elkies28.K28Z024.datum723.exponent
  root0 := Elkies28.K28Z024.datum723.root
  root1 := Elkies28.K28Z024.datum724.root
  root2 := Elkies28.K28Z024.datum725.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72140, by decide⟩ ⟨72141, by decide⟩ ⟨72142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145694) = [(72140, 2), (72141, 2), (72142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum723 (mem360 Elkies28.K28Z024.datum723 hm0) ⟨72140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum724 (mem360 Elkies28.K28Z024.datum724 hm1) ⟨72141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum725 (mem360 Elkies28.K28Z024.datum725 hm2) ⟨72142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145694

namespace Row145695
local instance : Fact (Nat.Prime 913177) := ⟨Elkies28.K28Z024.datum733.prime⟩
noncomputable def split : SplitData 913177 where
  t0 := Elkies28.K28Z024.datum733.translatedRoot
  t1 := Elkies28.K28Z024.datum734.translatedRoot
  t2 := Elkies28.K28Z024.datum735.translatedRoot
  exponent := Elkies28.K28Z024.datum733.exponent
  root0 := Elkies28.K28Z024.datum733.root
  root1 := Elkies28.K28Z024.datum734.root
  root2 := Elkies28.K28Z024.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72150, by decide⟩ ⟨72151, by decide⟩ ⟨72152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145695) = [(72150, 2), (72151, 2), (72152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum733 (mem360 Elkies28.K28Z024.datum733 hm0) ⟨72150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum734 (mem360 Elkies28.K28Z024.datum734 hm1) ⟨72151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum735 (mem360 Elkies28.K28Z024.datum735 hm2) ⟨72152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145695

namespace Row145696
local instance : Fact (Nat.Prime 913183) := ⟨Elkies28.K28Z024.datum736.prime⟩
noncomputable def split : SplitData 913183 where
  t0 := Elkies28.K28Z024.datum736.translatedRoot
  t1 := Elkies28.K28Z024.datum737.translatedRoot
  t2 := Elkies28.K28Z024.datum738.translatedRoot
  exponent := Elkies28.K28Z024.datum736.exponent
  root0 := Elkies28.K28Z024.datum736.root
  root1 := Elkies28.K28Z024.datum737.root
  root2 := Elkies28.K28Z024.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72153, by decide⟩ ⟨72154, by decide⟩ ⟨72155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145696) = [(72153, 2), (72154, 2), (72155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum736 (mem360 Elkies28.K28Z024.datum736 hm0) ⟨72153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum737 (mem360 Elkies28.K28Z024.datum737 hm1) ⟨72154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum738 (mem360 Elkies28.K28Z024.datum738 hm2) ⟨72155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145696

namespace Row145697
local instance : Fact (Nat.Prime 913417) := ⟨Elkies28.K28Z024.datum745.prime⟩
noncomputable def split : SplitData 913417 where
  t0 := Elkies28.K28Z024.datum745.translatedRoot
  t1 := Elkies28.K28Z024.datum746.translatedRoot
  t2 := Elkies28.K28Z024.datum747.translatedRoot
  exponent := Elkies28.K28Z024.datum745.exponent
  root0 := Elkies28.K28Z024.datum745.root
  root1 := Elkies28.K28Z024.datum746.root
  root2 := Elkies28.K28Z024.datum747.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72162, by decide⟩ ⟨72163, by decide⟩ ⟨72164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145697) = [(72162, 2), (72163, 2), (72164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum745 (mem360 Elkies28.K28Z024.datum745 hm0) ⟨72162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum746 (mem360 Elkies28.K28Z024.datum746 hm1) ⟨72163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum747 (mem360 Elkies28.K28Z024.datum747 hm2) ⟨72164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145697

namespace Row145698
local instance : Fact (Nat.Prime 913573) := ⟨Elkies28.K28Z024.datum756.prime⟩
noncomputable def split : SplitData 913573 where
  t0 := Elkies28.K28Z024.datum756.translatedRoot
  t1 := Elkies28.K28Z024.datum757.translatedRoot
  t2 := Elkies28.K28Z024.datum758.translatedRoot
  exponent := Elkies28.K28Z024.datum756.exponent
  root0 := Elkies28.K28Z024.datum756.root
  root1 := Elkies28.K28Z024.datum757.root
  root2 := Elkies28.K28Z024.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72173, by decide⟩ ⟨72174, by decide⟩ ⟨72175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145698) = [(72173, 2), (72174, 2), (72175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum756 (mem360 Elkies28.K28Z024.datum756 hm0) ⟨72173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum757 (mem360 Elkies28.K28Z024.datum757 hm1) ⟨72174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum758 (mem360 Elkies28.K28Z024.datum758 hm2) ⟨72175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145698

namespace Row145699
local instance : Fact (Nat.Prime 913723) := ⟨Elkies28.K28Z024.datum764.prime⟩
noncomputable def split : SplitData 913723 where
  t0 := Elkies28.K28Z024.datum764.translatedRoot
  t1 := Elkies28.K28Z024.datum765.translatedRoot
  t2 := Elkies28.K28Z024.datum766.translatedRoot
  exponent := Elkies28.K28Z024.datum764.exponent
  root0 := Elkies28.K28Z024.datum764.root
  root1 := Elkies28.K28Z024.datum765.root
  root2 := Elkies28.K28Z024.datum766.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72181, by decide⟩ ⟨72182, by decide⟩ ⟨72183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145699) = [(72181, 2), (72182, 2), (72183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum764 (mem360 Elkies28.K28Z024.datum764 hm0) ⟨72181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum765 (mem360 Elkies28.K28Z024.datum765 hm1) ⟨72182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum766 (mem360 Elkies28.K28Z024.datum766 hm2) ⟨72183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145699

namespace Row145700
local instance : Fact (Nat.Prime 913739) := ⟨Elkies28.K28Z024.datum767.prime⟩
noncomputable def split : SplitData 913739 where
  t0 := Elkies28.K28Z024.datum767.translatedRoot
  t1 := Elkies28.K28Z024.datum768.translatedRoot
  t2 := Elkies28.K28Z024.datum769.translatedRoot
  exponent := Elkies28.K28Z024.datum767.exponent
  root0 := Elkies28.K28Z024.datum767.root
  root1 := Elkies28.K28Z024.datum768.root
  root2 := Elkies28.K28Z024.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72184, by decide⟩ ⟨72185, by decide⟩ ⟨72186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145700) = [(72184, 2), (72185, 2), (72186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum767 (mem360 Elkies28.K28Z024.datum767 hm0) ⟨72184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum768 (mem360 Elkies28.K28Z024.datum768 hm1) ⟨72185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum769 (mem360 Elkies28.K28Z024.datum769 hm2) ⟨72186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145700

namespace Row145701
local instance : Fact (Nat.Prime 913811) := ⟨Elkies28.K28Z024.datum772.prime⟩
noncomputable def split : SplitData 913811 where
  t0 := Elkies28.K28Z024.datum772.translatedRoot
  t1 := Elkies28.K28Z024.datum773.translatedRoot
  t2 := Elkies28.K28Z024.datum774.translatedRoot
  exponent := Elkies28.K28Z024.datum772.exponent
  root0 := Elkies28.K28Z024.datum772.root
  root1 := Elkies28.K28Z024.datum773.root
  root2 := Elkies28.K28Z024.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72189, by decide⟩ ⟨72190, by decide⟩ ⟨72191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145701) = [(72189, 2), (72190, 2), (72191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum772 (mem360 Elkies28.K28Z024.datum772 hm0) ⟨72189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum773 (mem360 Elkies28.K28Z024.datum773 hm1) ⟨72190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum774 (mem360 Elkies28.K28Z024.datum774 hm2) ⟨72191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145701

namespace Row145702
local instance : Fact (Nat.Prime 914021) := ⟨Elkies28.K28Z024.datum782.prime⟩
noncomputable def split : SplitData 914021 where
  t0 := Elkies28.K28Z024.datum782.translatedRoot
  t1 := Elkies28.K28Z024.datum783.translatedRoot
  t2 := Elkies28.K28Z024.datum784.translatedRoot
  exponent := Elkies28.K28Z024.datum782.exponent
  root0 := Elkies28.K28Z024.datum782.root
  root1 := Elkies28.K28Z024.datum783.root
  root2 := Elkies28.K28Z024.datum784.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72199, by decide⟩ ⟨72200, by decide⟩ ⟨72201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145702) = [(72199, 2), (72200, 2), (72201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ Elkies28.K28C360.rawData := by simp [Elkies28.K28C360.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum782 (mem360 Elkies28.K28Z024.datum782 hm0) ⟨72199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum783 (mem361 Elkies28.K28Z024.datum783 hm1) ⟨72200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum784 (mem361 Elkies28.K28Z024.datum784 hm2) ⟨72201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145702

namespace Row145703
local instance : Fact (Nat.Prime 914027) := ⟨Elkies28.K28Z024.datum785.prime⟩
noncomputable def split : SplitData 914027 where
  t0 := Elkies28.K28Z024.datum785.translatedRoot
  t1 := Elkies28.K28Z024.datum786.translatedRoot
  t2 := Elkies28.K28Z024.datum787.translatedRoot
  exponent := Elkies28.K28Z024.datum785.exponent
  root0 := Elkies28.K28Z024.datum785.root
  root1 := Elkies28.K28Z024.datum786.root
  root2 := Elkies28.K28Z024.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72202, by decide⟩ ⟨72203, by decide⟩ ⟨72204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145703) = [(72202, 2), (72203, 2), (72204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum785 (mem361 Elkies28.K28Z024.datum785 hm0) ⟨72202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum786 (mem361 Elkies28.K28Z024.datum786 hm1) ⟨72203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum787 (mem361 Elkies28.K28Z024.datum787 hm2) ⟨72204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145703

namespace Row145704
local instance : Fact (Nat.Prime 914117) := ⟨Elkies28.K28Z024.datum788.prime⟩
noncomputable def split : SplitData 914117 where
  t0 := Elkies28.K28Z024.datum788.translatedRoot
  t1 := Elkies28.K28Z024.datum789.translatedRoot
  t2 := Elkies28.K28Z024.datum790.translatedRoot
  exponent := Elkies28.K28Z024.datum788.exponent
  root0 := Elkies28.K28Z024.datum788.root
  root1 := Elkies28.K28Z024.datum789.root
  root2 := Elkies28.K28Z024.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72205, by decide⟩ ⟨72206, by decide⟩ ⟨72207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145704) = [(72205, 2), (72206, 2), (72207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum788 (mem361 Elkies28.K28Z024.datum788 hm0) ⟨72205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum789 (mem361 Elkies28.K28Z024.datum789 hm1) ⟨72206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum790 (mem361 Elkies28.K28Z024.datum790 hm2) ⟨72207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145704

namespace Row145705
local instance : Fact (Nat.Prime 914131) := ⟨Elkies28.K28Z024.datum791.prime⟩
noncomputable def split : SplitData 914131 where
  t0 := Elkies28.K28Z024.datum791.translatedRoot
  t1 := Elkies28.K28Z024.datum792.translatedRoot
  t2 := Elkies28.K28Z024.datum793.translatedRoot
  exponent := Elkies28.K28Z024.datum791.exponent
  root0 := Elkies28.K28Z024.datum791.root
  root1 := Elkies28.K28Z024.datum792.root
  root2 := Elkies28.K28Z024.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72208, by decide⟩ ⟨72209, by decide⟩ ⟨72210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145705) = [(72208, 2), (72209, 2), (72210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum791 (mem361 Elkies28.K28Z024.datum791 hm0) ⟨72208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum792 (mem361 Elkies28.K28Z024.datum792 hm1) ⟨72209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum793 (mem361 Elkies28.K28Z024.datum793 hm2) ⟨72210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145705

namespace Row145706
local instance : Fact (Nat.Prime 914219) := ⟨Elkies28.K28Z024.datum797.prime⟩
noncomputable def split : SplitData 914219 where
  t0 := Elkies28.K28Z024.datum797.translatedRoot
  t1 := Elkies28.K28Z024.datum798.translatedRoot
  t2 := Elkies28.K28Z024.datum799.translatedRoot
  exponent := Elkies28.K28Z024.datum797.exponent
  root0 := Elkies28.K28Z024.datum797.root
  root1 := Elkies28.K28Z024.datum798.root
  root2 := Elkies28.K28Z024.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72214, by decide⟩ ⟨72215, by decide⟩ ⟨72216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145706) = [(72214, 2), (72215, 2), (72216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum797 (mem361 Elkies28.K28Z024.datum797 hm0) ⟨72214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum798 (mem361 Elkies28.K28Z024.datum798 hm1) ⟨72215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum799 (mem361 Elkies28.K28Z024.datum799 hm2) ⟨72216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145706

namespace Row145707
local instance : Fact (Nat.Prime 914429) := ⟨Elkies28.K28Z024.datum812.prime⟩
noncomputable def split : SplitData 914429 where
  t0 := Elkies28.K28Z024.datum812.translatedRoot
  t1 := Elkies28.K28Z024.datum813.translatedRoot
  t2 := Elkies28.K28Z024.datum814.translatedRoot
  exponent := Elkies28.K28Z024.datum812.exponent
  root0 := Elkies28.K28Z024.datum812.root
  root1 := Elkies28.K28Z024.datum813.root
  root2 := Elkies28.K28Z024.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72229, by decide⟩ ⟨72230, by decide⟩ ⟨72231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145707) = [(72229, 2), (72230, 2), (72231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum812 (mem361 Elkies28.K28Z024.datum812 hm0) ⟨72229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum813 (mem361 Elkies28.K28Z024.datum813 hm1) ⟨72230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum814 (mem361 Elkies28.K28Z024.datum814 hm2) ⟨72231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145707

namespace Row145708
local instance : Fact (Nat.Prime 914713) := ⟨Elkies28.K28Z024.datum826.prime⟩
noncomputable def split : SplitData 914713 where
  t0 := Elkies28.K28Z024.datum826.translatedRoot
  t1 := Elkies28.K28Z024.datum827.translatedRoot
  t2 := Elkies28.K28Z024.datum828.translatedRoot
  exponent := Elkies28.K28Z024.datum826.exponent
  root0 := Elkies28.K28Z024.datum826.root
  root1 := Elkies28.K28Z024.datum827.root
  root2 := Elkies28.K28Z024.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72243, by decide⟩ ⟨72244, by decide⟩ ⟨72245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145708) = [(72243, 2), (72244, 2), (72245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum826 (mem361 Elkies28.K28Z024.datum826 hm0) ⟨72243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum827 (mem361 Elkies28.K28Z024.datum827 hm1) ⟨72244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum828 (mem361 Elkies28.K28Z024.datum828 hm2) ⟨72245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145708

namespace Row145709
local instance : Fact (Nat.Prime 914777) := ⟨Elkies28.K28Z024.datum830.prime⟩
noncomputable def split : SplitData 914777 where
  t0 := Elkies28.K28Z024.datum830.translatedRoot
  t1 := Elkies28.K28Z024.datum831.translatedRoot
  t2 := Elkies28.K28Z024.datum832.translatedRoot
  exponent := Elkies28.K28Z024.datum830.exponent
  root0 := Elkies28.K28Z024.datum830.root
  root1 := Elkies28.K28Z024.datum831.root
  root2 := Elkies28.K28Z024.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72247, by decide⟩ ⟨72248, by decide⟩ ⟨72249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145709) = [(72247, 2), (72248, 2), (72249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum830 (mem361 Elkies28.K28Z024.datum830 hm0) ⟨72247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum831 (mem361 Elkies28.K28Z024.datum831 hm1) ⟨72248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum832 (mem361 Elkies28.K28Z024.datum832 hm2) ⟨72249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145709

namespace Row145710
local instance : Fact (Nat.Prime 914813) := ⟨Elkies28.K28Z024.datum836.prime⟩
noncomputable def split : SplitData 914813 where
  t0 := Elkies28.K28Z024.datum836.translatedRoot
  t1 := Elkies28.K28Z024.datum837.translatedRoot
  t2 := Elkies28.K28Z024.datum838.translatedRoot
  exponent := Elkies28.K28Z024.datum836.exponent
  root0 := Elkies28.K28Z024.datum836.root
  root1 := Elkies28.K28Z024.datum837.root
  root2 := Elkies28.K28Z024.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72253, by decide⟩ ⟨72254, by decide⟩ ⟨72255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145710) = [(72253, 2), (72254, 2), (72255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum836 (mem361 Elkies28.K28Z024.datum836 hm0) ⟨72253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum837 (mem361 Elkies28.K28Z024.datum837 hm1) ⟨72254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum838 (mem361 Elkies28.K28Z024.datum838 hm2) ⟨72255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145710

namespace Row145711
local instance : Fact (Nat.Prime 914857) := ⟨Elkies28.K28Z024.datum841.prime⟩
noncomputable def split : SplitData 914857 where
  t0 := Elkies28.K28Z024.datum841.translatedRoot
  t1 := Elkies28.K28Z024.datum842.translatedRoot
  t2 := Elkies28.K28Z024.datum843.translatedRoot
  exponent := Elkies28.K28Z024.datum841.exponent
  root0 := Elkies28.K28Z024.datum841.root
  root1 := Elkies28.K28Z024.datum842.root
  root2 := Elkies28.K28Z024.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72258, by decide⟩ ⟨72259, by decide⟩ ⟨72260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145711) = [(72258, 2), (72259, 2), (72260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum841 (mem361 Elkies28.K28Z024.datum841 hm0) ⟨72258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum842 (mem361 Elkies28.K28Z024.datum842 hm1) ⟨72259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum843 (mem361 Elkies28.K28Z024.datum843 hm2) ⟨72260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145711

namespace Row145712
local instance : Fact (Nat.Prime 915259) := ⟨Elkies28.K28Z024.datum867.prime⟩
noncomputable def split : SplitData 915259 where
  t0 := Elkies28.K28Z024.datum867.translatedRoot
  t1 := Elkies28.K28Z024.datum868.translatedRoot
  t2 := Elkies28.K28Z024.datum869.translatedRoot
  exponent := Elkies28.K28Z024.datum867.exponent
  root0 := Elkies28.K28Z024.datum867.root
  root1 := Elkies28.K28Z024.datum868.root
  root2 := Elkies28.K28Z024.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72284, by decide⟩ ⟨72285, by decide⟩ ⟨72286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145712) = [(72284, 2), (72285, 2), (72286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum867 (mem361 Elkies28.K28Z024.datum867 hm0) ⟨72284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum868 (mem361 Elkies28.K28Z024.datum868 hm1) ⟨72285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum869 (mem361 Elkies28.K28Z024.datum869 hm2) ⟨72286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145712

namespace Row145713
local instance : Fact (Nat.Prime 915301) := ⟨Elkies28.K28Z024.datum870.prime⟩
noncomputable def split : SplitData 915301 where
  t0 := Elkies28.K28Z024.datum870.translatedRoot
  t1 := Elkies28.K28Z024.datum871.translatedRoot
  t2 := Elkies28.K28Z024.datum872.translatedRoot
  exponent := Elkies28.K28Z024.datum870.exponent
  root0 := Elkies28.K28Z024.datum870.root
  root1 := Elkies28.K28Z024.datum871.root
  root2 := Elkies28.K28Z024.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72287, by decide⟩ ⟨72288, by decide⟩ ⟨72289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145713) = [(72287, 2), (72288, 2), (72289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum870 (mem361 Elkies28.K28Z024.datum870 hm0) ⟨72287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum871 (mem361 Elkies28.K28Z024.datum871 hm1) ⟨72288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum872 (mem361 Elkies28.K28Z024.datum872 hm2) ⟨72289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145713

namespace Row145714
local instance : Fact (Nat.Prime 915379) := ⟨Elkies28.K28Z024.datum876.prime⟩
noncomputable def split : SplitData 915379 where
  t0 := Elkies28.K28Z024.datum876.translatedRoot
  t1 := Elkies28.K28Z024.datum877.translatedRoot
  t2 := Elkies28.K28Z024.datum878.translatedRoot
  exponent := Elkies28.K28Z024.datum876.exponent
  root0 := Elkies28.K28Z024.datum876.root
  root1 := Elkies28.K28Z024.datum877.root
  root2 := Elkies28.K28Z024.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72293, by decide⟩ ⟨72294, by decide⟩ ⟨72295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145714) = [(72293, 2), (72294, 2), (72295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum876 (mem361 Elkies28.K28Z024.datum876 hm0) ⟨72293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum877 (mem361 Elkies28.K28Z024.datum877 hm1) ⟨72294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum878 (mem361 Elkies28.K28Z024.datum878 hm2) ⟨72295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145714

namespace Row145715
local instance : Fact (Nat.Prime 915437) := ⟨Elkies28.K28Z024.datum879.prime⟩
noncomputable def split : SplitData 915437 where
  t0 := Elkies28.K28Z024.datum879.translatedRoot
  t1 := Elkies28.K28Z024.datum880.translatedRoot
  t2 := Elkies28.K28Z024.datum881.translatedRoot
  exponent := Elkies28.K28Z024.datum879.exponent
  root0 := Elkies28.K28Z024.datum879.root
  root1 := Elkies28.K28Z024.datum880.root
  root2 := Elkies28.K28Z024.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72296, by decide⟩ ⟨72297, by decide⟩ ⟨72298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145715) = [(72296, 2), (72297, 2), (72298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum879 (mem361 Elkies28.K28Z024.datum879 hm0) ⟨72296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum880 (mem361 Elkies28.K28Z024.datum880 hm1) ⟨72297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum881 (mem361 Elkies28.K28Z024.datum881 hm2) ⟨72298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145715

namespace Row145716
local instance : Fact (Nat.Prime 915487) := ⟨Elkies28.K28Z024.datum884.prime⟩
noncomputable def split : SplitData 915487 where
  t0 := Elkies28.K28Z024.datum884.translatedRoot
  t1 := Elkies28.K28Z024.datum885.translatedRoot
  t2 := Elkies28.K28Z024.datum886.translatedRoot
  exponent := Elkies28.K28Z024.datum884.exponent
  root0 := Elkies28.K28Z024.datum884.root
  root1 := Elkies28.K28Z024.datum885.root
  root2 := Elkies28.K28Z024.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72301, by decide⟩ ⟨72302, by decide⟩ ⟨72303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145716) = [(72301, 2), (72302, 2), (72303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum884 (mem361 Elkies28.K28Z024.datum884 hm0) ⟨72301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum885 (mem361 Elkies28.K28Z024.datum885 hm1) ⟨72302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum886 (mem361 Elkies28.K28Z024.datum886 hm2) ⟨72303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145716

namespace Row145717
local instance : Fact (Nat.Prime 915527) := ⟨Elkies28.K28Z024.datum887.prime⟩
noncomputable def split : SplitData 915527 where
  t0 := Elkies28.K28Z024.datum887.translatedRoot
  t1 := Elkies28.K28Z024.datum888.translatedRoot
  t2 := Elkies28.K28Z024.datum889.translatedRoot
  exponent := Elkies28.K28Z024.datum887.exponent
  root0 := Elkies28.K28Z024.datum887.root
  root1 := Elkies28.K28Z024.datum888.root
  root2 := Elkies28.K28Z024.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72304, by decide⟩ ⟨72305, by decide⟩ ⟨72306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145717) = [(72304, 2), (72305, 2), (72306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum887 (mem361 Elkies28.K28Z024.datum887 hm0) ⟨72304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum888 (mem361 Elkies28.K28Z024.datum888 hm1) ⟨72305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum889 (mem361 Elkies28.K28Z024.datum889 hm2) ⟨72306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145717

namespace Row145718
local instance : Fact (Nat.Prime 915587) := ⟨Elkies28.K28Z024.datum893.prime⟩
noncomputable def split : SplitData 915587 where
  t0 := Elkies28.K28Z024.datum893.translatedRoot
  t1 := Elkies28.K28Z024.datum894.translatedRoot
  t2 := Elkies28.K28Z024.datum895.translatedRoot
  exponent := Elkies28.K28Z024.datum893.exponent
  root0 := Elkies28.K28Z024.datum893.root
  root1 := Elkies28.K28Z024.datum894.root
  root2 := Elkies28.K28Z024.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72310, by decide⟩ ⟨72311, by decide⟩ ⟨72312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145718) = [(72310, 2), (72311, 2), (72312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum893 (mem361 Elkies28.K28Z024.datum893 hm0) ⟨72310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum894 (mem361 Elkies28.K28Z024.datum894 hm1) ⟨72311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum895 (mem361 Elkies28.K28Z024.datum895 hm2) ⟨72312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145718

namespace Row145719
local instance : Fact (Nat.Prime 915697) := ⟨Elkies28.K28Z024.datum901.prime⟩
noncomputable def split : SplitData 915697 where
  t0 := Elkies28.K28Z024.datum901.translatedRoot
  t1 := Elkies28.K28Z024.datum902.translatedRoot
  t2 := Elkies28.K28Z024.datum903.translatedRoot
  exponent := Elkies28.K28Z024.datum901.exponent
  root0 := Elkies28.K28Z024.datum901.root
  root1 := Elkies28.K28Z024.datum902.root
  root2 := Elkies28.K28Z024.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72318, by decide⟩ ⟨72319, by decide⟩ ⟨72320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145719) = [(72318, 2), (72319, 2), (72320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum901 (mem361 Elkies28.K28Z024.datum901 hm0) ⟨72318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum902 (mem361 Elkies28.K28Z024.datum902 hm1) ⟨72319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum903 (mem361 Elkies28.K28Z024.datum903 hm2) ⟨72320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145719

namespace Row145720
local instance : Fact (Nat.Prime 915763) := ⟨Elkies28.K28Z024.datum908.prime⟩
noncomputable def split : SplitData 915763 where
  t0 := Elkies28.K28Z024.datum908.translatedRoot
  t1 := Elkies28.K28Z024.datum909.translatedRoot
  t2 := Elkies28.K28Z024.datum910.translatedRoot
  exponent := Elkies28.K28Z024.datum908.exponent
  root0 := Elkies28.K28Z024.datum908.root
  root1 := Elkies28.K28Z024.datum909.root
  root2 := Elkies28.K28Z024.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72325, by decide⟩ ⟨72326, by decide⟩ ⟨72327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145720) = [(72325, 2), (72326, 2), (72327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum908 (mem361 Elkies28.K28Z024.datum908 hm0) ⟨72325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum909 (mem361 Elkies28.K28Z024.datum909 hm1) ⟨72326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum910 (mem361 Elkies28.K28Z024.datum910 hm2) ⟨72327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145720

namespace Row145721
local instance : Fact (Nat.Prime 915799) := ⟨Elkies28.K28Z024.datum912.prime⟩
noncomputable def split : SplitData 915799 where
  t0 := Elkies28.K28Z024.datum912.translatedRoot
  t1 := Elkies28.K28Z024.datum913.translatedRoot
  t2 := Elkies28.K28Z024.datum914.translatedRoot
  exponent := Elkies28.K28Z024.datum912.exponent
  root0 := Elkies28.K28Z024.datum912.root
  root1 := Elkies28.K28Z024.datum913.root
  root2 := Elkies28.K28Z024.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72329, by decide⟩ ⟨72330, by decide⟩ ⟨72331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145721) = [(72329, 2), (72330, 2), (72331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum912 (mem361 Elkies28.K28Z024.datum912 hm0) ⟨72329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum913 (mem361 Elkies28.K28Z024.datum913 hm1) ⟨72330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum914 (mem361 Elkies28.K28Z024.datum914 hm2) ⟨72331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145721

namespace Row145722
local instance : Fact (Nat.Prime 915839) := ⟨Elkies28.K28Z024.datum915.prime⟩
noncomputable def split : SplitData 915839 where
  t0 := Elkies28.K28Z024.datum915.translatedRoot
  t1 := Elkies28.K28Z024.datum916.translatedRoot
  t2 := Elkies28.K28Z024.datum917.translatedRoot
  exponent := Elkies28.K28Z024.datum915.exponent
  root0 := Elkies28.K28Z024.datum915.root
  root1 := Elkies28.K28Z024.datum916.root
  root2 := Elkies28.K28Z024.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72332, by decide⟩ ⟨72333, by decide⟩ ⟨72334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145722) = [(72332, 2), (72333, 2), (72334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum915 (mem361 Elkies28.K28Z024.datum915 hm0) ⟨72332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum916 (mem361 Elkies28.K28Z024.datum916 hm1) ⟨72333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum917 (mem361 Elkies28.K28Z024.datum917 hm2) ⟨72334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145722

namespace Row145723
local instance : Fact (Nat.Prime 915881) := ⟨Elkies28.K28Z024.datum920.prime⟩
noncomputable def split : SplitData 915881 where
  t0 := Elkies28.K28Z024.datum920.translatedRoot
  t1 := Elkies28.K28Z024.datum921.translatedRoot
  t2 := Elkies28.K28Z024.datum922.translatedRoot
  exponent := Elkies28.K28Z024.datum920.exponent
  root0 := Elkies28.K28Z024.datum920.root
  root1 := Elkies28.K28Z024.datum921.root
  root2 := Elkies28.K28Z024.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72337, by decide⟩ ⟨72338, by decide⟩ ⟨72339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145723) = [(72337, 2), (72338, 2), (72339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum920 (mem361 Elkies28.K28Z024.datum920 hm0) ⟨72337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum921 (mem361 Elkies28.K28Z024.datum921 hm1) ⟨72338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum922 (mem361 Elkies28.K28Z024.datum922 hm2) ⟨72339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145723

namespace Row145724
local instance : Fact (Nat.Prime 915917) := ⟨Elkies28.K28Z024.datum923.prime⟩
noncomputable def split : SplitData 915917 where
  t0 := Elkies28.K28Z024.datum923.translatedRoot
  t1 := Elkies28.K28Z024.datum924.translatedRoot
  t2 := Elkies28.K28Z024.datum925.translatedRoot
  exponent := Elkies28.K28Z024.datum923.exponent
  root0 := Elkies28.K28Z024.datum923.root
  root1 := Elkies28.K28Z024.datum924.root
  root2 := Elkies28.K28Z024.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72340, by decide⟩ ⟨72341, by decide⟩ ⟨72342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145724) = [(72340, 2), (72341, 2), (72342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum923 (mem361 Elkies28.K28Z024.datum923 hm0) ⟨72340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum924 (mem361 Elkies28.K28Z024.datum924 hm1) ⟨72341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum925 (mem361 Elkies28.K28Z024.datum925 hm2) ⟨72342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145724

namespace Row145725
local instance : Fact (Nat.Prime 915949) := ⟨Elkies28.K28Z024.datum927.prime⟩
noncomputable def split : SplitData 915949 where
  t0 := Elkies28.K28Z024.datum927.translatedRoot
  t1 := Elkies28.K28Z024.datum928.translatedRoot
  t2 := Elkies28.K28Z024.datum929.translatedRoot
  exponent := Elkies28.K28Z024.datum927.exponent
  root0 := Elkies28.K28Z024.datum927.root
  root1 := Elkies28.K28Z024.datum928.root
  root2 := Elkies28.K28Z024.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72344, by decide⟩ ⟨72345, by decide⟩ ⟨72346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145725) = [(72344, 2), (72345, 2), (72346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum927 (mem361 Elkies28.K28Z024.datum927 hm0) ⟨72344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum928 (mem361 Elkies28.K28Z024.datum928 hm1) ⟨72345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum929 (mem361 Elkies28.K28Z024.datum929 hm2) ⟨72346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145725

namespace Row145726
local instance : Fact (Nat.Prime 915961) := ⟨Elkies28.K28Z024.datum930.prime⟩
noncomputable def split : SplitData 915961 where
  t0 := Elkies28.K28Z024.datum930.translatedRoot
  t1 := Elkies28.K28Z024.datum931.translatedRoot
  t2 := Elkies28.K28Z024.datum932.translatedRoot
  exponent := Elkies28.K28Z024.datum930.exponent
  root0 := Elkies28.K28Z024.datum930.root
  root1 := Elkies28.K28Z024.datum931.root
  root2 := Elkies28.K28Z024.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72347, by decide⟩ ⟨72348, by decide⟩ ⟨72349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145726) = [(72347, 2), (72348, 2), (72349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum930 (mem361 Elkies28.K28Z024.datum930 hm0) ⟨72347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum931 (mem361 Elkies28.K28Z024.datum931 hm1) ⟨72348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum932 (mem361 Elkies28.K28Z024.datum932 hm2) ⟨72349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145726

namespace Row145727
local instance : Fact (Nat.Prime 916103) := ⟨Elkies28.K28Z024.datum938.prime⟩
noncomputable def split : SplitData 916103 where
  t0 := Elkies28.K28Z024.datum938.translatedRoot
  t1 := Elkies28.K28Z024.datum939.translatedRoot
  t2 := Elkies28.K28Z024.datum940.translatedRoot
  exponent := Elkies28.K28Z024.datum938.exponent
  root0 := Elkies28.K28Z024.datum938.root
  root1 := Elkies28.K28Z024.datum939.root
  root2 := Elkies28.K28Z024.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72355, by decide⟩ ⟨72356, by decide⟩ ⟨72357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145727) = [(72355, 2), (72356, 2), (72357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum938 (mem361 Elkies28.K28Z024.datum938 hm0) ⟨72355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum939 (mem361 Elkies28.K28Z024.datum939 hm1) ⟨72356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum940 (mem361 Elkies28.K28Z024.datum940 hm2) ⟨72357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145727

namespace Row145728
local instance : Fact (Nat.Prime 916121) := ⟨Elkies28.K28Z024.datum941.prime⟩
noncomputable def split : SplitData 916121 where
  t0 := Elkies28.K28Z024.datum941.translatedRoot
  t1 := Elkies28.K28Z024.datum942.translatedRoot
  t2 := Elkies28.K28Z024.datum943.translatedRoot
  exponent := Elkies28.K28Z024.datum941.exponent
  root0 := Elkies28.K28Z024.datum941.root
  root1 := Elkies28.K28Z024.datum942.root
  root2 := Elkies28.K28Z024.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72358, by decide⟩ ⟨72359, by decide⟩ ⟨72360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145728) = [(72358, 2), (72359, 2), (72360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum941 (mem361 Elkies28.K28Z024.datum941 hm0) ⟨72358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum942 (mem361 Elkies28.K28Z024.datum942 hm1) ⟨72359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum943 (mem361 Elkies28.K28Z024.datum943 hm2) ⟨72360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145728

namespace Row145729
local instance : Fact (Nat.Prime 916129) := ⟨Elkies28.K28Z024.datum945.prime⟩
noncomputable def split : SplitData 916129 where
  t0 := Elkies28.K28Z024.datum945.translatedRoot
  t1 := Elkies28.K28Z024.datum946.translatedRoot
  t2 := Elkies28.K28Z024.datum947.translatedRoot
  exponent := Elkies28.K28Z024.datum945.exponent
  root0 := Elkies28.K28Z024.datum945.root
  root1 := Elkies28.K28Z024.datum946.root
  root2 := Elkies28.K28Z024.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72362, by decide⟩ ⟨72363, by decide⟩ ⟨72364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145729) = [(72362, 2), (72363, 2), (72364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum945 (mem361 Elkies28.K28Z024.datum945 hm0) ⟨72362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum946 (mem361 Elkies28.K28Z024.datum946 hm1) ⟨72363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum947 (mem361 Elkies28.K28Z024.datum947 hm2) ⟨72364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145729

namespace Row145730
local instance : Fact (Nat.Prime 916183) := ⟨Elkies28.K28Z024.datum950.prime⟩
noncomputable def split : SplitData 916183 where
  t0 := Elkies28.K28Z024.datum950.translatedRoot
  t1 := Elkies28.K28Z024.datum951.translatedRoot
  t2 := Elkies28.K28Z024.datum952.translatedRoot
  exponent := Elkies28.K28Z024.datum950.exponent
  root0 := Elkies28.K28Z024.datum950.root
  root1 := Elkies28.K28Z024.datum951.root
  root2 := Elkies28.K28Z024.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72367, by decide⟩ ⟨72368, by decide⟩ ⟨72369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145730) = [(72367, 2), (72368, 2), (72369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum950 (mem361 Elkies28.K28Z024.datum950 hm0) ⟨72367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum951 (mem361 Elkies28.K28Z024.datum951 hm1) ⟨72368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum952 (mem361 Elkies28.K28Z024.datum952 hm2) ⟨72369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145730

namespace Row145731
local instance : Fact (Nat.Prime 916189) := ⟨Elkies28.K28Z024.datum954.prime⟩
noncomputable def split : SplitData 916189 where
  t0 := Elkies28.K28Z024.datum954.translatedRoot
  t1 := Elkies28.K28Z024.datum955.translatedRoot
  t2 := Elkies28.K28Z024.datum956.translatedRoot
  exponent := Elkies28.K28Z024.datum954.exponent
  root0 := Elkies28.K28Z024.datum954.root
  root1 := Elkies28.K28Z024.datum955.root
  root2 := Elkies28.K28Z024.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72371, by decide⟩ ⟨72372, by decide⟩ ⟨72373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145731) = [(72371, 2), (72372, 2), (72373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum954 (mem361 Elkies28.K28Z024.datum954 hm0) ⟨72371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum955 (mem361 Elkies28.K28Z024.datum955 hm1) ⟨72372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum956 (mem361 Elkies28.K28Z024.datum956 hm2) ⟨72373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145731

namespace Row145732
local instance : Fact (Nat.Prime 916217) := ⟨Elkies28.K28Z024.datum958.prime⟩
noncomputable def split : SplitData 916217 where
  t0 := Elkies28.K28Z024.datum958.translatedRoot
  t1 := Elkies28.K28Z024.datum959.translatedRoot
  t2 := Elkies28.K28Z024.datum960.translatedRoot
  exponent := Elkies28.K28Z024.datum958.exponent
  root0 := Elkies28.K28Z024.datum958.root
  root1 := Elkies28.K28Z024.datum959.root
  root2 := Elkies28.K28Z024.datum960.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72375, by decide⟩ ⟨72376, by decide⟩ ⟨72377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145732) = [(72375, 2), (72376, 2), (72377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum958 (mem361 Elkies28.K28Z024.datum958 hm0) ⟨72375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum959 (mem361 Elkies28.K28Z024.datum959 hm1) ⟨72376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum960 (mem361 Elkies28.K28Z024.datum960 hm2) ⟨72377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145732

namespace Row145733
local instance : Fact (Nat.Prime 916291) := ⟨Elkies28.K28Z024.datum962.prime⟩
noncomputable def split : SplitData 916291 where
  t0 := Elkies28.K28Z024.datum962.translatedRoot
  t1 := Elkies28.K28Z024.datum963.translatedRoot
  t2 := Elkies28.K28Z024.datum964.translatedRoot
  exponent := Elkies28.K28Z024.datum962.exponent
  root0 := Elkies28.K28Z024.datum962.root
  root1 := Elkies28.K28Z024.datum963.root
  root2 := Elkies28.K28Z024.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72379, by decide⟩ ⟨72380, by decide⟩ ⟨72381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145733) = [(72379, 2), (72380, 2), (72381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum962 (mem361 Elkies28.K28Z024.datum962 hm0) ⟨72379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum963 (mem361 Elkies28.K28Z024.datum963 hm1) ⟨72380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum964 (mem361 Elkies28.K28Z024.datum964 hm2) ⟨72381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145733

namespace Row145734
local instance : Fact (Nat.Prime 916319) := ⟨Elkies28.K28Z024.datum965.prime⟩
noncomputable def split : SplitData 916319 where
  t0 := Elkies28.K28Z024.datum965.translatedRoot
  t1 := Elkies28.K28Z024.datum966.translatedRoot
  t2 := Elkies28.K28Z024.datum967.translatedRoot
  exponent := Elkies28.K28Z024.datum965.exponent
  root0 := Elkies28.K28Z024.datum965.root
  root1 := Elkies28.K28Z024.datum966.root
  root2 := Elkies28.K28Z024.datum967.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72382, by decide⟩ ⟨72383, by decide⟩ ⟨72384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145734) = [(72382, 2), (72383, 2), (72384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum965 (mem361 Elkies28.K28Z024.datum965 hm0) ⟨72382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum966 (mem361 Elkies28.K28Z024.datum966 hm1) ⟨72383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum967 (mem361 Elkies28.K28Z024.datum967 hm2) ⟨72384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145734

namespace Row145735
local instance : Fact (Nat.Prime 916477) := ⟨Elkies28.K28Z024.datum975.prime⟩
noncomputable def split : SplitData 916477 where
  t0 := Elkies28.K28Z024.datum975.translatedRoot
  t1 := Elkies28.K28Z024.datum976.translatedRoot
  t2 := Elkies28.K28Z024.datum977.translatedRoot
  exponent := Elkies28.K28Z024.datum975.exponent
  root0 := Elkies28.K28Z024.datum975.root
  root1 := Elkies28.K28Z024.datum976.root
  root2 := Elkies28.K28Z024.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72392, by decide⟩ ⟨72393, by decide⟩ ⟨72394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145735) = [(72392, 2), (72393, 2), (72394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum975 (mem361 Elkies28.K28Z024.datum975 hm0) ⟨72392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum976 (mem361 Elkies28.K28Z024.datum976 hm1) ⟨72393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum977 (mem361 Elkies28.K28Z024.datum977 hm2) ⟨72394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145735

namespace Row145736
local instance : Fact (Nat.Prime 916507) := ⟨Elkies28.K28Z024.datum978.prime⟩
noncomputable def split : SplitData 916507 where
  t0 := Elkies28.K28Z024.datum978.translatedRoot
  t1 := Elkies28.K28Z024.datum979.translatedRoot
  t2 := Elkies28.K28Z024.datum980.translatedRoot
  exponent := Elkies28.K28Z024.datum978.exponent
  root0 := Elkies28.K28Z024.datum978.root
  root1 := Elkies28.K28Z024.datum979.root
  root2 := Elkies28.K28Z024.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72395, by decide⟩ ⟨72396, by decide⟩ ⟨72397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145736) = [(72395, 2), (72396, 2), (72397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum978 (mem361 Elkies28.K28Z024.datum978 hm0) ⟨72395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum979 (mem361 Elkies28.K28Z024.datum979 hm1) ⟨72396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum980 (mem361 Elkies28.K28Z024.datum980 hm2) ⟨72397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145736

namespace Row145737
local instance : Fact (Nat.Prime 916561) := ⟨Elkies28.K28Z024.datum981.prime⟩
noncomputable def split : SplitData 916561 where
  t0 := Elkies28.K28Z024.datum981.translatedRoot
  t1 := Elkies28.K28Z024.datum982.translatedRoot
  t2 := Elkies28.K28Z024.datum983.translatedRoot
  exponent := Elkies28.K28Z024.datum981.exponent
  root0 := Elkies28.K28Z024.datum981.root
  root1 := Elkies28.K28Z024.datum982.root
  root2 := Elkies28.K28Z024.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72398, by decide⟩ ⟨72399, by decide⟩ ⟨72400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145737) = [(72398, 2), (72399, 2), (72400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ Elkies28.K28C361.rawData := by simp [Elkies28.K28C361.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum981 (mem361 Elkies28.K28Z024.datum981 hm0) ⟨72398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum982 (mem361 Elkies28.K28Z024.datum982 hm1) ⟨72399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum983 (mem362 Elkies28.K28Z024.datum983 hm2) ⟨72400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145737

namespace Row145738
local instance : Fact (Nat.Prime 916583) := ⟨Elkies28.K28Z024.datum985.prime⟩
noncomputable def split : SplitData 916583 where
  t0 := Elkies28.K28Z024.datum985.translatedRoot
  t1 := Elkies28.K28Z024.datum986.translatedRoot
  t2 := Elkies28.K28Z024.datum987.translatedRoot
  exponent := Elkies28.K28Z024.datum985.exponent
  root0 := Elkies28.K28Z024.datum985.root
  root1 := Elkies28.K28Z024.datum986.root
  root2 := Elkies28.K28Z024.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72402, by decide⟩ ⟨72403, by decide⟩ ⟨72404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145738) = [(72402, 2), (72403, 2), (72404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum985 (mem362 Elkies28.K28Z024.datum985 hm0) ⟨72402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum986 (mem362 Elkies28.K28Z024.datum986 hm1) ⟨72403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum987 (mem362 Elkies28.K28Z024.datum987 hm2) ⟨72404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145738

namespace Row145739
local instance : Fact (Nat.Prime 916649) := ⟨Elkies28.K28Z024.datum990.prime⟩
noncomputable def split : SplitData 916649 where
  t0 := Elkies28.K28Z024.datum990.translatedRoot
  t1 := Elkies28.K28Z024.datum991.translatedRoot
  t2 := Elkies28.K28Z024.datum992.translatedRoot
  exponent := Elkies28.K28Z024.datum990.exponent
  root0 := Elkies28.K28Z024.datum990.root
  root1 := Elkies28.K28Z024.datum991.root
  root2 := Elkies28.K28Z024.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72407, by decide⟩ ⟨72408, by decide⟩ ⟨72409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145739) = [(72407, 2), (72408, 2), (72409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum990 (mem362 Elkies28.K28Z024.datum990 hm0) ⟨72407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum991 (mem362 Elkies28.K28Z024.datum991 hm1) ⟨72408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum992 (mem362 Elkies28.K28Z024.datum992 hm2) ⟨72409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145739

namespace Row145740
local instance : Fact (Nat.Prime 916679) := ⟨Elkies28.K28Z024.datum994.prime⟩
noncomputable def split : SplitData 916679 where
  t0 := Elkies28.K28Z024.datum994.translatedRoot
  t1 := Elkies28.K28Z024.datum995.translatedRoot
  t2 := Elkies28.K28Z024.datum996.translatedRoot
  exponent := Elkies28.K28Z024.datum994.exponent
  root0 := Elkies28.K28Z024.datum994.root
  root1 := Elkies28.K28Z024.datum995.root
  root2 := Elkies28.K28Z024.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72411, by decide⟩ ⟨72412, by decide⟩ ⟨72413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145740) = [(72411, 2), (72412, 2), (72413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum994 (mem362 Elkies28.K28Z024.datum994 hm0) ⟨72411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum995 (mem362 Elkies28.K28Z024.datum995 hm1) ⟨72412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum996 (mem362 Elkies28.K28Z024.datum996 hm2) ⟨72413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145740

namespace Row145741
local instance : Fact (Nat.Prime 916781) := ⟨Elkies28.K28Z024.datum998.prime⟩
noncomputable def split : SplitData 916781 where
  t0 := Elkies28.K28Z024.datum998.translatedRoot
  t1 := Elkies28.K28Z024.datum999.translatedRoot
  t2 := Elkies28.K28Z025.datum000.translatedRoot
  exponent := Elkies28.K28Z024.datum998.exponent
  root0 := Elkies28.K28Z024.datum998.root
  root1 := Elkies28.K28Z024.datum999.root
  root2 := Elkies28.K28Z025.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72415, by decide⟩ ⟨72416, by decide⟩ ⟨72417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145741) = [(72415, 2), (72416, 2), (72417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum998 (mem362 Elkies28.K28Z024.datum998 hm0) ⟨72415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum999 (mem362 Elkies28.K28Z024.datum999 hm1) ⟨72416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum000 (mem362 Elkies28.K28Z025.datum000 hm2) ⟨72417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145741

namespace Row145742
local instance : Fact (Nat.Prime 916931) := ⟨Elkies28.K28Z025.datum004.prime⟩
noncomputable def split : SplitData 916931 where
  t0 := Elkies28.K28Z025.datum004.translatedRoot
  t1 := Elkies28.K28Z025.datum005.translatedRoot
  t2 := Elkies28.K28Z025.datum006.translatedRoot
  exponent := Elkies28.K28Z025.datum004.exponent
  root0 := Elkies28.K28Z025.datum004.root
  root1 := Elkies28.K28Z025.datum005.root
  root2 := Elkies28.K28Z025.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72421, by decide⟩ ⟨72422, by decide⟩ ⟨72423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145742) = [(72421, 2), (72422, 2), (72423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum004 (mem362 Elkies28.K28Z025.datum004 hm0) ⟨72421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum005 (mem362 Elkies28.K28Z025.datum005 hm1) ⟨72422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum006 (mem362 Elkies28.K28Z025.datum006 hm2) ⟨72423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145742

namespace Row145743
local instance : Fact (Nat.Prime 916939) := ⟨Elkies28.K28Z025.datum007.prime⟩
noncomputable def split : SplitData 916939 where
  t0 := Elkies28.K28Z025.datum007.translatedRoot
  t1 := Elkies28.K28Z025.datum008.translatedRoot
  t2 := Elkies28.K28Z025.datum009.translatedRoot
  exponent := Elkies28.K28Z025.datum007.exponent
  root0 := Elkies28.K28Z025.datum007.root
  root1 := Elkies28.K28Z025.datum008.root
  root2 := Elkies28.K28Z025.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72424, by decide⟩ ⟨72425, by decide⟩ ⟨72426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145743) = [(72424, 2), (72425, 2), (72426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum007 (mem362 Elkies28.K28Z025.datum007 hm0) ⟨72424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum008 (mem362 Elkies28.K28Z025.datum008 hm1) ⟨72425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum009 (mem362 Elkies28.K28Z025.datum009 hm2) ⟨72426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145743

namespace Row145744
local instance : Fact (Nat.Prime 916973) := ⟨Elkies28.K28Z025.datum010.prime⟩
noncomputable def split : SplitData 916973 where
  t0 := Elkies28.K28Z025.datum010.translatedRoot
  t1 := Elkies28.K28Z025.datum011.translatedRoot
  t2 := Elkies28.K28Z025.datum012.translatedRoot
  exponent := Elkies28.K28Z025.datum010.exponent
  root0 := Elkies28.K28Z025.datum010.root
  root1 := Elkies28.K28Z025.datum011.root
  root2 := Elkies28.K28Z025.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72427, by decide⟩ ⟨72428, by decide⟩ ⟨72429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145744) = [(72427, 2), (72428, 2), (72429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum010 (mem362 Elkies28.K28Z025.datum010 hm0) ⟨72427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum011 (mem362 Elkies28.K28Z025.datum011 hm1) ⟨72428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum012 (mem362 Elkies28.K28Z025.datum012 hm2) ⟨72429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145744

namespace Row145745
local instance : Fact (Nat.Prime 917051) := ⟨Elkies28.K28Z025.datum016.prime⟩
noncomputable def split : SplitData 917051 where
  t0 := Elkies28.K28Z025.datum016.translatedRoot
  t1 := Elkies28.K28Z025.datum017.translatedRoot
  t2 := Elkies28.K28Z025.datum018.translatedRoot
  exponent := Elkies28.K28Z025.datum016.exponent
  root0 := Elkies28.K28Z025.datum016.root
  root1 := Elkies28.K28Z025.datum017.root
  root2 := Elkies28.K28Z025.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72433, by decide⟩ ⟨72434, by decide⟩ ⟨72435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145745) = [(72433, 2), (72434, 2), (72435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum016 (mem362 Elkies28.K28Z025.datum016 hm0) ⟨72433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum017 (mem362 Elkies28.K28Z025.datum017 hm1) ⟨72434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum018 (mem362 Elkies28.K28Z025.datum018 hm2) ⟨72435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145745

namespace Row145746
local instance : Fact (Nat.Prime 917159) := ⟨Elkies28.K28Z025.datum025.prime⟩
noncomputable def split : SplitData 917159 where
  t0 := Elkies28.K28Z025.datum025.translatedRoot
  t1 := Elkies28.K28Z025.datum026.translatedRoot
  t2 := Elkies28.K28Z025.datum027.translatedRoot
  exponent := Elkies28.K28Z025.datum025.exponent
  root0 := Elkies28.K28Z025.datum025.root
  root1 := Elkies28.K28Z025.datum026.root
  root2 := Elkies28.K28Z025.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72442, by decide⟩ ⟨72443, by decide⟩ ⟨72444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145746) = [(72442, 2), (72443, 2), (72444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum025 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum026 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum027 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum025 (mem362 Elkies28.K28Z025.datum025 hm0) ⟨72442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum026 (mem362 Elkies28.K28Z025.datum026 hm1) ⟨72443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum027 (mem362 Elkies28.K28Z025.datum027 hm2) ⟨72444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145746

namespace Row145747
local instance : Fact (Nat.Prime 917239) := ⟨Elkies28.K28Z025.datum029.prime⟩
noncomputable def split : SplitData 917239 where
  t0 := Elkies28.K28Z025.datum029.translatedRoot
  t1 := Elkies28.K28Z025.datum030.translatedRoot
  t2 := Elkies28.K28Z025.datum031.translatedRoot
  exponent := Elkies28.K28Z025.datum029.exponent
  root0 := Elkies28.K28Z025.datum029.root
  root1 := Elkies28.K28Z025.datum030.root
  root2 := Elkies28.K28Z025.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72446, by decide⟩ ⟨72447, by decide⟩ ⟨72448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145747) = [(72446, 2), (72447, 2), (72448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum029 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum030 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum031 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum029 (mem362 Elkies28.K28Z025.datum029 hm0) ⟨72446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum030 (mem362 Elkies28.K28Z025.datum030 hm1) ⟨72447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum031 (mem362 Elkies28.K28Z025.datum031 hm2) ⟨72448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145747

def part000 : List (Fin 149155) := [rowFin 145648, rowFin 145649, rowFin 145650, rowFin 145651, rowFin 145652, rowFin 145653, rowFin 145654, rowFin 145655, rowFin 145656, rowFin 145657]

def part001 : List (Fin 149155) := [rowFin 145658, rowFin 145659, rowFin 145660, rowFin 145661, rowFin 145662, rowFin 145663, rowFin 145664, rowFin 145665, rowFin 145666, rowFin 145667]

def part002 : List (Fin 149155) := [rowFin 145668, rowFin 145669, rowFin 145670, rowFin 145671, rowFin 145672, rowFin 145673, rowFin 145674, rowFin 145675, rowFin 145676, rowFin 145677]

def part003 : List (Fin 149155) := [rowFin 145678, rowFin 145679, rowFin 145680, rowFin 145681, rowFin 145682, rowFin 145683, rowFin 145684, rowFin 145685, rowFin 145686, rowFin 145687]

def part004 : List (Fin 149155) := [rowFin 145688, rowFin 145689, rowFin 145690, rowFin 145691, rowFin 145692, rowFin 145693, rowFin 145694, rowFin 145695, rowFin 145696, rowFin 145697]

def part005 : List (Fin 149155) := [rowFin 145698, rowFin 145699, rowFin 145700, rowFin 145701, rowFin 145702, rowFin 145703, rowFin 145704, rowFin 145705, rowFin 145706, rowFin 145707]

def part006 : List (Fin 149155) := [rowFin 145708, rowFin 145709, rowFin 145710, rowFin 145711, rowFin 145712, rowFin 145713, rowFin 145714, rowFin 145715, rowFin 145716, rowFin 145717]

def part007 : List (Fin 149155) := [rowFin 145718, rowFin 145719, rowFin 145720, rowFin 145721, rowFin 145722, rowFin 145723, rowFin 145724, rowFin 145725, rowFin 145726, rowFin 145727]

def part008 : List (Fin 149155) := [rowFin 145728, rowFin 145729, rowFin 145730, rowFin 145731, rowFin 145732, rowFin 145733, rowFin 145734, rowFin 145735, rowFin 145736, rowFin 145737]

def part009 : List (Fin 149155) := [rowFin 145738, rowFin 145739, rowFin 145740, rowFin 145741, rowFin 145742, rowFin 145743, rowFin 145744, rowFin 145745, rowFin 145746, rowFin 145747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145648.done (And.intro Row145649.done (And.intro Row145650.done (And.intro Row145651.done (And.intro Row145652.done (And.intro Row145653.done (And.intro Row145654.done (And.intro Row145655.done (And.intro Row145656.done (Row145657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145658.done (And.intro Row145659.done (And.intro Row145660.done (And.intro Row145661.done (And.intro Row145662.done (And.intro Row145663.done (And.intro Row145664.done (And.intro Row145665.done (And.intro Row145666.done (Row145667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145668.done (And.intro Row145669.done (And.intro Row145670.done (And.intro Row145671.done (And.intro Row145672.done (And.intro Row145673.done (And.intro Row145674.done (And.intro Row145675.done (And.intro Row145676.done (Row145677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145678.done (And.intro Row145679.done (And.intro Row145680.done (And.intro Row145681.done (And.intro Row145682.done (And.intro Row145683.done (And.intro Row145684.done (And.intro Row145685.done (And.intro Row145686.done (Row145687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145688.done (And.intro Row145689.done (And.intro Row145690.done (And.intro Row145691.done (And.intro Row145692.done (And.intro Row145693.done (And.intro Row145694.done (And.intro Row145695.done (And.intro Row145696.done (Row145697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145698.done (And.intro Row145699.done (And.intro Row145700.done (And.intro Row145701.done (And.intro Row145702.done (And.intro Row145703.done (And.intro Row145704.done (And.intro Row145705.done (And.intro Row145706.done (Row145707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145708.done (And.intro Row145709.done (And.intro Row145710.done (And.intro Row145711.done (And.intro Row145712.done (And.intro Row145713.done (And.intro Row145714.done (And.intro Row145715.done (And.intro Row145716.done (Row145717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145718.done (And.intro Row145719.done (And.intro Row145720.done (And.intro Row145721.done (And.intro Row145722.done (And.intro Row145723.done (And.intro Row145724.done (And.intro Row145725.done (And.intro Row145726.done (Row145727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145728.done (And.intro Row145729.done (And.intro Row145730.done (And.intro Row145731.done (And.intro Row145732.done (And.intro Row145733.done (And.intro Row145734.done (And.intro Row145735.done (And.intro Row145736.done (Row145737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145738.done (And.intro Row145739.done (And.intro Row145740.done (And.intro Row145741.done (And.intro Row145742.done (And.intro Row145743.done (And.intro Row145744.done (And.intro Row145745.done (And.intro Row145746.done (Row145747.done)))))))))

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
end Elkies28.ScalarShards.G121
