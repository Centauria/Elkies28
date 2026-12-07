import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R024
import roots.K28R025
import roots.K28R026
import roots.K28R027

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G009
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem024 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C024.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

private lemma mem025 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C025.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem026 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C026.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem027 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C027.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row134448
local instance : Fact (Nat.Prime 48473) := ⟨Elkies28.K28R024.datum084.prime⟩
noncomputable def split : SplitData 48473 where
  t0 := Elkies28.K28R024.datum084.translatedRoot
  t1 := Elkies28.K28R024.datum085.translatedRoot
  t2 := Elkies28.K28R024.datum086.translatedRoot
  exponent := Elkies28.K28R024.datum084.exponent
  root0 := Elkies28.K28R024.datum084.root
  root1 := Elkies28.K28R024.datum085.root
  root2 := Elkies28.K28R024.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4901, by decide⟩ ⟨4902, by decide⟩ ⟨4903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134448) = [(4901, 2), (4902, 2), (4903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum084 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum085 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum086 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum084 (mem024 Elkies28.K28R024.datum084 hm0) ⟨4901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum085 (mem024 Elkies28.K28R024.datum085 hm1) ⟨4902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum086 (mem024 Elkies28.K28R024.datum086 hm2) ⟨4903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134448

namespace Row134449
local instance : Fact (Nat.Prime 48523) := ⟨Elkies28.K28R024.datum091.prime⟩
noncomputable def split : SplitData 48523 where
  t0 := Elkies28.K28R024.datum091.translatedRoot
  t1 := Elkies28.K28R024.datum092.translatedRoot
  t2 := Elkies28.K28R024.datum093.translatedRoot
  exponent := Elkies28.K28R024.datum091.exponent
  root0 := Elkies28.K28R024.datum091.root
  root1 := Elkies28.K28R024.datum092.root
  root2 := Elkies28.K28R024.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4908, by decide⟩ ⟨4909, by decide⟩ ⟨4910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134449) = [(4908, 2), (4909, 2), (4910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum091 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum092 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum093 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum091 (mem024 Elkies28.K28R024.datum091 hm0) ⟨4908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum092 (mem024 Elkies28.K28R024.datum092 hm1) ⟨4909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum093 (mem024 Elkies28.K28R024.datum093 hm2) ⟨4910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134449

namespace Row134450
local instance : Fact (Nat.Prime 48533) := ⟨Elkies28.K28R024.datum094.prime⟩
noncomputable def split : SplitData 48533 where
  t0 := Elkies28.K28R024.datum094.translatedRoot
  t1 := Elkies28.K28R024.datum095.translatedRoot
  t2 := Elkies28.K28R024.datum096.translatedRoot
  exponent := Elkies28.K28R024.datum094.exponent
  root0 := Elkies28.K28R024.datum094.root
  root1 := Elkies28.K28R024.datum095.root
  root2 := Elkies28.K28R024.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4911, by decide⟩ ⟨4912, by decide⟩ ⟨4913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134450) = [(4911, 2), (4912, 2), (4913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum094 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum095 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum096 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum094 (mem024 Elkies28.K28R024.datum094 hm0) ⟨4911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum095 (mem024 Elkies28.K28R024.datum095 hm1) ⟨4912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum096 (mem024 Elkies28.K28R024.datum096 hm2) ⟨4913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134450

namespace Row134451
local instance : Fact (Nat.Prime 48539) := ⟨Elkies28.K28R024.datum097.prime⟩
noncomputable def split : SplitData 48539 where
  t0 := Elkies28.K28R024.datum097.translatedRoot
  t1 := Elkies28.K28R024.datum098.translatedRoot
  t2 := Elkies28.K28R024.datum099.translatedRoot
  exponent := Elkies28.K28R024.datum097.exponent
  root0 := Elkies28.K28R024.datum097.root
  root1 := Elkies28.K28R024.datum098.root
  root2 := Elkies28.K28R024.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4914, by decide⟩ ⟨4915, by decide⟩ ⟨4916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134451) = [(4914, 2), (4915, 2), (4916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum097 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum098 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum099 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum097 (mem024 Elkies28.K28R024.datum097 hm0) ⟨4914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum098 (mem024 Elkies28.K28R024.datum098 hm1) ⟨4915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum099 (mem024 Elkies28.K28R024.datum099 hm2) ⟨4916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134451

namespace Row134452
local instance : Fact (Nat.Prime 48571) := ⟨Elkies28.K28R024.datum101.prime⟩
noncomputable def split : SplitData 48571 where
  t0 := Elkies28.K28R024.datum101.translatedRoot
  t1 := Elkies28.K28R024.datum102.translatedRoot
  t2 := Elkies28.K28R024.datum103.translatedRoot
  exponent := Elkies28.K28R024.datum101.exponent
  root0 := Elkies28.K28R024.datum101.root
  root1 := Elkies28.K28R024.datum102.root
  root2 := Elkies28.K28R024.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4918, by decide⟩ ⟨4919, by decide⟩ ⟨4920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134452) = [(4918, 2), (4919, 2), (4920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum101 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum102 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum103 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum101 (mem024 Elkies28.K28R024.datum101 hm0) ⟨4918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum102 (mem024 Elkies28.K28R024.datum102 hm1) ⟨4919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum103 (mem024 Elkies28.K28R024.datum103 hm2) ⟨4920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134452

namespace Row134453
local instance : Fact (Nat.Prime 48593) := ⟨Elkies28.K28R024.datum105.prime⟩
noncomputable def split : SplitData 48593 where
  t0 := Elkies28.K28R024.datum105.translatedRoot
  t1 := Elkies28.K28R024.datum106.translatedRoot
  t2 := Elkies28.K28R024.datum107.translatedRoot
  exponent := Elkies28.K28R024.datum105.exponent
  root0 := Elkies28.K28R024.datum105.root
  root1 := Elkies28.K28R024.datum106.root
  root2 := Elkies28.K28R024.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4922, by decide⟩ ⟨4923, by decide⟩ ⟨4924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134453) = [(4922, 2), (4923, 2), (4924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum105 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum106 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum107 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum105 (mem024 Elkies28.K28R024.datum105 hm0) ⟨4922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum106 (mem024 Elkies28.K28R024.datum106 hm1) ⟨4923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum107 (mem024 Elkies28.K28R024.datum107 hm2) ⟨4924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134453

namespace Row134454
local instance : Fact (Nat.Prime 48679) := ⟨Elkies28.K28R024.datum114.prime⟩
noncomputable def split : SplitData 48679 where
  t0 := Elkies28.K28R024.datum114.translatedRoot
  t1 := Elkies28.K28R024.datum115.translatedRoot
  t2 := Elkies28.K28R024.datum116.translatedRoot
  exponent := Elkies28.K28R024.datum114.exponent
  root0 := Elkies28.K28R024.datum114.root
  root1 := Elkies28.K28R024.datum115.root
  root2 := Elkies28.K28R024.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4931, by decide⟩ ⟨4932, by decide⟩ ⟨4933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134454) = [(4931, 2), (4932, 2), (4933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum114 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum115 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum116 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum114 (mem024 Elkies28.K28R024.datum114 hm0) ⟨4931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum115 (mem024 Elkies28.K28R024.datum115 hm1) ⟨4932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum116 (mem024 Elkies28.K28R024.datum116 hm2) ⟨4933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134454

namespace Row134455
local instance : Fact (Nat.Prime 48817) := ⟨Elkies28.K28R024.datum124.prime⟩
noncomputable def split : SplitData 48817 where
  t0 := Elkies28.K28R024.datum124.translatedRoot
  t1 := Elkies28.K28R024.datum125.translatedRoot
  t2 := Elkies28.K28R024.datum126.translatedRoot
  exponent := Elkies28.K28R024.datum124.exponent
  root0 := Elkies28.K28R024.datum124.root
  root1 := Elkies28.K28R024.datum125.root
  root2 := Elkies28.K28R024.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4941, by decide⟩ ⟨4942, by decide⟩ ⟨4943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134455) = [(4941, 2), (4942, 2), (4943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum124 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum125 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum126 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum124 (mem024 Elkies28.K28R024.datum124 hm0) ⟨4941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum125 (mem024 Elkies28.K28R024.datum125 hm1) ⟨4942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum126 (mem024 Elkies28.K28R024.datum126 hm2) ⟨4943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134455

namespace Row134456
local instance : Fact (Nat.Prime 48889) := ⟨Elkies28.K28R024.datum132.prime⟩
noncomputable def split : SplitData 48889 where
  t0 := Elkies28.K28R024.datum132.translatedRoot
  t1 := Elkies28.K28R024.datum133.translatedRoot
  t2 := Elkies28.K28R024.datum134.translatedRoot
  exponent := Elkies28.K28R024.datum132.exponent
  root0 := Elkies28.K28R024.datum132.root
  root1 := Elkies28.K28R024.datum133.root
  root2 := Elkies28.K28R024.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4949, by decide⟩ ⟨4950, by decide⟩ ⟨4951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134456) = [(4949, 2), (4950, 2), (4951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum132 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum133 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum134 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum132 (mem024 Elkies28.K28R024.datum132 hm0) ⟨4949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum133 (mem024 Elkies28.K28R024.datum133 hm1) ⟨4950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum134 (mem024 Elkies28.K28R024.datum134 hm2) ⟨4951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134456

namespace Row134457
local instance : Fact (Nat.Prime 48991) := ⟨Elkies28.K28R024.datum138.prime⟩
noncomputable def split : SplitData 48991 where
  t0 := Elkies28.K28R024.datum138.translatedRoot
  t1 := Elkies28.K28R024.datum139.translatedRoot
  t2 := Elkies28.K28R024.datum140.translatedRoot
  exponent := Elkies28.K28R024.datum138.exponent
  root0 := Elkies28.K28R024.datum138.root
  root1 := Elkies28.K28R024.datum139.root
  root2 := Elkies28.K28R024.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4955, by decide⟩ ⟨4956, by decide⟩ ⟨4957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134457) = [(4955, 2), (4956, 2), (4957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum138 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum139 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum140 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum138 (mem024 Elkies28.K28R024.datum138 hm0) ⟨4955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum139 (mem024 Elkies28.K28R024.datum139 hm1) ⟨4956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum140 (mem024 Elkies28.K28R024.datum140 hm2) ⟨4957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134457

namespace Row134458
local instance : Fact (Nat.Prime 49033) := ⟨Elkies28.K28R024.datum143.prime⟩
noncomputable def split : SplitData 49033 where
  t0 := Elkies28.K28R024.datum143.translatedRoot
  t1 := Elkies28.K28R024.datum144.translatedRoot
  t2 := Elkies28.K28R024.datum145.translatedRoot
  exponent := Elkies28.K28R024.datum143.exponent
  root0 := Elkies28.K28R024.datum143.root
  root1 := Elkies28.K28R024.datum144.root
  root2 := Elkies28.K28R024.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4960, by decide⟩ ⟨4961, by decide⟩ ⟨4962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134458) = [(4960, 2), (4961, 2), (4962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum143 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum144 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum145 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum143 (mem024 Elkies28.K28R024.datum143 hm0) ⟨4960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum144 (mem024 Elkies28.K28R024.datum144 hm1) ⟨4961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum145 (mem024 Elkies28.K28R024.datum145 hm2) ⟨4962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134458

namespace Row134459
local instance : Fact (Nat.Prime 49069) := ⟨Elkies28.K28R024.datum149.prime⟩
noncomputable def split : SplitData 49069 where
  t0 := Elkies28.K28R024.datum149.translatedRoot
  t1 := Elkies28.K28R024.datum150.translatedRoot
  t2 := Elkies28.K28R024.datum151.translatedRoot
  exponent := Elkies28.K28R024.datum149.exponent
  root0 := Elkies28.K28R024.datum149.root
  root1 := Elkies28.K28R024.datum150.root
  root2 := Elkies28.K28R024.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4966, by decide⟩ ⟨4967, by decide⟩ ⟨4968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134459) = [(4966, 2), (4967, 2), (4968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum149 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum150 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum151 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum149 (mem024 Elkies28.K28R024.datum149 hm0) ⟨4966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum150 (mem024 Elkies28.K28R024.datum150 hm1) ⟨4967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum151 (mem024 Elkies28.K28R024.datum151 hm2) ⟨4968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134459

namespace Row134460
local instance : Fact (Nat.Prime 49123) := ⟨Elkies28.K28R024.datum155.prime⟩
noncomputable def split : SplitData 49123 where
  t0 := Elkies28.K28R024.datum155.translatedRoot
  t1 := Elkies28.K28R024.datum156.translatedRoot
  t2 := Elkies28.K28R024.datum157.translatedRoot
  exponent := Elkies28.K28R024.datum155.exponent
  root0 := Elkies28.K28R024.datum155.root
  root1 := Elkies28.K28R024.datum156.root
  root2 := Elkies28.K28R024.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4972, by decide⟩ ⟨4973, by decide⟩ ⟨4974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134460) = [(4972, 2), (4973, 2), (4974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum155 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum156 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum157 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum155 (mem024 Elkies28.K28R024.datum155 hm0) ⟨4972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum156 (mem024 Elkies28.K28R024.datum156 hm1) ⟨4973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum157 (mem024 Elkies28.K28R024.datum157 hm2) ⟨4974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134460

namespace Row134461
local instance : Fact (Nat.Prime 49261) := ⟨Elkies28.K28R024.datum163.prime⟩
noncomputable def split : SplitData 49261 where
  t0 := Elkies28.K28R024.datum163.translatedRoot
  t1 := Elkies28.K28R024.datum164.translatedRoot
  t2 := Elkies28.K28R024.datum165.translatedRoot
  exponent := Elkies28.K28R024.datum163.exponent
  root0 := Elkies28.K28R024.datum163.root
  root1 := Elkies28.K28R024.datum164.root
  root2 := Elkies28.K28R024.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4980, by decide⟩ ⟨4981, by decide⟩ ⟨4982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134461) = [(4980, 2), (4981, 2), (4982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum163 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum164 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum165 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum163 (mem024 Elkies28.K28R024.datum163 hm0) ⟨4980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum164 (mem024 Elkies28.K28R024.datum164 hm1) ⟨4981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum165 (mem024 Elkies28.K28R024.datum165 hm2) ⟨4982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134461

namespace Row134462
local instance : Fact (Nat.Prime 49277) := ⟨Elkies28.K28R024.datum166.prime⟩
noncomputable def split : SplitData 49277 where
  t0 := Elkies28.K28R024.datum166.translatedRoot
  t1 := Elkies28.K28R024.datum167.translatedRoot
  t2 := Elkies28.K28R024.datum168.translatedRoot
  exponent := Elkies28.K28R024.datum166.exponent
  root0 := Elkies28.K28R024.datum166.root
  root1 := Elkies28.K28R024.datum167.root
  root2 := Elkies28.K28R024.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4983, by decide⟩ ⟨4984, by decide⟩ ⟨4985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134462) = [(4983, 2), (4984, 2), (4985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum166 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum167 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum168 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum166 (mem024 Elkies28.K28R024.datum166 hm0) ⟨4983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum167 (mem024 Elkies28.K28R024.datum167 hm1) ⟨4984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum168 (mem024 Elkies28.K28R024.datum168 hm2) ⟨4985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134462

namespace Row134463
local instance : Fact (Nat.Prime 49409) := ⟨Elkies28.K28R024.datum177.prime⟩
noncomputable def split : SplitData 49409 where
  t0 := Elkies28.K28R024.datum177.translatedRoot
  t1 := Elkies28.K28R024.datum178.translatedRoot
  t2 := Elkies28.K28R024.datum179.translatedRoot
  exponent := Elkies28.K28R024.datum177.exponent
  root0 := Elkies28.K28R024.datum177.root
  root1 := Elkies28.K28R024.datum178.root
  root2 := Elkies28.K28R024.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4994, by decide⟩ ⟨4995, by decide⟩ ⟨4996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134463) = [(4994, 2), (4995, 2), (4996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum177 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum178 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum179 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum177 (mem024 Elkies28.K28R024.datum177 hm0) ⟨4994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum178 (mem024 Elkies28.K28R024.datum178 hm1) ⟨4995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum179 (mem024 Elkies28.K28R024.datum179 hm2) ⟨4996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134463

namespace Row134464
local instance : Fact (Nat.Prime 49463) := ⟨Elkies28.K28R024.datum183.prime⟩
noncomputable def split : SplitData 49463 where
  t0 := Elkies28.K28R024.datum183.translatedRoot
  t1 := Elkies28.K28R024.datum184.translatedRoot
  t2 := Elkies28.K28R024.datum185.translatedRoot
  exponent := Elkies28.K28R024.datum183.exponent
  root0 := Elkies28.K28R024.datum183.root
  root1 := Elkies28.K28R024.datum184.root
  root2 := Elkies28.K28R024.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5000, by decide⟩ ⟨5001, by decide⟩ ⟨5002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134464) = [(5000, 2), (5001, 2), (5002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum183 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum184 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum185 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum183 (mem025 Elkies28.K28R024.datum183 hm0) ⟨5000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum184 (mem025 Elkies28.K28R024.datum184 hm1) ⟨5001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum185 (mem025 Elkies28.K28R024.datum185 hm2) ⟨5002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134464

namespace Row134465
local instance : Fact (Nat.Prime 49549) := ⟨Elkies28.K28R024.datum191.prime⟩
noncomputable def split : SplitData 49549 where
  t0 := Elkies28.K28R024.datum191.translatedRoot
  t1 := Elkies28.K28R024.datum192.translatedRoot
  t2 := Elkies28.K28R024.datum193.translatedRoot
  exponent := Elkies28.K28R024.datum191.exponent
  root0 := Elkies28.K28R024.datum191.root
  root1 := Elkies28.K28R024.datum192.root
  root2 := Elkies28.K28R024.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5008, by decide⟩ ⟨5009, by decide⟩ ⟨5010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134465) = [(5008, 2), (5009, 2), (5010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum191 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum192 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum193 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum191 (mem025 Elkies28.K28R024.datum191 hm0) ⟨5008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum192 (mem025 Elkies28.K28R024.datum192 hm1) ⟨5009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum193 (mem025 Elkies28.K28R024.datum193 hm2) ⟨5010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134465

namespace Row134466
local instance : Fact (Nat.Prime 49597) := ⟨Elkies28.K28R024.datum194.prime⟩
noncomputable def split : SplitData 49597 where
  t0 := Elkies28.K28R024.datum194.translatedRoot
  t1 := Elkies28.K28R024.datum195.translatedRoot
  t2 := Elkies28.K28R024.datum196.translatedRoot
  exponent := Elkies28.K28R024.datum194.exponent
  root0 := Elkies28.K28R024.datum194.root
  root1 := Elkies28.K28R024.datum195.root
  root2 := Elkies28.K28R024.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5011, by decide⟩ ⟨5012, by decide⟩ ⟨5013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134466) = [(5011, 2), (5012, 2), (5013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum194 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum195 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum196 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum194 (mem025 Elkies28.K28R024.datum194 hm0) ⟨5011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum195 (mem025 Elkies28.K28R024.datum195 hm1) ⟨5012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum196 (mem025 Elkies28.K28R024.datum196 hm2) ⟨5013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134466

namespace Row134467
local instance : Fact (Nat.Prime 49603) := ⟨Elkies28.K28R024.datum197.prime⟩
noncomputable def split : SplitData 49603 where
  t0 := Elkies28.K28R024.datum197.translatedRoot
  t1 := Elkies28.K28R024.datum198.translatedRoot
  t2 := Elkies28.K28R024.datum199.translatedRoot
  exponent := Elkies28.K28R024.datum197.exponent
  root0 := Elkies28.K28R024.datum197.root
  root1 := Elkies28.K28R024.datum198.root
  root2 := Elkies28.K28R024.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5014, by decide⟩ ⟨5015, by decide⟩ ⟨5016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134467) = [(5014, 2), (5015, 2), (5016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum197 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum198 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum199 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum197 (mem025 Elkies28.K28R024.datum197 hm0) ⟨5014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum198 (mem025 Elkies28.K28R024.datum198 hm1) ⟨5015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum199 (mem025 Elkies28.K28R024.datum199 hm2) ⟨5016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134467

namespace Row134468
local instance : Fact (Nat.Prime 49627) := ⟨Elkies28.K28R025.datum000.prime⟩
noncomputable def split : SplitData 49627 where
  t0 := Elkies28.K28R025.datum000.translatedRoot
  t1 := Elkies28.K28R025.datum001.translatedRoot
  t2 := Elkies28.K28R025.datum002.translatedRoot
  exponent := Elkies28.K28R025.datum000.exponent
  root0 := Elkies28.K28R025.datum000.root
  root1 := Elkies28.K28R025.datum001.root
  root2 := Elkies28.K28R025.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5017, by decide⟩ ⟨5018, by decide⟩ ⟨5019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134468) = [(5017, 2), (5018, 2), (5019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum000 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum001 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum002 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum000 (mem025 Elkies28.K28R025.datum000 hm0) ⟨5017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum001 (mem025 Elkies28.K28R025.datum001 hm1) ⟨5018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum002 (mem025 Elkies28.K28R025.datum002 hm2) ⟨5019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134468

namespace Row134469
local instance : Fact (Nat.Prime 49663) := ⟨Elkies28.K28R025.datum003.prime⟩
noncomputable def split : SplitData 49663 where
  t0 := Elkies28.K28R025.datum003.translatedRoot
  t1 := Elkies28.K28R025.datum004.translatedRoot
  t2 := Elkies28.K28R025.datum005.translatedRoot
  exponent := Elkies28.K28R025.datum003.exponent
  root0 := Elkies28.K28R025.datum003.root
  root1 := Elkies28.K28R025.datum004.root
  root2 := Elkies28.K28R025.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5020, by decide⟩ ⟨5021, by decide⟩ ⟨5022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134469) = [(5020, 2), (5021, 2), (5022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum003 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum004 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum005 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum003 (mem025 Elkies28.K28R025.datum003 hm0) ⟨5020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum004 (mem025 Elkies28.K28R025.datum004 hm1) ⟨5021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum005 (mem025 Elkies28.K28R025.datum005 hm2) ⟨5022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134469

namespace Row134470
local instance : Fact (Nat.Prime 49711) := ⟨Elkies28.K28R025.datum009.prime⟩
noncomputable def split : SplitData 49711 where
  t0 := Elkies28.K28R025.datum009.translatedRoot
  t1 := Elkies28.K28R025.datum010.translatedRoot
  t2 := Elkies28.K28R025.datum011.translatedRoot
  exponent := Elkies28.K28R025.datum009.exponent
  root0 := Elkies28.K28R025.datum009.root
  root1 := Elkies28.K28R025.datum010.root
  root2 := Elkies28.K28R025.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5026, by decide⟩ ⟨5027, by decide⟩ ⟨5028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134470) = [(5026, 2), (5027, 2), (5028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum009 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum010 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum011 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum009 (mem025 Elkies28.K28R025.datum009 hm0) ⟨5026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum010 (mem025 Elkies28.K28R025.datum010 hm1) ⟨5027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum011 (mem025 Elkies28.K28R025.datum011 hm2) ⟨5028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134470

namespace Row134471
local instance : Fact (Nat.Prime 49801) := ⟨Elkies28.K28R025.datum015.prime⟩
noncomputable def split : SplitData 49801 where
  t0 := Elkies28.K28R025.datum015.translatedRoot
  t1 := Elkies28.K28R025.datum016.translatedRoot
  t2 := Elkies28.K28R025.datum017.translatedRoot
  exponent := Elkies28.K28R025.datum015.exponent
  root0 := Elkies28.K28R025.datum015.root
  root1 := Elkies28.K28R025.datum016.root
  root2 := Elkies28.K28R025.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5032, by decide⟩ ⟨5033, by decide⟩ ⟨5034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134471) = [(5032, 2), (5033, 2), (5034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum015 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum016 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum017 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum015 (mem025 Elkies28.K28R025.datum015 hm0) ⟨5032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum016 (mem025 Elkies28.K28R025.datum016 hm1) ⟨5033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum017 (mem025 Elkies28.K28R025.datum017 hm2) ⟨5034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134471

namespace Row134472
local instance : Fact (Nat.Prime 49807) := ⟨Elkies28.K28R025.datum018.prime⟩
noncomputable def split : SplitData 49807 where
  t0 := Elkies28.K28R025.datum018.translatedRoot
  t1 := Elkies28.K28R025.datum019.translatedRoot
  t2 := Elkies28.K28R025.datum020.translatedRoot
  exponent := Elkies28.K28R025.datum018.exponent
  root0 := Elkies28.K28R025.datum018.root
  root1 := Elkies28.K28R025.datum019.root
  root2 := Elkies28.K28R025.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5035, by decide⟩ ⟨5036, by decide⟩ ⟨5037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134472) = [(5035, 2), (5036, 2), (5037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum018 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum019 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum020 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum018 (mem025 Elkies28.K28R025.datum018 hm0) ⟨5035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum019 (mem025 Elkies28.K28R025.datum019 hm1) ⟨5036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum020 (mem025 Elkies28.K28R025.datum020 hm2) ⟨5037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134472

namespace Row134473
local instance : Fact (Nat.Prime 49871) := ⟨Elkies28.K28R025.datum023.prime⟩
noncomputable def split : SplitData 49871 where
  t0 := Elkies28.K28R025.datum023.translatedRoot
  t1 := Elkies28.K28R025.datum024.translatedRoot
  t2 := Elkies28.K28R025.datum025.translatedRoot
  exponent := Elkies28.K28R025.datum023.exponent
  root0 := Elkies28.K28R025.datum023.root
  root1 := Elkies28.K28R025.datum024.root
  root2 := Elkies28.K28R025.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5040, by decide⟩ ⟨5041, by decide⟩ ⟨5042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134473) = [(5040, 2), (5041, 2), (5042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum023 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum024 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum025 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum023 (mem025 Elkies28.K28R025.datum023 hm0) ⟨5040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum024 (mem025 Elkies28.K28R025.datum024 hm1) ⟨5041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum025 (mem025 Elkies28.K28R025.datum025 hm2) ⟨5042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134473

namespace Row134474
local instance : Fact (Nat.Prime 49927) := ⟨Elkies28.K28R025.datum027.prime⟩
noncomputable def split : SplitData 49927 where
  t0 := Elkies28.K28R025.datum027.translatedRoot
  t1 := Elkies28.K28R025.datum028.translatedRoot
  t2 := Elkies28.K28R025.datum029.translatedRoot
  exponent := Elkies28.K28R025.datum027.exponent
  root0 := Elkies28.K28R025.datum027.root
  root1 := Elkies28.K28R025.datum028.root
  root2 := Elkies28.K28R025.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5044, by decide⟩ ⟨5045, by decide⟩ ⟨5046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134474) = [(5044, 2), (5045, 2), (5046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum027 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum028 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum029 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum027 (mem025 Elkies28.K28R025.datum027 hm0) ⟨5044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum028 (mem025 Elkies28.K28R025.datum028 hm1) ⟨5045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum029 (mem025 Elkies28.K28R025.datum029 hm2) ⟨5046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134474

namespace Row134475
local instance : Fact (Nat.Prime 49939) := ⟨Elkies28.K28R025.datum031.prime⟩
noncomputable def split : SplitData 49939 where
  t0 := Elkies28.K28R025.datum031.translatedRoot
  t1 := Elkies28.K28R025.datum032.translatedRoot
  t2 := Elkies28.K28R025.datum033.translatedRoot
  exponent := Elkies28.K28R025.datum031.exponent
  root0 := Elkies28.K28R025.datum031.root
  root1 := Elkies28.K28R025.datum032.root
  root2 := Elkies28.K28R025.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5048, by decide⟩ ⟨5049, by decide⟩ ⟨5050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134475) = [(5048, 2), (5049, 2), (5050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum031 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum032 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum033 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum031 (mem025 Elkies28.K28R025.datum031 hm0) ⟨5048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum032 (mem025 Elkies28.K28R025.datum032 hm1) ⟨5049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum033 (mem025 Elkies28.K28R025.datum033 hm2) ⟨5050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134475

namespace Row134476
local instance : Fact (Nat.Prime 49991) := ⟨Elkies28.K28R025.datum035.prime⟩
noncomputable def split : SplitData 49991 where
  t0 := Elkies28.K28R025.datum035.translatedRoot
  t1 := Elkies28.K28R025.datum036.translatedRoot
  t2 := Elkies28.K28R025.datum037.translatedRoot
  exponent := Elkies28.K28R025.datum035.exponent
  root0 := Elkies28.K28R025.datum035.root
  root1 := Elkies28.K28R025.datum036.root
  root2 := Elkies28.K28R025.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5052, by decide⟩ ⟨5053, by decide⟩ ⟨5054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134476) = [(5052, 2), (5053, 2), (5054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum035 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum036 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum037 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum035 (mem025 Elkies28.K28R025.datum035 hm0) ⟨5052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum036 (mem025 Elkies28.K28R025.datum036 hm1) ⟨5053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum037 (mem025 Elkies28.K28R025.datum037 hm2) ⟨5054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134476

namespace Row134477
local instance : Fact (Nat.Prime 49999) := ⟨Elkies28.K28R025.datum039.prime⟩
noncomputable def split : SplitData 49999 where
  t0 := Elkies28.K28R025.datum039.translatedRoot
  t1 := Elkies28.K28R025.datum040.translatedRoot
  t2 := Elkies28.K28R025.datum041.translatedRoot
  exponent := Elkies28.K28R025.datum039.exponent
  root0 := Elkies28.K28R025.datum039.root
  root1 := Elkies28.K28R025.datum040.root
  root2 := Elkies28.K28R025.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5056, by decide⟩ ⟨5057, by decide⟩ ⟨5058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134477) = [(5056, 2), (5057, 2), (5058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum039 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum040 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum041 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum039 (mem025 Elkies28.K28R025.datum039 hm0) ⟨5056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum040 (mem025 Elkies28.K28R025.datum040 hm1) ⟨5057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum041 (mem025 Elkies28.K28R025.datum041 hm2) ⟨5058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134477

namespace Row134478
local instance : Fact (Nat.Prime 50051) := ⟨Elkies28.K28R025.datum045.prime⟩
noncomputable def split : SplitData 50051 where
  t0 := Elkies28.K28R025.datum045.translatedRoot
  t1 := Elkies28.K28R025.datum046.translatedRoot
  t2 := Elkies28.K28R025.datum047.translatedRoot
  exponent := Elkies28.K28R025.datum045.exponent
  root0 := Elkies28.K28R025.datum045.root
  root1 := Elkies28.K28R025.datum046.root
  root2 := Elkies28.K28R025.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5062, by decide⟩ ⟨5063, by decide⟩ ⟨5064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134478) = [(5062, 2), (5063, 2), (5064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum045 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum046 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum047 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum045 (mem025 Elkies28.K28R025.datum045 hm0) ⟨5062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum046 (mem025 Elkies28.K28R025.datum046 hm1) ⟨5063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum047 (mem025 Elkies28.K28R025.datum047 hm2) ⟨5064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134478

namespace Row134479
local instance : Fact (Nat.Prime 50053) := ⟨Elkies28.K28R025.datum048.prime⟩
noncomputable def split : SplitData 50053 where
  t0 := Elkies28.K28R025.datum048.translatedRoot
  t1 := Elkies28.K28R025.datum049.translatedRoot
  t2 := Elkies28.K28R025.datum050.translatedRoot
  exponent := Elkies28.K28R025.datum048.exponent
  root0 := Elkies28.K28R025.datum048.root
  root1 := Elkies28.K28R025.datum049.root
  root2 := Elkies28.K28R025.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5065, by decide⟩ ⟨5066, by decide⟩ ⟨5067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134479) = [(5065, 2), (5066, 2), (5067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum048 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum049 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum050 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum048 (mem025 Elkies28.K28R025.datum048 hm0) ⟨5065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum049 (mem025 Elkies28.K28R025.datum049 hm1) ⟨5066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum050 (mem025 Elkies28.K28R025.datum050 hm2) ⟨5067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134479

namespace Row134480
local instance : Fact (Nat.Prime 50087) := ⟨Elkies28.K28R025.datum053.prime⟩
noncomputable def split : SplitData 50087 where
  t0 := Elkies28.K28R025.datum053.translatedRoot
  t1 := Elkies28.K28R025.datum054.translatedRoot
  t2 := Elkies28.K28R025.datum055.translatedRoot
  exponent := Elkies28.K28R025.datum053.exponent
  root0 := Elkies28.K28R025.datum053.root
  root1 := Elkies28.K28R025.datum054.root
  root2 := Elkies28.K28R025.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5070, by decide⟩ ⟨5071, by decide⟩ ⟨5072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134480) = [(5070, 2), (5071, 2), (5072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum053 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum054 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum055 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum053 (mem025 Elkies28.K28R025.datum053 hm0) ⟨5070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum054 (mem025 Elkies28.K28R025.datum054 hm1) ⟨5071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum055 (mem025 Elkies28.K28R025.datum055 hm2) ⟨5072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134480

namespace Row134481
local instance : Fact (Nat.Prime 50101) := ⟨Elkies28.K28R025.datum057.prime⟩
noncomputable def split : SplitData 50101 where
  t0 := Elkies28.K28R025.datum057.translatedRoot
  t1 := Elkies28.K28R025.datum058.translatedRoot
  t2 := Elkies28.K28R025.datum059.translatedRoot
  exponent := Elkies28.K28R025.datum057.exponent
  root0 := Elkies28.K28R025.datum057.root
  root1 := Elkies28.K28R025.datum058.root
  root2 := Elkies28.K28R025.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5074, by decide⟩ ⟨5075, by decide⟩ ⟨5076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134481) = [(5074, 2), (5075, 2), (5076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum057 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum058 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum059 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum057 (mem025 Elkies28.K28R025.datum057 hm0) ⟨5074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum058 (mem025 Elkies28.K28R025.datum058 hm1) ⟨5075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum059 (mem025 Elkies28.K28R025.datum059 hm2) ⟨5076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134481

namespace Row134482
local instance : Fact (Nat.Prime 50131) := ⟨Elkies28.K28R025.datum060.prime⟩
noncomputable def split : SplitData 50131 where
  t0 := Elkies28.K28R025.datum060.translatedRoot
  t1 := Elkies28.K28R025.datum061.translatedRoot
  t2 := Elkies28.K28R025.datum062.translatedRoot
  exponent := Elkies28.K28R025.datum060.exponent
  root0 := Elkies28.K28R025.datum060.root
  root1 := Elkies28.K28R025.datum061.root
  root2 := Elkies28.K28R025.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5077, by decide⟩ ⟨5078, by decide⟩ ⟨5079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134482) = [(5077, 2), (5078, 2), (5079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum060 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum061 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum062 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum060 (mem025 Elkies28.K28R025.datum060 hm0) ⟨5077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum061 (mem025 Elkies28.K28R025.datum061 hm1) ⟨5078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum062 (mem025 Elkies28.K28R025.datum062 hm2) ⟨5079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134482

namespace Row134483
local instance : Fact (Nat.Prime 50147) := ⟨Elkies28.K28R025.datum063.prime⟩
noncomputable def split : SplitData 50147 where
  t0 := Elkies28.K28R025.datum063.translatedRoot
  t1 := Elkies28.K28R025.datum064.translatedRoot
  t2 := Elkies28.K28R025.datum065.translatedRoot
  exponent := Elkies28.K28R025.datum063.exponent
  root0 := Elkies28.K28R025.datum063.root
  root1 := Elkies28.K28R025.datum064.root
  root2 := Elkies28.K28R025.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5080, by decide⟩ ⟨5081, by decide⟩ ⟨5082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134483) = [(5080, 2), (5081, 2), (5082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum063 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum064 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum065 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum063 (mem025 Elkies28.K28R025.datum063 hm0) ⟨5080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum064 (mem025 Elkies28.K28R025.datum064 hm1) ⟨5081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum065 (mem025 Elkies28.K28R025.datum065 hm2) ⟨5082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134483

namespace Row134484
local instance : Fact (Nat.Prime 50221) := ⟨Elkies28.K28R025.datum067.prime⟩
noncomputable def split : SplitData 50221 where
  t0 := Elkies28.K28R025.datum067.translatedRoot
  t1 := Elkies28.K28R025.datum068.translatedRoot
  t2 := Elkies28.K28R025.datum069.translatedRoot
  exponent := Elkies28.K28R025.datum067.exponent
  root0 := Elkies28.K28R025.datum067.root
  root1 := Elkies28.K28R025.datum068.root
  root2 := Elkies28.K28R025.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5084, by decide⟩ ⟨5085, by decide⟩ ⟨5086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134484) = [(5084, 2), (5085, 2), (5086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum067 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum068 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum069 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum067 (mem025 Elkies28.K28R025.datum067 hm0) ⟨5084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum068 (mem025 Elkies28.K28R025.datum068 hm1) ⟨5085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum069 (mem025 Elkies28.K28R025.datum069 hm2) ⟨5086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134484

namespace Row134485
local instance : Fact (Nat.Prime 50227) := ⟨Elkies28.K28R025.datum070.prime⟩
noncomputable def split : SplitData 50227 where
  t0 := Elkies28.K28R025.datum070.translatedRoot
  t1 := Elkies28.K28R025.datum071.translatedRoot
  t2 := Elkies28.K28R025.datum072.translatedRoot
  exponent := Elkies28.K28R025.datum070.exponent
  root0 := Elkies28.K28R025.datum070.root
  root1 := Elkies28.K28R025.datum071.root
  root2 := Elkies28.K28R025.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5087, by decide⟩ ⟨5088, by decide⟩ ⟨5089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134485) = [(5087, 2), (5088, 2), (5089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum070 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum071 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum072 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum070 (mem025 Elkies28.K28R025.datum070 hm0) ⟨5087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum071 (mem025 Elkies28.K28R025.datum071 hm1) ⟨5088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum072 (mem025 Elkies28.K28R025.datum072 hm2) ⟨5089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134485

namespace Row134486
local instance : Fact (Nat.Prime 50231) := ⟨Elkies28.K28R025.datum073.prime⟩
noncomputable def split : SplitData 50231 where
  t0 := Elkies28.K28R025.datum073.translatedRoot
  t1 := Elkies28.K28R025.datum074.translatedRoot
  t2 := Elkies28.K28R025.datum075.translatedRoot
  exponent := Elkies28.K28R025.datum073.exponent
  root0 := Elkies28.K28R025.datum073.root
  root1 := Elkies28.K28R025.datum074.root
  root2 := Elkies28.K28R025.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5090, by decide⟩ ⟨5091, by decide⟩ ⟨5092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134486) = [(5090, 2), (5091, 2), (5092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum073 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum074 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum075 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum073 (mem025 Elkies28.K28R025.datum073 hm0) ⟨5090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum074 (mem025 Elkies28.K28R025.datum074 hm1) ⟨5091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum075 (mem025 Elkies28.K28R025.datum075 hm2) ⟨5092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134486

namespace Row134487
local instance : Fact (Nat.Prime 50263) := ⟨Elkies28.K28R025.datum076.prime⟩
noncomputable def split : SplitData 50263 where
  t0 := Elkies28.K28R025.datum076.translatedRoot
  t1 := Elkies28.K28R025.datum077.translatedRoot
  t2 := Elkies28.K28R025.datum078.translatedRoot
  exponent := Elkies28.K28R025.datum076.exponent
  root0 := Elkies28.K28R025.datum076.root
  root1 := Elkies28.K28R025.datum077.root
  root2 := Elkies28.K28R025.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5093, by decide⟩ ⟨5094, by decide⟩ ⟨5095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134487) = [(5093, 2), (5094, 2), (5095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum076 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum077 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum078 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum076 (mem025 Elkies28.K28R025.datum076 hm0) ⟨5093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum077 (mem025 Elkies28.K28R025.datum077 hm1) ⟨5094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum078 (mem025 Elkies28.K28R025.datum078 hm2) ⟨5095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134487

namespace Row134488
local instance : Fact (Nat.Prime 50321) := ⟨Elkies28.K28R025.datum081.prime⟩
noncomputable def split : SplitData 50321 where
  t0 := Elkies28.K28R025.datum081.translatedRoot
  t1 := Elkies28.K28R025.datum082.translatedRoot
  t2 := Elkies28.K28R025.datum083.translatedRoot
  exponent := Elkies28.K28R025.datum081.exponent
  root0 := Elkies28.K28R025.datum081.root
  root1 := Elkies28.K28R025.datum082.root
  root2 := Elkies28.K28R025.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5098, by decide⟩ ⟨5099, by decide⟩ ⟨5100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134488) = [(5098, 2), (5099, 2), (5100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum081 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum082 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum083 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum081 (mem025 Elkies28.K28R025.datum081 hm0) ⟨5098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum082 (mem025 Elkies28.K28R025.datum082 hm1) ⟨5099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum083 (mem025 Elkies28.K28R025.datum083 hm2) ⟨5100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134488

namespace Row134489
local instance : Fact (Nat.Prime 50363) := ⟨Elkies28.K28R025.datum086.prime⟩
noncomputable def split : SplitData 50363 where
  t0 := Elkies28.K28R025.datum086.translatedRoot
  t1 := Elkies28.K28R025.datum087.translatedRoot
  t2 := Elkies28.K28R025.datum088.translatedRoot
  exponent := Elkies28.K28R025.datum086.exponent
  root0 := Elkies28.K28R025.datum086.root
  root1 := Elkies28.K28R025.datum087.root
  root2 := Elkies28.K28R025.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5103, by decide⟩ ⟨5104, by decide⟩ ⟨5105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134489) = [(5103, 2), (5104, 2), (5105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum086 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum087 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum088 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum086 (mem025 Elkies28.K28R025.datum086 hm0) ⟨5103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum087 (mem025 Elkies28.K28R025.datum087 hm1) ⟨5104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum088 (mem025 Elkies28.K28R025.datum088 hm2) ⟨5105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134489

namespace Row134490
local instance : Fact (Nat.Prime 50377) := ⟨Elkies28.K28R025.datum089.prime⟩
noncomputable def split : SplitData 50377 where
  t0 := Elkies28.K28R025.datum089.translatedRoot
  t1 := Elkies28.K28R025.datum090.translatedRoot
  t2 := Elkies28.K28R025.datum091.translatedRoot
  exponent := Elkies28.K28R025.datum089.exponent
  root0 := Elkies28.K28R025.datum089.root
  root1 := Elkies28.K28R025.datum090.root
  root2 := Elkies28.K28R025.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5106, by decide⟩ ⟨5107, by decide⟩ ⟨5108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134490) = [(5106, 2), (5107, 2), (5108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum089 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum090 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum091 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum089 (mem025 Elkies28.K28R025.datum089 hm0) ⟨5106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum090 (mem025 Elkies28.K28R025.datum090 hm1) ⟨5107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum091 (mem025 Elkies28.K28R025.datum091 hm2) ⟨5108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134490

namespace Row134491
local instance : Fact (Nat.Prime 50383) := ⟨Elkies28.K28R025.datum092.prime⟩
noncomputable def split : SplitData 50383 where
  t0 := Elkies28.K28R025.datum092.translatedRoot
  t1 := Elkies28.K28R025.datum093.translatedRoot
  t2 := Elkies28.K28R025.datum094.translatedRoot
  exponent := Elkies28.K28R025.datum092.exponent
  root0 := Elkies28.K28R025.datum092.root
  root1 := Elkies28.K28R025.datum093.root
  root2 := Elkies28.K28R025.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5109, by decide⟩ ⟨5110, by decide⟩ ⟨5111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134491) = [(5109, 2), (5110, 2), (5111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum092 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum093 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum094 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum092 (mem025 Elkies28.K28R025.datum092 hm0) ⟨5109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum093 (mem025 Elkies28.K28R025.datum093 hm1) ⟨5110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum094 (mem025 Elkies28.K28R025.datum094 hm2) ⟨5111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134491

namespace Row134492
local instance : Fact (Nat.Prime 50441) := ⟨Elkies28.K28R025.datum099.prime⟩
noncomputable def split : SplitData 50441 where
  t0 := Elkies28.K28R025.datum099.translatedRoot
  t1 := Elkies28.K28R025.datum100.translatedRoot
  t2 := Elkies28.K28R025.datum101.translatedRoot
  exponent := Elkies28.K28R025.datum099.exponent
  root0 := Elkies28.K28R025.datum099.root
  root1 := Elkies28.K28R025.datum100.root
  root2 := Elkies28.K28R025.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5116, by decide⟩ ⟨5117, by decide⟩ ⟨5118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134492) = [(5116, 2), (5117, 2), (5118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum099 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum100 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum101 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum099 (mem025 Elkies28.K28R025.datum099 hm0) ⟨5116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum100 (mem025 Elkies28.K28R025.datum100 hm1) ⟨5117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum101 (mem025 Elkies28.K28R025.datum101 hm2) ⟨5118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134492

namespace Row134493
local instance : Fact (Nat.Prime 50527) := ⟨Elkies28.K28R025.datum104.prime⟩
noncomputable def split : SplitData 50527 where
  t0 := Elkies28.K28R025.datum104.translatedRoot
  t1 := Elkies28.K28R025.datum105.translatedRoot
  t2 := Elkies28.K28R025.datum106.translatedRoot
  exponent := Elkies28.K28R025.datum104.exponent
  root0 := Elkies28.K28R025.datum104.root
  root1 := Elkies28.K28R025.datum105.root
  root2 := Elkies28.K28R025.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5121, by decide⟩ ⟨5122, by decide⟩ ⟨5123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134493) = [(5121, 2), (5122, 2), (5123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum104 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum105 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum106 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum104 (mem025 Elkies28.K28R025.datum104 hm0) ⟨5121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum105 (mem025 Elkies28.K28R025.datum105 hm1) ⟨5122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum106 (mem025 Elkies28.K28R025.datum106 hm2) ⟨5123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134493

namespace Row134494
local instance : Fact (Nat.Prime 50543) := ⟨Elkies28.K28R025.datum108.prime⟩
noncomputable def split : SplitData 50543 where
  t0 := Elkies28.K28R025.datum108.translatedRoot
  t1 := Elkies28.K28R025.datum109.translatedRoot
  t2 := Elkies28.K28R025.datum110.translatedRoot
  exponent := Elkies28.K28R025.datum108.exponent
  root0 := Elkies28.K28R025.datum108.root
  root1 := Elkies28.K28R025.datum109.root
  root2 := Elkies28.K28R025.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5125, by decide⟩ ⟨5126, by decide⟩ ⟨5127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134494) = [(5125, 2), (5126, 2), (5127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum108 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum109 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum110 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum108 (mem025 Elkies28.K28R025.datum108 hm0) ⟨5125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum109 (mem025 Elkies28.K28R025.datum109 hm1) ⟨5126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum110 (mem025 Elkies28.K28R025.datum110 hm2) ⟨5127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134494

namespace Row134495
local instance : Fact (Nat.Prime 50651) := ⟨Elkies28.K28R025.datum115.prime⟩
noncomputable def split : SplitData 50651 where
  t0 := Elkies28.K28R025.datum115.translatedRoot
  t1 := Elkies28.K28R025.datum116.translatedRoot
  t2 := Elkies28.K28R025.datum117.translatedRoot
  exponent := Elkies28.K28R025.datum115.exponent
  root0 := Elkies28.K28R025.datum115.root
  root1 := Elkies28.K28R025.datum116.root
  root2 := Elkies28.K28R025.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5132, by decide⟩ ⟨5133, by decide⟩ ⟨5134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134495) = [(5132, 2), (5133, 2), (5134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum115 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum116 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum117 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum115 (mem025 Elkies28.K28R025.datum115 hm0) ⟨5132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum116 (mem025 Elkies28.K28R025.datum116 hm1) ⟨5133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum117 (mem025 Elkies28.K28R025.datum117 hm2) ⟨5134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134495

namespace Row134496
local instance : Fact (Nat.Prime 50683) := ⟨Elkies28.K28R025.datum119.prime⟩
noncomputable def split : SplitData 50683 where
  t0 := Elkies28.K28R025.datum119.translatedRoot
  t1 := Elkies28.K28R025.datum120.translatedRoot
  t2 := Elkies28.K28R025.datum121.translatedRoot
  exponent := Elkies28.K28R025.datum119.exponent
  root0 := Elkies28.K28R025.datum119.root
  root1 := Elkies28.K28R025.datum120.root
  root2 := Elkies28.K28R025.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5136, by decide⟩ ⟨5137, by decide⟩ ⟨5138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134496) = [(5136, 2), (5137, 2), (5138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum119 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum120 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum121 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum119 (mem025 Elkies28.K28R025.datum119 hm0) ⟨5136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum120 (mem025 Elkies28.K28R025.datum120 hm1) ⟨5137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum121 (mem025 Elkies28.K28R025.datum121 hm2) ⟨5138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134496

namespace Row134497
local instance : Fact (Nat.Prime 50741) := ⟨Elkies28.K28R025.datum122.prime⟩
noncomputable def split : SplitData 50741 where
  t0 := Elkies28.K28R025.datum122.translatedRoot
  t1 := Elkies28.K28R025.datum123.translatedRoot
  t2 := Elkies28.K28R025.datum124.translatedRoot
  exponent := Elkies28.K28R025.datum122.exponent
  root0 := Elkies28.K28R025.datum122.root
  root1 := Elkies28.K28R025.datum123.root
  root2 := Elkies28.K28R025.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5139, by decide⟩ ⟨5140, by decide⟩ ⟨5141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134497) = [(5139, 2), (5140, 2), (5141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum122 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum123 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum124 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum122 (mem025 Elkies28.K28R025.datum122 hm0) ⟨5139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum123 (mem025 Elkies28.K28R025.datum123 hm1) ⟨5140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum124 (mem025 Elkies28.K28R025.datum124 hm2) ⟨5141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134497

namespace Row134498
local instance : Fact (Nat.Prime 50777) := ⟨Elkies28.K28R025.datum126.prime⟩
noncomputable def split : SplitData 50777 where
  t0 := Elkies28.K28R025.datum126.translatedRoot
  t1 := Elkies28.K28R025.datum127.translatedRoot
  t2 := Elkies28.K28R025.datum128.translatedRoot
  exponent := Elkies28.K28R025.datum126.exponent
  root0 := Elkies28.K28R025.datum126.root
  root1 := Elkies28.K28R025.datum127.root
  root2 := Elkies28.K28R025.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5143, by decide⟩ ⟨5144, by decide⟩ ⟨5145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134498) = [(5143, 2), (5144, 2), (5145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum126 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum127 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum128 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum126 (mem025 Elkies28.K28R025.datum126 hm0) ⟨5143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum127 (mem025 Elkies28.K28R025.datum127 hm1) ⟨5144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum128 (mem025 Elkies28.K28R025.datum128 hm2) ⟨5145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134498

namespace Row134499
local instance : Fact (Nat.Prime 50893) := ⟨Elkies28.K28R025.datum136.prime⟩
noncomputable def split : SplitData 50893 where
  t0 := Elkies28.K28R025.datum136.translatedRoot
  t1 := Elkies28.K28R025.datum137.translatedRoot
  t2 := Elkies28.K28R025.datum138.translatedRoot
  exponent := Elkies28.K28R025.datum136.exponent
  root0 := Elkies28.K28R025.datum136.root
  root1 := Elkies28.K28R025.datum137.root
  root2 := Elkies28.K28R025.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5153, by decide⟩ ⟨5154, by decide⟩ ⟨5155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134499) = [(5153, 2), (5154, 2), (5155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum136 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum137 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum138 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum136 (mem025 Elkies28.K28R025.datum136 hm0) ⟨5153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum137 (mem025 Elkies28.K28R025.datum137 hm1) ⟨5154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum138 (mem025 Elkies28.K28R025.datum138 hm2) ⟨5155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134499

namespace Row134500
local instance : Fact (Nat.Prime 50957) := ⟨Elkies28.K28R025.datum143.prime⟩
noncomputable def split : SplitData 50957 where
  t0 := Elkies28.K28R025.datum143.translatedRoot
  t1 := Elkies28.K28R025.datum144.translatedRoot
  t2 := Elkies28.K28R025.datum145.translatedRoot
  exponent := Elkies28.K28R025.datum143.exponent
  root0 := Elkies28.K28R025.datum143.root
  root1 := Elkies28.K28R025.datum144.root
  root2 := Elkies28.K28R025.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5160, by decide⟩ ⟨5161, by decide⟩ ⟨5162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134500) = [(5160, 2), (5161, 2), (5162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum143 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum144 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum145 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum143 (mem025 Elkies28.K28R025.datum143 hm0) ⟨5160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum144 (mem025 Elkies28.K28R025.datum144 hm1) ⟨5161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum145 (mem025 Elkies28.K28R025.datum145 hm2) ⟨5162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134500

namespace Row134501
local instance : Fact (Nat.Prime 50971) := ⟨Elkies28.K28R025.datum146.prime⟩
noncomputable def split : SplitData 50971 where
  t0 := Elkies28.K28R025.datum146.translatedRoot
  t1 := Elkies28.K28R025.datum147.translatedRoot
  t2 := Elkies28.K28R025.datum148.translatedRoot
  exponent := Elkies28.K28R025.datum146.exponent
  root0 := Elkies28.K28R025.datum146.root
  root1 := Elkies28.K28R025.datum147.root
  root2 := Elkies28.K28R025.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5163, by decide⟩ ⟨5164, by decide⟩ ⟨5165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134501) = [(5163, 2), (5164, 2), (5165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum146 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum147 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum148 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum146 (mem025 Elkies28.K28R025.datum146 hm0) ⟨5163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum147 (mem025 Elkies28.K28R025.datum147 hm1) ⟨5164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum148 (mem025 Elkies28.K28R025.datum148 hm2) ⟨5165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134501

namespace Row134502
local instance : Fact (Nat.Prime 51071) := ⟨Elkies28.K28R025.datum155.prime⟩
noncomputable def split : SplitData 51071 where
  t0 := Elkies28.K28R025.datum155.translatedRoot
  t1 := Elkies28.K28R025.datum156.translatedRoot
  t2 := Elkies28.K28R025.datum157.translatedRoot
  exponent := Elkies28.K28R025.datum155.exponent
  root0 := Elkies28.K28R025.datum155.root
  root1 := Elkies28.K28R025.datum156.root
  root2 := Elkies28.K28R025.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5172, by decide⟩ ⟨5173, by decide⟩ ⟨5174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134502) = [(5172, 2), (5173, 2), (5174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum155 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum156 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum157 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum155 (mem025 Elkies28.K28R025.datum155 hm0) ⟨5172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum156 (mem025 Elkies28.K28R025.datum156 hm1) ⟨5173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum157 (mem025 Elkies28.K28R025.datum157 hm2) ⟨5174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134502

namespace Row134503
local instance : Fact (Nat.Prime 51157) := ⟨Elkies28.K28R025.datum160.prime⟩
noncomputable def split : SplitData 51157 where
  t0 := Elkies28.K28R025.datum160.translatedRoot
  t1 := Elkies28.K28R025.datum161.translatedRoot
  t2 := Elkies28.K28R025.datum162.translatedRoot
  exponent := Elkies28.K28R025.datum160.exponent
  root0 := Elkies28.K28R025.datum160.root
  root1 := Elkies28.K28R025.datum161.root
  root2 := Elkies28.K28R025.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5177, by decide⟩ ⟨5178, by decide⟩ ⟨5179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134503) = [(5177, 2), (5178, 2), (5179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum160 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum161 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum162 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum160 (mem025 Elkies28.K28R025.datum160 hm0) ⟨5177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum161 (mem025 Elkies28.K28R025.datum161 hm1) ⟨5178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum162 (mem025 Elkies28.K28R025.datum162 hm2) ⟨5179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134503

namespace Row134504
local instance : Fact (Nat.Prime 51199) := ⟨Elkies28.K28R025.datum164.prime⟩
noncomputable def split : SplitData 51199 where
  t0 := Elkies28.K28R025.datum164.translatedRoot
  t1 := Elkies28.K28R025.datum165.translatedRoot
  t2 := Elkies28.K28R025.datum166.translatedRoot
  exponent := Elkies28.K28R025.datum164.exponent
  root0 := Elkies28.K28R025.datum164.root
  root1 := Elkies28.K28R025.datum165.root
  root2 := Elkies28.K28R025.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5181, by decide⟩ ⟨5182, by decide⟩ ⟨5183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134504) = [(5181, 2), (5182, 2), (5183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum164 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum165 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum166 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum164 (mem025 Elkies28.K28R025.datum164 hm0) ⟨5181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum165 (mem025 Elkies28.K28R025.datum165 hm1) ⟨5182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum166 (mem025 Elkies28.K28R025.datum166 hm2) ⟨5183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134504

namespace Row134505
local instance : Fact (Nat.Prime 51347) := ⟨Elkies28.K28R025.datum174.prime⟩
noncomputable def split : SplitData 51347 where
  t0 := Elkies28.K28R025.datum174.translatedRoot
  t1 := Elkies28.K28R025.datum175.translatedRoot
  t2 := Elkies28.K28R025.datum176.translatedRoot
  exponent := Elkies28.K28R025.datum174.exponent
  root0 := Elkies28.K28R025.datum174.root
  root1 := Elkies28.K28R025.datum175.root
  root2 := Elkies28.K28R025.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5191, by decide⟩ ⟨5192, by decide⟩ ⟨5193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134505) = [(5191, 2), (5192, 2), (5193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum174 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum175 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum176 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum174 (mem025 Elkies28.K28R025.datum174 hm0) ⟨5191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum175 (mem025 Elkies28.K28R025.datum175 hm1) ⟨5192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum176 (mem025 Elkies28.K28R025.datum176 hm2) ⟨5193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134505

namespace Row134506
local instance : Fact (Nat.Prime 51413) := ⟨Elkies28.K28R025.datum180.prime⟩
noncomputable def split : SplitData 51413 where
  t0 := Elkies28.K28R025.datum180.translatedRoot
  t1 := Elkies28.K28R025.datum181.translatedRoot
  t2 := Elkies28.K28R025.datum182.translatedRoot
  exponent := Elkies28.K28R025.datum180.exponent
  root0 := Elkies28.K28R025.datum180.root
  root1 := Elkies28.K28R025.datum181.root
  root2 := Elkies28.K28R025.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5197, by decide⟩ ⟨5198, by decide⟩ ⟨5199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134506) = [(5197, 2), (5198, 2), (5199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum180 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum181 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum182 ∈ Elkies28.K28C025.rawData := by simp [Elkies28.K28C025.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum180 (mem025 Elkies28.K28R025.datum180 hm0) ⟨5197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum181 (mem025 Elkies28.K28R025.datum181 hm1) ⟨5198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum182 (mem025 Elkies28.K28R025.datum182 hm2) ⟨5199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134506

namespace Row134507
local instance : Fact (Nat.Prime 51431) := ⟨Elkies28.K28R025.datum183.prime⟩
noncomputable def split : SplitData 51431 where
  t0 := Elkies28.K28R025.datum183.translatedRoot
  t1 := Elkies28.K28R025.datum184.translatedRoot
  t2 := Elkies28.K28R025.datum185.translatedRoot
  exponent := Elkies28.K28R025.datum183.exponent
  root0 := Elkies28.K28R025.datum183.root
  root1 := Elkies28.K28R025.datum184.root
  root2 := Elkies28.K28R025.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5200, by decide⟩ ⟨5201, by decide⟩ ⟨5202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134507) = [(5200, 2), (5201, 2), (5202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum183 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum184 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum185 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum183 (mem026 Elkies28.K28R025.datum183 hm0) ⟨5200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum184 (mem026 Elkies28.K28R025.datum184 hm1) ⟨5201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum185 (mem026 Elkies28.K28R025.datum185 hm2) ⟨5202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134507

namespace Row134508
local instance : Fact (Nat.Prime 51517) := ⟨Elkies28.K28R025.datum194.prime⟩
noncomputable def split : SplitData 51517 where
  t0 := Elkies28.K28R025.datum194.translatedRoot
  t1 := Elkies28.K28R025.datum195.translatedRoot
  t2 := Elkies28.K28R025.datum196.translatedRoot
  exponent := Elkies28.K28R025.datum194.exponent
  root0 := Elkies28.K28R025.datum194.root
  root1 := Elkies28.K28R025.datum195.root
  root2 := Elkies28.K28R025.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5211, by decide⟩ ⟨5212, by decide⟩ ⟨5213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134508) = [(5211, 2), (5212, 2), (5213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum194 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum195 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum196 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum194 (mem026 Elkies28.K28R025.datum194 hm0) ⟨5211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum195 (mem026 Elkies28.K28R025.datum195 hm1) ⟨5212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum196 (mem026 Elkies28.K28R025.datum196 hm2) ⟨5213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134508

namespace Row134509
local instance : Fact (Nat.Prime 51539) := ⟨Elkies28.K28R025.datum197.prime⟩
noncomputable def split : SplitData 51539 where
  t0 := Elkies28.K28R025.datum197.translatedRoot
  t1 := Elkies28.K28R025.datum198.translatedRoot
  t2 := Elkies28.K28R025.datum199.translatedRoot
  exponent := Elkies28.K28R025.datum197.exponent
  root0 := Elkies28.K28R025.datum197.root
  root1 := Elkies28.K28R025.datum198.root
  root2 := Elkies28.K28R025.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5214, by decide⟩ ⟨5215, by decide⟩ ⟨5216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134509) = [(5214, 2), (5215, 2), (5216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum197 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum198 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R025.datum199 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R025.datum197 (mem026 Elkies28.K28R025.datum197 hm0) ⟨5214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum198 (mem026 Elkies28.K28R025.datum198 hm1) ⟨5215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R025.datum199 (mem026 Elkies28.K28R025.datum199 hm2) ⟨5216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134509

namespace Row134510
local instance : Fact (Nat.Prime 51563) := ⟨Elkies28.K28R026.datum000.prime⟩
noncomputable def split : SplitData 51563 where
  t0 := Elkies28.K28R026.datum000.translatedRoot
  t1 := Elkies28.K28R026.datum001.translatedRoot
  t2 := Elkies28.K28R026.datum002.translatedRoot
  exponent := Elkies28.K28R026.datum000.exponent
  root0 := Elkies28.K28R026.datum000.root
  root1 := Elkies28.K28R026.datum001.root
  root2 := Elkies28.K28R026.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5217, by decide⟩ ⟨5218, by decide⟩ ⟨5219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134510) = [(5217, 2), (5218, 2), (5219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum000 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum001 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum002 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum000 (mem026 Elkies28.K28R026.datum000 hm0) ⟨5217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum001 (mem026 Elkies28.K28R026.datum001 hm1) ⟨5218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum002 (mem026 Elkies28.K28R026.datum002 hm2) ⟨5219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134510

namespace Row134511
local instance : Fact (Nat.Prime 51581) := ⟨Elkies28.K28R026.datum003.prime⟩
noncomputable def split : SplitData 51581 where
  t0 := Elkies28.K28R026.datum003.translatedRoot
  t1 := Elkies28.K28R026.datum004.translatedRoot
  t2 := Elkies28.K28R026.datum005.translatedRoot
  exponent := Elkies28.K28R026.datum003.exponent
  root0 := Elkies28.K28R026.datum003.root
  root1 := Elkies28.K28R026.datum004.root
  root2 := Elkies28.K28R026.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5220, by decide⟩ ⟨5221, by decide⟩ ⟨5222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134511) = [(5220, 2), (5221, 2), (5222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum003 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum004 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum005 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum003 (mem026 Elkies28.K28R026.datum003 hm0) ⟨5220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum004 (mem026 Elkies28.K28R026.datum004 hm1) ⟨5221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum005 (mem026 Elkies28.K28R026.datum005 hm2) ⟨5222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134511

namespace Row134512
local instance : Fact (Nat.Prime 51599) := ⟨Elkies28.K28R026.datum006.prime⟩
noncomputable def split : SplitData 51599 where
  t0 := Elkies28.K28R026.datum006.translatedRoot
  t1 := Elkies28.K28R026.datum007.translatedRoot
  t2 := Elkies28.K28R026.datum008.translatedRoot
  exponent := Elkies28.K28R026.datum006.exponent
  root0 := Elkies28.K28R026.datum006.root
  root1 := Elkies28.K28R026.datum007.root
  root2 := Elkies28.K28R026.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5223, by decide⟩ ⟨5224, by decide⟩ ⟨5225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134512) = [(5223, 2), (5224, 2), (5225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum006 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum007 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum008 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum006 (mem026 Elkies28.K28R026.datum006 hm0) ⟨5223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum007 (mem026 Elkies28.K28R026.datum007 hm1) ⟨5224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum008 (mem026 Elkies28.K28R026.datum008 hm2) ⟨5225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134512

namespace Row134513
local instance : Fact (Nat.Prime 51691) := ⟨Elkies28.K28R026.datum014.prime⟩
noncomputable def split : SplitData 51691 where
  t0 := Elkies28.K28R026.datum014.translatedRoot
  t1 := Elkies28.K28R026.datum015.translatedRoot
  t2 := Elkies28.K28R026.datum016.translatedRoot
  exponent := Elkies28.K28R026.datum014.exponent
  root0 := Elkies28.K28R026.datum014.root
  root1 := Elkies28.K28R026.datum015.root
  root2 := Elkies28.K28R026.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5231, by decide⟩ ⟨5232, by decide⟩ ⟨5233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134513) = [(5231, 2), (5232, 2), (5233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum014 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum015 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum016 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum014 (mem026 Elkies28.K28R026.datum014 hm0) ⟨5231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum015 (mem026 Elkies28.K28R026.datum015 hm1) ⟨5232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum016 (mem026 Elkies28.K28R026.datum016 hm2) ⟨5233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134513

namespace Row134514
local instance : Fact (Nat.Prime 51829) := ⟨Elkies28.K28R026.datum024.prime⟩
noncomputable def split : SplitData 51829 where
  t0 := Elkies28.K28R026.datum024.translatedRoot
  t1 := Elkies28.K28R026.datum025.translatedRoot
  t2 := Elkies28.K28R026.datum026.translatedRoot
  exponent := Elkies28.K28R026.datum024.exponent
  root0 := Elkies28.K28R026.datum024.root
  root1 := Elkies28.K28R026.datum025.root
  root2 := Elkies28.K28R026.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5241, by decide⟩ ⟨5242, by decide⟩ ⟨5243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134514) = [(5241, 2), (5242, 2), (5243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum024 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum025 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum026 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum024 (mem026 Elkies28.K28R026.datum024 hm0) ⟨5241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum025 (mem026 Elkies28.K28R026.datum025 hm1) ⟨5242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum026 (mem026 Elkies28.K28R026.datum026 hm2) ⟨5243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134514

namespace Row134515
local instance : Fact (Nat.Prime 51893) := ⟨Elkies28.K28R026.datum029.prime⟩
noncomputable def split : SplitData 51893 where
  t0 := Elkies28.K28R026.datum029.translatedRoot
  t1 := Elkies28.K28R026.datum030.translatedRoot
  t2 := Elkies28.K28R026.datum031.translatedRoot
  exponent := Elkies28.K28R026.datum029.exponent
  root0 := Elkies28.K28R026.datum029.root
  root1 := Elkies28.K28R026.datum030.root
  root2 := Elkies28.K28R026.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5246, by decide⟩ ⟨5247, by decide⟩ ⟨5248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134515) = [(5246, 2), (5247, 2), (5248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum029 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum030 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum031 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum029 (mem026 Elkies28.K28R026.datum029 hm0) ⟨5246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum030 (mem026 Elkies28.K28R026.datum030 hm1) ⟨5247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum031 (mem026 Elkies28.K28R026.datum031 hm2) ⟨5248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134515

namespace Row134516
local instance : Fact (Nat.Prime 51913) := ⟨Elkies28.K28R026.datum034.prime⟩
noncomputable def split : SplitData 51913 where
  t0 := Elkies28.K28R026.datum034.translatedRoot
  t1 := Elkies28.K28R026.datum035.translatedRoot
  t2 := Elkies28.K28R026.datum036.translatedRoot
  exponent := Elkies28.K28R026.datum034.exponent
  root0 := Elkies28.K28R026.datum034.root
  root1 := Elkies28.K28R026.datum035.root
  root2 := Elkies28.K28R026.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5251, by decide⟩ ⟨5252, by decide⟩ ⟨5253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134516) = [(5251, 2), (5252, 2), (5253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum034 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum035 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum036 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum034 (mem026 Elkies28.K28R026.datum034 hm0) ⟨5251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum035 (mem026 Elkies28.K28R026.datum035 hm1) ⟨5252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum036 (mem026 Elkies28.K28R026.datum036 hm2) ⟨5253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134516

namespace Row134517
local instance : Fact (Nat.Prime 52051) := ⟨Elkies28.K28R026.datum042.prime⟩
noncomputable def split : SplitData 52051 where
  t0 := Elkies28.K28R026.datum042.translatedRoot
  t1 := Elkies28.K28R026.datum043.translatedRoot
  t2 := Elkies28.K28R026.datum044.translatedRoot
  exponent := Elkies28.K28R026.datum042.exponent
  root0 := Elkies28.K28R026.datum042.root
  root1 := Elkies28.K28R026.datum043.root
  root2 := Elkies28.K28R026.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5259, by decide⟩ ⟨5260, by decide⟩ ⟨5261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134517) = [(5259, 2), (5260, 2), (5261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum042 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum043 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum044 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum042 (mem026 Elkies28.K28R026.datum042 hm0) ⟨5259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum043 (mem026 Elkies28.K28R026.datum043 hm1) ⟨5260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum044 (mem026 Elkies28.K28R026.datum044 hm2) ⟨5261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134517

namespace Row134518
local instance : Fact (Nat.Prime 52127) := ⟨Elkies28.K28R026.datum051.prime⟩
noncomputable def split : SplitData 52127 where
  t0 := Elkies28.K28R026.datum051.translatedRoot
  t1 := Elkies28.K28R026.datum052.translatedRoot
  t2 := Elkies28.K28R026.datum053.translatedRoot
  exponent := Elkies28.K28R026.datum051.exponent
  root0 := Elkies28.K28R026.datum051.root
  root1 := Elkies28.K28R026.datum052.root
  root2 := Elkies28.K28R026.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5268, by decide⟩ ⟨5269, by decide⟩ ⟨5270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134518) = [(5268, 2), (5269, 2), (5270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum051 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum052 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum053 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum051 (mem026 Elkies28.K28R026.datum051 hm0) ⟨5268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum052 (mem026 Elkies28.K28R026.datum052 hm1) ⟨5269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum053 (mem026 Elkies28.K28R026.datum053 hm2) ⟨5270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134518

namespace Row134519
local instance : Fact (Nat.Prime 52201) := ⟨Elkies28.K28R026.datum057.prime⟩
noncomputable def split : SplitData 52201 where
  t0 := Elkies28.K28R026.datum057.translatedRoot
  t1 := Elkies28.K28R026.datum058.translatedRoot
  t2 := Elkies28.K28R026.datum059.translatedRoot
  exponent := Elkies28.K28R026.datum057.exponent
  root0 := Elkies28.K28R026.datum057.root
  root1 := Elkies28.K28R026.datum058.root
  root2 := Elkies28.K28R026.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5274, by decide⟩ ⟨5275, by decide⟩ ⟨5276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134519) = [(5274, 2), (5275, 2), (5276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum057 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum058 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum059 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum057 (mem026 Elkies28.K28R026.datum057 hm0) ⟨5274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum058 (mem026 Elkies28.K28R026.datum058 hm1) ⟨5275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum059 (mem026 Elkies28.K28R026.datum059 hm2) ⟨5276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134519

namespace Row134520
local instance : Fact (Nat.Prime 52249) := ⟨Elkies28.K28R026.datum061.prime⟩
noncomputable def split : SplitData 52249 where
  t0 := Elkies28.K28R026.datum061.translatedRoot
  t1 := Elkies28.K28R026.datum062.translatedRoot
  t2 := Elkies28.K28R026.datum063.translatedRoot
  exponent := Elkies28.K28R026.datum061.exponent
  root0 := Elkies28.K28R026.datum061.root
  root1 := Elkies28.K28R026.datum062.root
  root2 := Elkies28.K28R026.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5278, by decide⟩ ⟨5279, by decide⟩ ⟨5280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134520) = [(5278, 2), (5279, 2), (5280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum061 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum062 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum063 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum061 (mem026 Elkies28.K28R026.datum061 hm0) ⟨5278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum062 (mem026 Elkies28.K28R026.datum062 hm1) ⟨5279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum063 (mem026 Elkies28.K28R026.datum063 hm2) ⟨5280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134520

namespace Row134521
local instance : Fact (Nat.Prime 52291) := ⟨Elkies28.K28R026.datum066.prime⟩
noncomputable def split : SplitData 52291 where
  t0 := Elkies28.K28R026.datum066.translatedRoot
  t1 := Elkies28.K28R026.datum067.translatedRoot
  t2 := Elkies28.K28R026.datum068.translatedRoot
  exponent := Elkies28.K28R026.datum066.exponent
  root0 := Elkies28.K28R026.datum066.root
  root1 := Elkies28.K28R026.datum067.root
  root2 := Elkies28.K28R026.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5283, by decide⟩ ⟨5284, by decide⟩ ⟨5285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134521) = [(5283, 2), (5284, 2), (5285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum066 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum067 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum068 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum066 (mem026 Elkies28.K28R026.datum066 hm0) ⟨5283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum067 (mem026 Elkies28.K28R026.datum067 hm1) ⟨5284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum068 (mem026 Elkies28.K28R026.datum068 hm2) ⟨5285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134521

namespace Row134522
local instance : Fact (Nat.Prime 52541) := ⟨Elkies28.K28R026.datum080.prime⟩
noncomputable def split : SplitData 52541 where
  t0 := Elkies28.K28R026.datum080.translatedRoot
  t1 := Elkies28.K28R026.datum081.translatedRoot
  t2 := Elkies28.K28R026.datum082.translatedRoot
  exponent := Elkies28.K28R026.datum080.exponent
  root0 := Elkies28.K28R026.datum080.root
  root1 := Elkies28.K28R026.datum081.root
  root2 := Elkies28.K28R026.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5297, by decide⟩ ⟨5298, by decide⟩ ⟨5299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134522) = [(5297, 2), (5298, 2), (5299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum080 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum081 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum082 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum080 (mem026 Elkies28.K28R026.datum080 hm0) ⟨5297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum081 (mem026 Elkies28.K28R026.datum081 hm1) ⟨5298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum082 (mem026 Elkies28.K28R026.datum082 hm2) ⟨5299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134522

namespace Row134523
local instance : Fact (Nat.Prime 52561) := ⟨Elkies28.K28R026.datum083.prime⟩
noncomputable def split : SplitData 52561 where
  t0 := Elkies28.K28R026.datum083.translatedRoot
  t1 := Elkies28.K28R026.datum084.translatedRoot
  t2 := Elkies28.K28R026.datum085.translatedRoot
  exponent := Elkies28.K28R026.datum083.exponent
  root0 := Elkies28.K28R026.datum083.root
  root1 := Elkies28.K28R026.datum084.root
  root2 := Elkies28.K28R026.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5300, by decide⟩ ⟨5301, by decide⟩ ⟨5302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134523) = [(5300, 2), (5301, 2), (5302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum083 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum084 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum085 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum083 (mem026 Elkies28.K28R026.datum083 hm0) ⟨5300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum084 (mem026 Elkies28.K28R026.datum084 hm1) ⟨5301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum085 (mem026 Elkies28.K28R026.datum085 hm2) ⟨5302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134523

namespace Row134524
local instance : Fact (Nat.Prime 52721) := ⟨Elkies28.K28R026.datum093.prime⟩
noncomputable def split : SplitData 52721 where
  t0 := Elkies28.K28R026.datum093.translatedRoot
  t1 := Elkies28.K28R026.datum094.translatedRoot
  t2 := Elkies28.K28R026.datum095.translatedRoot
  exponent := Elkies28.K28R026.datum093.exponent
  root0 := Elkies28.K28R026.datum093.root
  root1 := Elkies28.K28R026.datum094.root
  root2 := Elkies28.K28R026.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5310, by decide⟩ ⟨5311, by decide⟩ ⟨5312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134524) = [(5310, 2), (5311, 2), (5312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum093 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum094 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum095 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum093 (mem026 Elkies28.K28R026.datum093 hm0) ⟨5310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum094 (mem026 Elkies28.K28R026.datum094 hm1) ⟨5311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum095 (mem026 Elkies28.K28R026.datum095 hm2) ⟨5312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134524

namespace Row134525
local instance : Fact (Nat.Prime 53047) := ⟨Elkies28.K28R026.datum115.prime⟩
noncomputable def split : SplitData 53047 where
  t0 := Elkies28.K28R026.datum115.translatedRoot
  t1 := Elkies28.K28R026.datum116.translatedRoot
  t2 := Elkies28.K28R026.datum117.translatedRoot
  exponent := Elkies28.K28R026.datum115.exponent
  root0 := Elkies28.K28R026.datum115.root
  root1 := Elkies28.K28R026.datum116.root
  root2 := Elkies28.K28R026.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5332, by decide⟩ ⟨5333, by decide⟩ ⟨5334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134525) = [(5332, 2), (5333, 2), (5334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum115 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum116 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum117 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum115 (mem026 Elkies28.K28R026.datum115 hm0) ⟨5332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum116 (mem026 Elkies28.K28R026.datum116 hm1) ⟨5333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum117 (mem026 Elkies28.K28R026.datum117 hm2) ⟨5334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134525

namespace Row134526
local instance : Fact (Nat.Prime 53173) := ⟨Elkies28.K28R026.datum127.prime⟩
noncomputable def split : SplitData 53173 where
  t0 := Elkies28.K28R026.datum127.translatedRoot
  t1 := Elkies28.K28R026.datum128.translatedRoot
  t2 := Elkies28.K28R026.datum129.translatedRoot
  exponent := Elkies28.K28R026.datum127.exponent
  root0 := Elkies28.K28R026.datum127.root
  root1 := Elkies28.K28R026.datum128.root
  root2 := Elkies28.K28R026.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5344, by decide⟩ ⟨5345, by decide⟩ ⟨5346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134526) = [(5344, 2), (5345, 2), (5346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum127 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum128 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum129 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum127 (mem026 Elkies28.K28R026.datum127 hm0) ⟨5344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum128 (mem026 Elkies28.K28R026.datum128 hm1) ⟨5345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum129 (mem026 Elkies28.K28R026.datum129 hm2) ⟨5346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134526

namespace Row134527
local instance : Fact (Nat.Prime 53189) := ⟨Elkies28.K28R026.datum130.prime⟩
noncomputable def split : SplitData 53189 where
  t0 := Elkies28.K28R026.datum130.translatedRoot
  t1 := Elkies28.K28R026.datum131.translatedRoot
  t2 := Elkies28.K28R026.datum132.translatedRoot
  exponent := Elkies28.K28R026.datum130.exponent
  root0 := Elkies28.K28R026.datum130.root
  root1 := Elkies28.K28R026.datum131.root
  root2 := Elkies28.K28R026.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5347, by decide⟩ ⟨5348, by decide⟩ ⟨5349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134527) = [(5347, 2), (5348, 2), (5349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum130 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum131 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum132 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum130 (mem026 Elkies28.K28R026.datum130 hm0) ⟨5347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum131 (mem026 Elkies28.K28R026.datum131 hm1) ⟨5348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum132 (mem026 Elkies28.K28R026.datum132 hm2) ⟨5349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134527

namespace Row134528
local instance : Fact (Nat.Prime 53233) := ⟨Elkies28.K28R026.datum136.prime⟩
noncomputable def split : SplitData 53233 where
  t0 := Elkies28.K28R026.datum136.translatedRoot
  t1 := Elkies28.K28R026.datum137.translatedRoot
  t2 := Elkies28.K28R026.datum138.translatedRoot
  exponent := Elkies28.K28R026.datum136.exponent
  root0 := Elkies28.K28R026.datum136.root
  root1 := Elkies28.K28R026.datum137.root
  root2 := Elkies28.K28R026.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5353, by decide⟩ ⟨5354, by decide⟩ ⟨5355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134528) = [(5353, 2), (5354, 2), (5355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum136 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum137 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum138 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum136 (mem026 Elkies28.K28R026.datum136 hm0) ⟨5353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum137 (mem026 Elkies28.K28R026.datum137 hm1) ⟨5354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum138 (mem026 Elkies28.K28R026.datum138 hm2) ⟨5355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134528

namespace Row134529
local instance : Fact (Nat.Prime 53267) := ⟨Elkies28.K28R026.datum139.prime⟩
noncomputable def split : SplitData 53267 where
  t0 := Elkies28.K28R026.datum139.translatedRoot
  t1 := Elkies28.K28R026.datum140.translatedRoot
  t2 := Elkies28.K28R026.datum141.translatedRoot
  exponent := Elkies28.K28R026.datum139.exponent
  root0 := Elkies28.K28R026.datum139.root
  root1 := Elkies28.K28R026.datum140.root
  root2 := Elkies28.K28R026.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5356, by decide⟩ ⟨5357, by decide⟩ ⟨5358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134529) = [(5356, 2), (5357, 2), (5358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum139 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum140 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum141 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum139 (mem026 Elkies28.K28R026.datum139 hm0) ⟨5356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum140 (mem026 Elkies28.K28R026.datum140 hm1) ⟨5357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum141 (mem026 Elkies28.K28R026.datum141 hm2) ⟨5358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134529

namespace Row134530
local instance : Fact (Nat.Prime 53269) := ⟨Elkies28.K28R026.datum142.prime⟩
noncomputable def split : SplitData 53269 where
  t0 := Elkies28.K28R026.datum142.translatedRoot
  t1 := Elkies28.K28R026.datum143.translatedRoot
  t2 := Elkies28.K28R026.datum144.translatedRoot
  exponent := Elkies28.K28R026.datum142.exponent
  root0 := Elkies28.K28R026.datum142.root
  root1 := Elkies28.K28R026.datum143.root
  root2 := Elkies28.K28R026.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5359, by decide⟩ ⟨5360, by decide⟩ ⟨5361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134530) = [(5359, 2), (5360, 2), (5361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum142 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum143 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum144 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum142 (mem026 Elkies28.K28R026.datum142 hm0) ⟨5359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum143 (mem026 Elkies28.K28R026.datum143 hm1) ⟨5360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum144 (mem026 Elkies28.K28R026.datum144 hm2) ⟨5361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134530

namespace Row134531
local instance : Fact (Nat.Prime 53381) := ⟨Elkies28.K28R026.datum153.prime⟩
noncomputable def split : SplitData 53381 where
  t0 := Elkies28.K28R026.datum153.translatedRoot
  t1 := Elkies28.K28R026.datum154.translatedRoot
  t2 := Elkies28.K28R026.datum155.translatedRoot
  exponent := Elkies28.K28R026.datum153.exponent
  root0 := Elkies28.K28R026.datum153.root
  root1 := Elkies28.K28R026.datum154.root
  root2 := Elkies28.K28R026.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5370, by decide⟩ ⟨5371, by decide⟩ ⟨5372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134531) = [(5370, 2), (5371, 2), (5372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum153 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum154 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum155 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum153 (mem026 Elkies28.K28R026.datum153 hm0) ⟨5370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum154 (mem026 Elkies28.K28R026.datum154 hm1) ⟨5371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum155 (mem026 Elkies28.K28R026.datum155 hm2) ⟨5372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134531

namespace Row134532
local instance : Fact (Nat.Prime 53593) := ⟨Elkies28.K28R026.datum165.prime⟩
noncomputable def split : SplitData 53593 where
  t0 := Elkies28.K28R026.datum165.translatedRoot
  t1 := Elkies28.K28R026.datum166.translatedRoot
  t2 := Elkies28.K28R026.datum167.translatedRoot
  exponent := Elkies28.K28R026.datum165.exponent
  root0 := Elkies28.K28R026.datum165.root
  root1 := Elkies28.K28R026.datum166.root
  root2 := Elkies28.K28R026.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5382, by decide⟩ ⟨5383, by decide⟩ ⟨5384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134532) = [(5382, 2), (5383, 2), (5384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum165 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum166 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum167 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum165 (mem026 Elkies28.K28R026.datum165 hm0) ⟨5382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum166 (mem026 Elkies28.K28R026.datum166 hm1) ⟨5383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum167 (mem026 Elkies28.K28R026.datum167 hm2) ⟨5384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134532

namespace Row134533
local instance : Fact (Nat.Prime 53597) := ⟨Elkies28.K28R026.datum168.prime⟩
noncomputable def split : SplitData 53597 where
  t0 := Elkies28.K28R026.datum168.translatedRoot
  t1 := Elkies28.K28R026.datum169.translatedRoot
  t2 := Elkies28.K28R026.datum170.translatedRoot
  exponent := Elkies28.K28R026.datum168.exponent
  root0 := Elkies28.K28R026.datum168.root
  root1 := Elkies28.K28R026.datum169.root
  root2 := Elkies28.K28R026.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5385, by decide⟩ ⟨5386, by decide⟩ ⟨5387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134533) = [(5385, 2), (5386, 2), (5387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum168 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum169 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum170 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum168 (mem026 Elkies28.K28R026.datum168 hm0) ⟨5385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum169 (mem026 Elkies28.K28R026.datum169 hm1) ⟨5386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum170 (mem026 Elkies28.K28R026.datum170 hm2) ⟨5387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134533

namespace Row134534
local instance : Fact (Nat.Prime 53611) := ⟨Elkies28.K28R026.datum172.prime⟩
noncomputable def split : SplitData 53611 where
  t0 := Elkies28.K28R026.datum172.translatedRoot
  t1 := Elkies28.K28R026.datum173.translatedRoot
  t2 := Elkies28.K28R026.datum174.translatedRoot
  exponent := Elkies28.K28R026.datum172.exponent
  root0 := Elkies28.K28R026.datum172.root
  root1 := Elkies28.K28R026.datum173.root
  root2 := Elkies28.K28R026.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5389, by decide⟩ ⟨5390, by decide⟩ ⟨5391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134534) = [(5389, 2), (5390, 2), (5391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum172 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum173 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum174 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum172 (mem026 Elkies28.K28R026.datum172 hm0) ⟨5389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum173 (mem026 Elkies28.K28R026.datum173 hm1) ⟨5390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum174 (mem026 Elkies28.K28R026.datum174 hm2) ⟨5391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134534

namespace Row134535
local instance : Fact (Nat.Prime 53719) := ⟨Elkies28.K28R026.datum179.prime⟩
noncomputable def split : SplitData 53719 where
  t0 := Elkies28.K28R026.datum179.translatedRoot
  t1 := Elkies28.K28R026.datum180.translatedRoot
  t2 := Elkies28.K28R026.datum181.translatedRoot
  exponent := Elkies28.K28R026.datum179.exponent
  root0 := Elkies28.K28R026.datum179.root
  root1 := Elkies28.K28R026.datum180.root
  root2 := Elkies28.K28R026.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5396, by decide⟩ ⟨5397, by decide⟩ ⟨5398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134535) = [(5396, 2), (5397, 2), (5398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum179 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum180 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum181 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum179 (mem026 Elkies28.K28R026.datum179 hm0) ⟨5396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum180 (mem026 Elkies28.K28R026.datum180 hm1) ⟨5397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum181 (mem026 Elkies28.K28R026.datum181 hm2) ⟨5398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134535

namespace Row134536
local instance : Fact (Nat.Prime 53731) := ⟨Elkies28.K28R026.datum182.prime⟩
noncomputable def split : SplitData 53731 where
  t0 := Elkies28.K28R026.datum182.translatedRoot
  t1 := Elkies28.K28R026.datum183.translatedRoot
  t2 := Elkies28.K28R026.datum184.translatedRoot
  exponent := Elkies28.K28R026.datum182.exponent
  root0 := Elkies28.K28R026.datum182.root
  root1 := Elkies28.K28R026.datum183.root
  root2 := Elkies28.K28R026.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5399, by decide⟩ ⟨5400, by decide⟩ ⟨5401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134536) = [(5399, 2), (5400, 2), (5401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum182 ∈ Elkies28.K28C026.rawData := by simp [Elkies28.K28C026.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum183 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum184 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum182 (mem026 Elkies28.K28R026.datum182 hm0) ⟨5399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum183 (mem027 Elkies28.K28R026.datum183 hm1) ⟨5400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum184 (mem027 Elkies28.K28R026.datum184 hm2) ⟨5401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134536

namespace Row134537
local instance : Fact (Nat.Prime 53831) := ⟨Elkies28.K28R026.datum189.prime⟩
noncomputable def split : SplitData 53831 where
  t0 := Elkies28.K28R026.datum189.translatedRoot
  t1 := Elkies28.K28R026.datum190.translatedRoot
  t2 := Elkies28.K28R026.datum191.translatedRoot
  exponent := Elkies28.K28R026.datum189.exponent
  root0 := Elkies28.K28R026.datum189.root
  root1 := Elkies28.K28R026.datum190.root
  root2 := Elkies28.K28R026.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5406, by decide⟩ ⟨5407, by decide⟩ ⟨5408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134537) = [(5406, 2), (5407, 2), (5408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum189 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum190 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum191 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum189 (mem027 Elkies28.K28R026.datum189 hm0) ⟨5406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum190 (mem027 Elkies28.K28R026.datum190 hm1) ⟨5407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum191 (mem027 Elkies28.K28R026.datum191 hm2) ⟨5408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134537

namespace Row134538
local instance : Fact (Nat.Prime 53887) := ⟨Elkies28.K28R026.datum194.prime⟩
noncomputable def split : SplitData 53887 where
  t0 := Elkies28.K28R026.datum194.translatedRoot
  t1 := Elkies28.K28R026.datum195.translatedRoot
  t2 := Elkies28.K28R026.datum196.translatedRoot
  exponent := Elkies28.K28R026.datum194.exponent
  root0 := Elkies28.K28R026.datum194.root
  root1 := Elkies28.K28R026.datum195.root
  root2 := Elkies28.K28R026.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5411, by decide⟩ ⟨5412, by decide⟩ ⟨5413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134538) = [(5411, 2), (5412, 2), (5413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum194 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum195 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum196 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum194 (mem027 Elkies28.K28R026.datum194 hm0) ⟨5411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum195 (mem027 Elkies28.K28R026.datum195 hm1) ⟨5412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R026.datum196 (mem027 Elkies28.K28R026.datum196 hm2) ⟨5413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134538

namespace Row134539
local instance : Fact (Nat.Prime 53923) := ⟨Elkies28.K28R026.datum199.prime⟩
noncomputable def split : SplitData 53923 where
  t0 := Elkies28.K28R026.datum199.translatedRoot
  t1 := Elkies28.K28R027.datum000.translatedRoot
  t2 := Elkies28.K28R027.datum001.translatedRoot
  exponent := Elkies28.K28R026.datum199.exponent
  root0 := Elkies28.K28R026.datum199.root
  root1 := Elkies28.K28R027.datum000.root
  root2 := Elkies28.K28R027.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5416, by decide⟩ ⟨5417, by decide⟩ ⟨5418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134539) = [(5416, 2), (5417, 2), (5418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum199 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum000 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum001 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R026.datum199 (mem027 Elkies28.K28R026.datum199 hm0) ⟨5416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum000 (mem027 Elkies28.K28R027.datum000 hm1) ⟨5417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum001 (mem027 Elkies28.K28R027.datum001 hm2) ⟨5418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134539

namespace Row134540
local instance : Fact (Nat.Prime 53951) := ⟨Elkies28.K28R027.datum004.prime⟩
noncomputable def split : SplitData 53951 where
  t0 := Elkies28.K28R027.datum004.translatedRoot
  t1 := Elkies28.K28R027.datum005.translatedRoot
  t2 := Elkies28.K28R027.datum006.translatedRoot
  exponent := Elkies28.K28R027.datum004.exponent
  root0 := Elkies28.K28R027.datum004.root
  root1 := Elkies28.K28R027.datum005.root
  root2 := Elkies28.K28R027.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5421, by decide⟩ ⟨5422, by decide⟩ ⟨5423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134540) = [(5421, 2), (5422, 2), (5423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum004 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum005 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum006 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum004 (mem027 Elkies28.K28R027.datum004 hm0) ⟨5421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum005 (mem027 Elkies28.K28R027.datum005 hm1) ⟨5422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum006 (mem027 Elkies28.K28R027.datum006 hm2) ⟨5423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134540

namespace Row134541
local instance : Fact (Nat.Prime 54101) := ⟨Elkies28.K28R027.datum015.prime⟩
noncomputable def split : SplitData 54101 where
  t0 := Elkies28.K28R027.datum015.translatedRoot
  t1 := Elkies28.K28R027.datum016.translatedRoot
  t2 := Elkies28.K28R027.datum017.translatedRoot
  exponent := Elkies28.K28R027.datum015.exponent
  root0 := Elkies28.K28R027.datum015.root
  root1 := Elkies28.K28R027.datum016.root
  root2 := Elkies28.K28R027.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5432, by decide⟩ ⟨5433, by decide⟩ ⟨5434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134541) = [(5432, 2), (5433, 2), (5434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum015 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum016 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum017 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum015 (mem027 Elkies28.K28R027.datum015 hm0) ⟨5432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum016 (mem027 Elkies28.K28R027.datum016 hm1) ⟨5433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum017 (mem027 Elkies28.K28R027.datum017 hm2) ⟨5434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134541

namespace Row134542
local instance : Fact (Nat.Prime 54121) := ⟨Elkies28.K28R027.datum018.prime⟩
noncomputable def split : SplitData 54121 where
  t0 := Elkies28.K28R027.datum018.translatedRoot
  t1 := Elkies28.K28R027.datum019.translatedRoot
  t2 := Elkies28.K28R027.datum020.translatedRoot
  exponent := Elkies28.K28R027.datum018.exponent
  root0 := Elkies28.K28R027.datum018.root
  root1 := Elkies28.K28R027.datum019.root
  root2 := Elkies28.K28R027.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5435, by decide⟩ ⟨5436, by decide⟩ ⟨5437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134542) = [(5435, 2), (5436, 2), (5437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum018 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum019 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum020 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum018 (mem027 Elkies28.K28R027.datum018 hm0) ⟨5435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum019 (mem027 Elkies28.K28R027.datum019 hm1) ⟨5436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum020 (mem027 Elkies28.K28R027.datum020 hm2) ⟨5437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134542

namespace Row134543
local instance : Fact (Nat.Prime 54217) := ⟨Elkies28.K28R027.datum025.prime⟩
noncomputable def split : SplitData 54217 where
  t0 := Elkies28.K28R027.datum025.translatedRoot
  t1 := Elkies28.K28R027.datum026.translatedRoot
  t2 := Elkies28.K28R027.datum027.translatedRoot
  exponent := Elkies28.K28R027.datum025.exponent
  root0 := Elkies28.K28R027.datum025.root
  root1 := Elkies28.K28R027.datum026.root
  root2 := Elkies28.K28R027.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5442, by decide⟩ ⟨5443, by decide⟩ ⟨5444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134543) = [(5442, 2), (5443, 2), (5444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum025 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum026 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum027 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum025 (mem027 Elkies28.K28R027.datum025 hm0) ⟨5442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum026 (mem027 Elkies28.K28R027.datum026 hm1) ⟨5443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum027 (mem027 Elkies28.K28R027.datum027 hm2) ⟨5444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134543

namespace Row134544
local instance : Fact (Nat.Prime 54437) := ⟨Elkies28.K28R027.datum037.prime⟩
noncomputable def split : SplitData 54437 where
  t0 := Elkies28.K28R027.datum037.translatedRoot
  t1 := Elkies28.K28R027.datum038.translatedRoot
  t2 := Elkies28.K28R027.datum039.translatedRoot
  exponent := Elkies28.K28R027.datum037.exponent
  root0 := Elkies28.K28R027.datum037.root
  root1 := Elkies28.K28R027.datum038.root
  root2 := Elkies28.K28R027.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5454, by decide⟩ ⟨5455, by decide⟩ ⟨5456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134544) = [(5454, 2), (5455, 2), (5456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum037 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum038 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum039 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum037 (mem027 Elkies28.K28R027.datum037 hm0) ⟨5454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum038 (mem027 Elkies28.K28R027.datum038 hm1) ⟨5455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum039 (mem027 Elkies28.K28R027.datum039 hm2) ⟨5456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134544

namespace Row134545
local instance : Fact (Nat.Prime 54493) := ⟨Elkies28.K28R027.datum042.prime⟩
noncomputable def split : SplitData 54493 where
  t0 := Elkies28.K28R027.datum042.translatedRoot
  t1 := Elkies28.K28R027.datum043.translatedRoot
  t2 := Elkies28.K28R027.datum044.translatedRoot
  exponent := Elkies28.K28R027.datum042.exponent
  root0 := Elkies28.K28R027.datum042.root
  root1 := Elkies28.K28R027.datum043.root
  root2 := Elkies28.K28R027.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5459, by decide⟩ ⟨5460, by decide⟩ ⟨5461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134545) = [(5459, 2), (5460, 2), (5461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum042 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum043 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum044 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum042 (mem027 Elkies28.K28R027.datum042 hm0) ⟨5459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum043 (mem027 Elkies28.K28R027.datum043 hm1) ⟨5460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum044 (mem027 Elkies28.K28R027.datum044 hm2) ⟨5461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134545

namespace Row134546
local instance : Fact (Nat.Prime 54541) := ⟨Elkies28.K28R027.datum049.prime⟩
noncomputable def split : SplitData 54541 where
  t0 := Elkies28.K28R027.datum049.translatedRoot
  t1 := Elkies28.K28R027.datum050.translatedRoot
  t2 := Elkies28.K28R027.datum051.translatedRoot
  exponent := Elkies28.K28R027.datum049.exponent
  root0 := Elkies28.K28R027.datum049.root
  root1 := Elkies28.K28R027.datum050.root
  root2 := Elkies28.K28R027.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5466, by decide⟩ ⟨5467, by decide⟩ ⟨5468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134546) = [(5466, 2), (5467, 2), (5468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum049 (mem027 Elkies28.K28R027.datum049 hm0) ⟨5466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum050 (mem027 Elkies28.K28R027.datum050 hm1) ⟨5467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum051 (mem027 Elkies28.K28R027.datum051 hm2) ⟨5468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134546

namespace Row134547
local instance : Fact (Nat.Prime 54547) := ⟨Elkies28.K28R027.datum052.prime⟩
noncomputable def split : SplitData 54547 where
  t0 := Elkies28.K28R027.datum052.translatedRoot
  t1 := Elkies28.K28R027.datum053.translatedRoot
  t2 := Elkies28.K28R027.datum054.translatedRoot
  exponent := Elkies28.K28R027.datum052.exponent
  root0 := Elkies28.K28R027.datum052.root
  root1 := Elkies28.K28R027.datum053.root
  root2 := Elkies28.K28R027.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5469, by decide⟩ ⟨5470, by decide⟩ ⟨5471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134547) = [(5469, 2), (5470, 2), (5471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum052 (mem027 Elkies28.K28R027.datum052 hm0) ⟨5469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum053 (mem027 Elkies28.K28R027.datum053 hm1) ⟨5470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum054 (mem027 Elkies28.K28R027.datum054 hm2) ⟨5471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134547

def part000 : List (Fin 149155) := [rowFin 134448, rowFin 134449, rowFin 134450, rowFin 134451, rowFin 134452, rowFin 134453, rowFin 134454, rowFin 134455, rowFin 134456, rowFin 134457]

def part001 : List (Fin 149155) := [rowFin 134458, rowFin 134459, rowFin 134460, rowFin 134461, rowFin 134462, rowFin 134463, rowFin 134464, rowFin 134465, rowFin 134466, rowFin 134467]

def part002 : List (Fin 149155) := [rowFin 134468, rowFin 134469, rowFin 134470, rowFin 134471, rowFin 134472, rowFin 134473, rowFin 134474, rowFin 134475, rowFin 134476, rowFin 134477]

def part003 : List (Fin 149155) := [rowFin 134478, rowFin 134479, rowFin 134480, rowFin 134481, rowFin 134482, rowFin 134483, rowFin 134484, rowFin 134485, rowFin 134486, rowFin 134487]

def part004 : List (Fin 149155) := [rowFin 134488, rowFin 134489, rowFin 134490, rowFin 134491, rowFin 134492, rowFin 134493, rowFin 134494, rowFin 134495, rowFin 134496, rowFin 134497]

def part005 : List (Fin 149155) := [rowFin 134498, rowFin 134499, rowFin 134500, rowFin 134501, rowFin 134502, rowFin 134503, rowFin 134504, rowFin 134505, rowFin 134506, rowFin 134507]

def part006 : List (Fin 149155) := [rowFin 134508, rowFin 134509, rowFin 134510, rowFin 134511, rowFin 134512, rowFin 134513, rowFin 134514, rowFin 134515, rowFin 134516, rowFin 134517]

def part007 : List (Fin 149155) := [rowFin 134518, rowFin 134519, rowFin 134520, rowFin 134521, rowFin 134522, rowFin 134523, rowFin 134524, rowFin 134525, rowFin 134526, rowFin 134527]

def part008 : List (Fin 149155) := [rowFin 134528, rowFin 134529, rowFin 134530, rowFin 134531, rowFin 134532, rowFin 134533, rowFin 134534, rowFin 134535, rowFin 134536, rowFin 134537]

def part009 : List (Fin 149155) := [rowFin 134538, rowFin 134539, rowFin 134540, rowFin 134541, rowFin 134542, rowFin 134543, rowFin 134544, rowFin 134545, rowFin 134546, rowFin 134547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134448.done (And.intro Row134449.done (And.intro Row134450.done (And.intro Row134451.done (And.intro Row134452.done (And.intro Row134453.done (And.intro Row134454.done (And.intro Row134455.done (And.intro Row134456.done (Row134457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134458.done (And.intro Row134459.done (And.intro Row134460.done (And.intro Row134461.done (And.intro Row134462.done (And.intro Row134463.done (And.intro Row134464.done (And.intro Row134465.done (And.intro Row134466.done (Row134467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134468.done (And.intro Row134469.done (And.intro Row134470.done (And.intro Row134471.done (And.intro Row134472.done (And.intro Row134473.done (And.intro Row134474.done (And.intro Row134475.done (And.intro Row134476.done (Row134477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134478.done (And.intro Row134479.done (And.intro Row134480.done (And.intro Row134481.done (And.intro Row134482.done (And.intro Row134483.done (And.intro Row134484.done (And.intro Row134485.done (And.intro Row134486.done (Row134487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134488.done (And.intro Row134489.done (And.intro Row134490.done (And.intro Row134491.done (And.intro Row134492.done (And.intro Row134493.done (And.intro Row134494.done (And.intro Row134495.done (And.intro Row134496.done (Row134497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134498.done (And.intro Row134499.done (And.intro Row134500.done (And.intro Row134501.done (And.intro Row134502.done (And.intro Row134503.done (And.intro Row134504.done (And.intro Row134505.done (And.intro Row134506.done (Row134507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134508.done (And.intro Row134509.done (And.intro Row134510.done (And.intro Row134511.done (And.intro Row134512.done (And.intro Row134513.done (And.intro Row134514.done (And.intro Row134515.done (And.intro Row134516.done (Row134517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134518.done (And.intro Row134519.done (And.intro Row134520.done (And.intro Row134521.done (And.intro Row134522.done (And.intro Row134523.done (And.intro Row134524.done (And.intro Row134525.done (And.intro Row134526.done (Row134527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134528.done (And.intro Row134529.done (And.intro Row134530.done (And.intro Row134531.done (And.intro Row134532.done (And.intro Row134533.done (And.intro Row134534.done (And.intro Row134535.done (And.intro Row134536.done (Row134537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134538.done (And.intro Row134539.done (And.intro Row134540.done (And.intro Row134541.done (And.intro Row134542.done (And.intro Row134543.done (And.intro Row134544.done (And.intro Row134545.done (And.intro Row134546.done (Row134547.done)))))))))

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
end Elkies28.ScalarShards.G009
