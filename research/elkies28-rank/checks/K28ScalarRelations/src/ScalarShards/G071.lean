import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q061
import roots.K28Q062

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G071
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem209 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C209.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem210 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C210.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem211 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C211.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem212 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C212.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row140648
local instance : Fact (Nat.Prime 505663) := ⟨Elkies28.K28Q061.datum041.prime⟩
noncomputable def split : SplitData 505663 where
  t0 := Elkies28.K28Q061.datum041.translatedRoot
  t1 := Elkies28.K28Q061.datum042.translatedRoot
  t2 := Elkies28.K28Q061.datum043.translatedRoot
  exponent := Elkies28.K28Q061.datum041.exponent
  root0 := Elkies28.K28Q061.datum041.root
  root1 := Elkies28.K28Q061.datum042.root
  root2 := Elkies28.K28Q061.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41858, by decide⟩ ⟨41859, by decide⟩ ⟨41860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140648) = [(41858, 2), (41859, 2), (41860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum041 (mem209 Elkies28.K28Q061.datum041 hm0) ⟨41858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum042 (mem209 Elkies28.K28Q061.datum042 hm1) ⟨41859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum043 (mem209 Elkies28.K28Q061.datum043 hm2) ⟨41860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140648

namespace Row140649
local instance : Fact (Nat.Prime 505969) := ⟨Elkies28.K28Q061.datum056.prime⟩
noncomputable def split : SplitData 505969 where
  t0 := Elkies28.K28Q061.datum056.translatedRoot
  t1 := Elkies28.K28Q061.datum057.translatedRoot
  t2 := Elkies28.K28Q061.datum058.translatedRoot
  exponent := Elkies28.K28Q061.datum056.exponent
  root0 := Elkies28.K28Q061.datum056.root
  root1 := Elkies28.K28Q061.datum057.root
  root2 := Elkies28.K28Q061.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41873, by decide⟩ ⟨41874, by decide⟩ ⟨41875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140649) = [(41873, 2), (41874, 2), (41875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum056 (mem209 Elkies28.K28Q061.datum056 hm0) ⟨41873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum057 (mem209 Elkies28.K28Q061.datum057 hm1) ⟨41874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum058 (mem209 Elkies28.K28Q061.datum058 hm2) ⟨41875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140649

namespace Row140650
local instance : Fact (Nat.Prime 506269) := ⟨Elkies28.K28Q061.datum067.prime⟩
noncomputable def split : SplitData 506269 where
  t0 := Elkies28.K28Q061.datum067.translatedRoot
  t1 := Elkies28.K28Q061.datum068.translatedRoot
  t2 := Elkies28.K28Q061.datum069.translatedRoot
  exponent := Elkies28.K28Q061.datum067.exponent
  root0 := Elkies28.K28Q061.datum067.root
  root1 := Elkies28.K28Q061.datum068.root
  root2 := Elkies28.K28Q061.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41884, by decide⟩ ⟨41885, by decide⟩ ⟨41886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140650) = [(41884, 2), (41885, 2), (41886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum067 (mem209 Elkies28.K28Q061.datum067 hm0) ⟨41884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum068 (mem209 Elkies28.K28Q061.datum068 hm1) ⟨41885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum069 (mem209 Elkies28.K28Q061.datum069 hm2) ⟨41886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140650

namespace Row140651
local instance : Fact (Nat.Prime 506393) := ⟨Elkies28.K28Q061.datum076.prime⟩
noncomputable def split : SplitData 506393 where
  t0 := Elkies28.K28Q061.datum076.translatedRoot
  t1 := Elkies28.K28Q061.datum077.translatedRoot
  t2 := Elkies28.K28Q061.datum078.translatedRoot
  exponent := Elkies28.K28Q061.datum076.exponent
  root0 := Elkies28.K28Q061.datum076.root
  root1 := Elkies28.K28Q061.datum077.root
  root2 := Elkies28.K28Q061.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41893, by decide⟩ ⟨41894, by decide⟩ ⟨41895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140651) = [(41893, 2), (41894, 2), (41895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum076 (mem209 Elkies28.K28Q061.datum076 hm0) ⟨41893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum077 (mem209 Elkies28.K28Q061.datum077 hm1) ⟨41894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum078 (mem209 Elkies28.K28Q061.datum078 hm2) ⟨41895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140651

namespace Row140652
local instance : Fact (Nat.Prime 506461) := ⟨Elkies28.K28Q061.datum082.prime⟩
noncomputable def split : SplitData 506461 where
  t0 := Elkies28.K28Q061.datum082.translatedRoot
  t1 := Elkies28.K28Q061.datum083.translatedRoot
  t2 := Elkies28.K28Q061.datum084.translatedRoot
  exponent := Elkies28.K28Q061.datum082.exponent
  root0 := Elkies28.K28Q061.datum082.root
  root1 := Elkies28.K28Q061.datum083.root
  root2 := Elkies28.K28Q061.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41899, by decide⟩ ⟨41900, by decide⟩ ⟨41901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140652) = [(41899, 2), (41900, 2), (41901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum082 (mem209 Elkies28.K28Q061.datum082 hm0) ⟨41899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum083 (mem209 Elkies28.K28Q061.datum083 hm1) ⟨41900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum084 (mem209 Elkies28.K28Q061.datum084 hm2) ⟨41901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140652

namespace Row140653
local instance : Fact (Nat.Prime 506563) := ⟨Elkies28.K28Q061.datum087.prime⟩
noncomputable def split : SplitData 506563 where
  t0 := Elkies28.K28Q061.datum087.translatedRoot
  t1 := Elkies28.K28Q061.datum088.translatedRoot
  t2 := Elkies28.K28Q061.datum089.translatedRoot
  exponent := Elkies28.K28Q061.datum087.exponent
  root0 := Elkies28.K28Q061.datum087.root
  root1 := Elkies28.K28Q061.datum088.root
  root2 := Elkies28.K28Q061.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41904, by decide⟩ ⟨41905, by decide⟩ ⟨41906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140653) = [(41904, 2), (41905, 2), (41906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum087 (mem209 Elkies28.K28Q061.datum087 hm0) ⟨41904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum088 (mem209 Elkies28.K28Q061.datum088 hm1) ⟨41905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum089 (mem209 Elkies28.K28Q061.datum089 hm2) ⟨41906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140653

namespace Row140654
local instance : Fact (Nat.Prime 506609) := ⟨Elkies28.K28Q061.datum092.prime⟩
noncomputable def split : SplitData 506609 where
  t0 := Elkies28.K28Q061.datum092.translatedRoot
  t1 := Elkies28.K28Q061.datum093.translatedRoot
  t2 := Elkies28.K28Q061.datum094.translatedRoot
  exponent := Elkies28.K28Q061.datum092.exponent
  root0 := Elkies28.K28Q061.datum092.root
  root1 := Elkies28.K28Q061.datum093.root
  root2 := Elkies28.K28Q061.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41909, by decide⟩ ⟨41910, by decide⟩ ⟨41911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140654) = [(41909, 2), (41910, 2), (41911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum092 (mem209 Elkies28.K28Q061.datum092 hm0) ⟨41909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum093 (mem209 Elkies28.K28Q061.datum093 hm1) ⟨41910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum094 (mem209 Elkies28.K28Q061.datum094 hm2) ⟨41911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140654

namespace Row140655
local instance : Fact (Nat.Prime 506663) := ⟨Elkies28.K28Q061.datum097.prime⟩
noncomputable def split : SplitData 506663 where
  t0 := Elkies28.K28Q061.datum097.translatedRoot
  t1 := Elkies28.K28Q061.datum098.translatedRoot
  t2 := Elkies28.K28Q061.datum099.translatedRoot
  exponent := Elkies28.K28Q061.datum097.exponent
  root0 := Elkies28.K28Q061.datum097.root
  root1 := Elkies28.K28Q061.datum098.root
  root2 := Elkies28.K28Q061.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41914, by decide⟩ ⟨41915, by decide⟩ ⟨41916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140655) = [(41914, 2), (41915, 2), (41916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum097 (mem209 Elkies28.K28Q061.datum097 hm0) ⟨41914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum098 (mem209 Elkies28.K28Q061.datum098 hm1) ⟨41915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum099 (mem209 Elkies28.K28Q061.datum099 hm2) ⟨41916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140655

namespace Row140656
local instance : Fact (Nat.Prime 506687) := ⟨Elkies28.K28Q061.datum101.prime⟩
noncomputable def split : SplitData 506687 where
  t0 := Elkies28.K28Q061.datum101.translatedRoot
  t1 := Elkies28.K28Q061.datum102.translatedRoot
  t2 := Elkies28.K28Q061.datum103.translatedRoot
  exponent := Elkies28.K28Q061.datum101.exponent
  root0 := Elkies28.K28Q061.datum101.root
  root1 := Elkies28.K28Q061.datum102.root
  root2 := Elkies28.K28Q061.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41918, by decide⟩ ⟨41919, by decide⟩ ⟨41920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140656) = [(41918, 2), (41919, 2), (41920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum101 (mem209 Elkies28.K28Q061.datum101 hm0) ⟨41918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum102 (mem209 Elkies28.K28Q061.datum102 hm1) ⟨41919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum103 (mem209 Elkies28.K28Q061.datum103 hm2) ⟨41920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140656

namespace Row140657
local instance : Fact (Nat.Prime 506731) := ⟨Elkies28.K28Q061.datum106.prime⟩
noncomputable def split : SplitData 506731 where
  t0 := Elkies28.K28Q061.datum106.translatedRoot
  t1 := Elkies28.K28Q061.datum107.translatedRoot
  t2 := Elkies28.K28Q061.datum108.translatedRoot
  exponent := Elkies28.K28Q061.datum106.exponent
  root0 := Elkies28.K28Q061.datum106.root
  root1 := Elkies28.K28Q061.datum107.root
  root2 := Elkies28.K28Q061.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41923, by decide⟩ ⟨41924, by decide⟩ ⟨41925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140657) = [(41923, 2), (41924, 2), (41925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum106 (mem209 Elkies28.K28Q061.datum106 hm0) ⟨41923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum107 (mem209 Elkies28.K28Q061.datum107 hm1) ⟨41924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum108 (mem209 Elkies28.K28Q061.datum108 hm2) ⟨41925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140657

namespace Row140658
local instance : Fact (Nat.Prime 506911) := ⟨Elkies28.K28Q061.datum116.prime⟩
noncomputable def split : SplitData 506911 where
  t0 := Elkies28.K28Q061.datum116.translatedRoot
  t1 := Elkies28.K28Q061.datum117.translatedRoot
  t2 := Elkies28.K28Q061.datum118.translatedRoot
  exponent := Elkies28.K28Q061.datum116.exponent
  root0 := Elkies28.K28Q061.datum116.root
  root1 := Elkies28.K28Q061.datum117.root
  root2 := Elkies28.K28Q061.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41933, by decide⟩ ⟨41934, by decide⟩ ⟨41935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140658) = [(41933, 2), (41934, 2), (41935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum116 (mem209 Elkies28.K28Q061.datum116 hm0) ⟨41933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum117 (mem209 Elkies28.K28Q061.datum117 hm1) ⟨41934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum118 (mem209 Elkies28.K28Q061.datum118 hm2) ⟨41935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140658

namespace Row140659
local instance : Fact (Nat.Prime 506963) := ⟨Elkies28.K28Q061.datum120.prime⟩
noncomputable def split : SplitData 506963 where
  t0 := Elkies28.K28Q061.datum120.translatedRoot
  t1 := Elkies28.K28Q061.datum121.translatedRoot
  t2 := Elkies28.K28Q061.datum122.translatedRoot
  exponent := Elkies28.K28Q061.datum120.exponent
  root0 := Elkies28.K28Q061.datum120.root
  root1 := Elkies28.K28Q061.datum121.root
  root2 := Elkies28.K28Q061.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41937, by decide⟩ ⟨41938, by decide⟩ ⟨41939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140659) = [(41937, 2), (41938, 2), (41939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum120 (mem209 Elkies28.K28Q061.datum120 hm0) ⟨41937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum121 (mem209 Elkies28.K28Q061.datum121 hm1) ⟨41938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum122 (mem209 Elkies28.K28Q061.datum122 hm2) ⟨41939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140659

namespace Row140660
local instance : Fact (Nat.Prime 507113) := ⟨Elkies28.K28Q061.datum130.prime⟩
noncomputable def split : SplitData 507113 where
  t0 := Elkies28.K28Q061.datum130.translatedRoot
  t1 := Elkies28.K28Q061.datum131.translatedRoot
  t2 := Elkies28.K28Q061.datum132.translatedRoot
  exponent := Elkies28.K28Q061.datum130.exponent
  root0 := Elkies28.K28Q061.datum130.root
  root1 := Elkies28.K28Q061.datum131.root
  root2 := Elkies28.K28Q061.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41947, by decide⟩ ⟨41948, by decide⟩ ⟨41949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140660) = [(41947, 2), (41948, 2), (41949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum130 (mem209 Elkies28.K28Q061.datum130 hm0) ⟨41947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum131 (mem209 Elkies28.K28Q061.datum131 hm1) ⟨41948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum132 (mem209 Elkies28.K28Q061.datum132 hm2) ⟨41949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140660

namespace Row140661
local instance : Fact (Nat.Prime 507137) := ⟨Elkies28.K28Q061.datum134.prime⟩
noncomputable def split : SplitData 507137 where
  t0 := Elkies28.K28Q061.datum134.translatedRoot
  t1 := Elkies28.K28Q061.datum135.translatedRoot
  t2 := Elkies28.K28Q061.datum136.translatedRoot
  exponent := Elkies28.K28Q061.datum134.exponent
  root0 := Elkies28.K28Q061.datum134.root
  root1 := Elkies28.K28Q061.datum135.root
  root2 := Elkies28.K28Q061.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41951, by decide⟩ ⟨41952, by decide⟩ ⟨41953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140661) = [(41951, 2), (41952, 2), (41953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum134 (mem209 Elkies28.K28Q061.datum134 hm0) ⟨41951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum135 (mem209 Elkies28.K28Q061.datum135 hm1) ⟨41952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum136 (mem209 Elkies28.K28Q061.datum136 hm2) ⟨41953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140661

namespace Row140662
local instance : Fact (Nat.Prime 507289) := ⟨Elkies28.K28Q061.datum141.prime⟩
noncomputable def split : SplitData 507289 where
  t0 := Elkies28.K28Q061.datum141.translatedRoot
  t1 := Elkies28.K28Q061.datum142.translatedRoot
  t2 := Elkies28.K28Q061.datum143.translatedRoot
  exponent := Elkies28.K28Q061.datum141.exponent
  root0 := Elkies28.K28Q061.datum141.root
  root1 := Elkies28.K28Q061.datum142.root
  root2 := Elkies28.K28Q061.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41958, by decide⟩ ⟨41959, by decide⟩ ⟨41960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140662) = [(41958, 2), (41959, 2), (41960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum141 (mem209 Elkies28.K28Q061.datum141 hm0) ⟨41958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum142 (mem209 Elkies28.K28Q061.datum142 hm1) ⟨41959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum143 (mem209 Elkies28.K28Q061.datum143 hm2) ⟨41960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140662

namespace Row140663
local instance : Fact (Nat.Prime 507347) := ⟨Elkies28.K28Q061.datum146.prime⟩
noncomputable def split : SplitData 507347 where
  t0 := Elkies28.K28Q061.datum146.translatedRoot
  t1 := Elkies28.K28Q061.datum147.translatedRoot
  t2 := Elkies28.K28Q061.datum148.translatedRoot
  exponent := Elkies28.K28Q061.datum146.exponent
  root0 := Elkies28.K28Q061.datum146.root
  root1 := Elkies28.K28Q061.datum147.root
  root2 := Elkies28.K28Q061.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41963, by decide⟩ ⟨41964, by decide⟩ ⟨41965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140663) = [(41963, 2), (41964, 2), (41965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum146 (mem209 Elkies28.K28Q061.datum146 hm0) ⟨41963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum147 (mem209 Elkies28.K28Q061.datum147 hm1) ⟨41964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum148 (mem209 Elkies28.K28Q061.datum148 hm2) ⟨41965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140663

namespace Row140664
local instance : Fact (Nat.Prime 507383) := ⟨Elkies28.K28Q061.datum150.prime⟩
noncomputable def split : SplitData 507383 where
  t0 := Elkies28.K28Q061.datum150.translatedRoot
  t1 := Elkies28.K28Q061.datum151.translatedRoot
  t2 := Elkies28.K28Q061.datum152.translatedRoot
  exponent := Elkies28.K28Q061.datum150.exponent
  root0 := Elkies28.K28Q061.datum150.root
  root1 := Elkies28.K28Q061.datum151.root
  root2 := Elkies28.K28Q061.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41967, by decide⟩ ⟨41968, by decide⟩ ⟨41969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140664) = [(41967, 2), (41968, 2), (41969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum150 (mem209 Elkies28.K28Q061.datum150 hm0) ⟨41967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum151 (mem209 Elkies28.K28Q061.datum151 hm1) ⟨41968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum152 (mem209 Elkies28.K28Q061.datum152 hm2) ⟨41969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140664

namespace Row140665
local instance : Fact (Nat.Prime 507557) := ⟨Elkies28.K28Q061.datum158.prime⟩
noncomputable def split : SplitData 507557 where
  t0 := Elkies28.K28Q061.datum158.translatedRoot
  t1 := Elkies28.K28Q061.datum159.translatedRoot
  t2 := Elkies28.K28Q061.datum160.translatedRoot
  exponent := Elkies28.K28Q061.datum158.exponent
  root0 := Elkies28.K28Q061.datum158.root
  root1 := Elkies28.K28Q061.datum159.root
  root2 := Elkies28.K28Q061.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41975, by decide⟩ ⟨41976, by decide⟩ ⟨41977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140665) = [(41975, 2), (41976, 2), (41977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum158 (mem209 Elkies28.K28Q061.datum158 hm0) ⟨41975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum159 (mem209 Elkies28.K28Q061.datum159 hm1) ⟨41976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum160 (mem209 Elkies28.K28Q061.datum160 hm2) ⟨41977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140665

namespace Row140666
local instance : Fact (Nat.Prime 507599) := ⟨Elkies28.K28Q061.datum164.prime⟩
noncomputable def split : SplitData 507599 where
  t0 := Elkies28.K28Q061.datum164.translatedRoot
  t1 := Elkies28.K28Q061.datum165.translatedRoot
  t2 := Elkies28.K28Q061.datum166.translatedRoot
  exponent := Elkies28.K28Q061.datum164.exponent
  root0 := Elkies28.K28Q061.datum164.root
  root1 := Elkies28.K28Q061.datum165.root
  root2 := Elkies28.K28Q061.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41981, by decide⟩ ⟨41982, by decide⟩ ⟨41983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140666) = [(41981, 2), (41982, 2), (41983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum164 (mem209 Elkies28.K28Q061.datum164 hm0) ⟨41981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum165 (mem209 Elkies28.K28Q061.datum165 hm1) ⟨41982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum166 (mem209 Elkies28.K28Q061.datum166 hm2) ⟨41983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140666

namespace Row140667
local instance : Fact (Nat.Prime 507697) := ⟨Elkies28.K28Q061.datum172.prime⟩
noncomputable def split : SplitData 507697 where
  t0 := Elkies28.K28Q061.datum172.translatedRoot
  t1 := Elkies28.K28Q061.datum173.translatedRoot
  t2 := Elkies28.K28Q061.datum174.translatedRoot
  exponent := Elkies28.K28Q061.datum172.exponent
  root0 := Elkies28.K28Q061.datum172.root
  root1 := Elkies28.K28Q061.datum173.root
  root2 := Elkies28.K28Q061.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41989, by decide⟩ ⟨41990, by decide⟩ ⟨41991, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140667) = [(41989, 2), (41990, 2), (41991, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum172 (mem209 Elkies28.K28Q061.datum172 hm0) ⟨41989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum173 (mem209 Elkies28.K28Q061.datum173 hm1) ⟨41990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum174 (mem209 Elkies28.K28Q061.datum174 hm2) ⟨41991, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140667

namespace Row140668
local instance : Fact (Nat.Prime 507713) := ⟨Elkies28.K28Q061.datum175.prime⟩
noncomputable def split : SplitData 507713 where
  t0 := Elkies28.K28Q061.datum175.translatedRoot
  t1 := Elkies28.K28Q061.datum176.translatedRoot
  t2 := Elkies28.K28Q061.datum177.translatedRoot
  exponent := Elkies28.K28Q061.datum175.exponent
  root0 := Elkies28.K28Q061.datum175.root
  root1 := Elkies28.K28Q061.datum176.root
  root2 := Elkies28.K28Q061.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41992, by decide⟩ ⟨41993, by decide⟩ ⟨41994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140668) = [(41992, 2), (41993, 2), (41994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum175 (mem209 Elkies28.K28Q061.datum175 hm0) ⟨41992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum176 (mem209 Elkies28.K28Q061.datum176 hm1) ⟨41993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum177 (mem209 Elkies28.K28Q061.datum177 hm2) ⟨41994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140668

namespace Row140669
local instance : Fact (Nat.Prime 507827) := ⟨Elkies28.K28Q061.datum184.prime⟩
noncomputable def split : SplitData 507827 where
  t0 := Elkies28.K28Q061.datum184.translatedRoot
  t1 := Elkies28.K28Q061.datum185.translatedRoot
  t2 := Elkies28.K28Q061.datum186.translatedRoot
  exponent := Elkies28.K28Q061.datum184.exponent
  root0 := Elkies28.K28Q061.datum184.root
  root1 := Elkies28.K28Q061.datum185.root
  root2 := Elkies28.K28Q061.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42001, by decide⟩ ⟨42002, by decide⟩ ⟨42003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140669) = [(42001, 2), (42002, 2), (42003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum184 (mem210 Elkies28.K28Q061.datum184 hm0) ⟨42001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum185 (mem210 Elkies28.K28Q061.datum185 hm1) ⟨42002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum186 (mem210 Elkies28.K28Q061.datum186 hm2) ⟨42003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140669

namespace Row140670
local instance : Fact (Nat.Prime 507839) := ⟨Elkies28.K28Q061.datum187.prime⟩
noncomputable def split : SplitData 507839 where
  t0 := Elkies28.K28Q061.datum187.translatedRoot
  t1 := Elkies28.K28Q061.datum188.translatedRoot
  t2 := Elkies28.K28Q061.datum189.translatedRoot
  exponent := Elkies28.K28Q061.datum187.exponent
  root0 := Elkies28.K28Q061.datum187.root
  root1 := Elkies28.K28Q061.datum188.root
  root2 := Elkies28.K28Q061.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42004, by decide⟩ ⟨42005, by decide⟩ ⟨42006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140670) = [(42004, 2), (42005, 2), (42006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum187 (mem210 Elkies28.K28Q061.datum187 hm0) ⟨42004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum188 (mem210 Elkies28.K28Q061.datum188 hm1) ⟨42005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum189 (mem210 Elkies28.K28Q061.datum189 hm2) ⟨42006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140670

namespace Row140671
local instance : Fact (Nat.Prime 507961) := ⟨Elkies28.K28Q061.datum195.prime⟩
noncomputable def split : SplitData 507961 where
  t0 := Elkies28.K28Q061.datum195.translatedRoot
  t1 := Elkies28.K28Q061.datum196.translatedRoot
  t2 := Elkies28.K28Q061.datum197.translatedRoot
  exponent := Elkies28.K28Q061.datum195.exponent
  root0 := Elkies28.K28Q061.datum195.root
  root1 := Elkies28.K28Q061.datum196.root
  root2 := Elkies28.K28Q061.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42012, by decide⟩ ⟨42013, by decide⟩ ⟨42014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140671) = [(42012, 2), (42013, 2), (42014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum195 (mem210 Elkies28.K28Q061.datum195 hm0) ⟨42012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum196 (mem210 Elkies28.K28Q061.datum196 hm1) ⟨42013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum197 (mem210 Elkies28.K28Q061.datum197 hm2) ⟨42014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140671

namespace Row140672
local instance : Fact (Nat.Prime 508033) := ⟨Elkies28.K28Q061.datum201.prime⟩
noncomputable def split : SplitData 508033 where
  t0 := Elkies28.K28Q061.datum201.translatedRoot
  t1 := Elkies28.K28Q061.datum202.translatedRoot
  t2 := Elkies28.K28Q061.datum203.translatedRoot
  exponent := Elkies28.K28Q061.datum201.exponent
  root0 := Elkies28.K28Q061.datum201.root
  root1 := Elkies28.K28Q061.datum202.root
  root2 := Elkies28.K28Q061.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42018, by decide⟩ ⟨42019, by decide⟩ ⟨42020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140672) = [(42018, 2), (42019, 2), (42020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum201 (mem210 Elkies28.K28Q061.datum201 hm0) ⟨42018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum202 (mem210 Elkies28.K28Q061.datum202 hm1) ⟨42019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum203 (mem210 Elkies28.K28Q061.datum203 hm2) ⟨42020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140672

namespace Row140673
local instance : Fact (Nat.Prime 508103) := ⟨Elkies28.K28Q061.datum206.prime⟩
noncomputable def split : SplitData 508103 where
  t0 := Elkies28.K28Q061.datum206.translatedRoot
  t1 := Elkies28.K28Q061.datum207.translatedRoot
  t2 := Elkies28.K28Q061.datum208.translatedRoot
  exponent := Elkies28.K28Q061.datum206.exponent
  root0 := Elkies28.K28Q061.datum206.root
  root1 := Elkies28.K28Q061.datum207.root
  root2 := Elkies28.K28Q061.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42023, by decide⟩ ⟨42024, by decide⟩ ⟨42025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140673) = [(42023, 2), (42024, 2), (42025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum206 (mem210 Elkies28.K28Q061.datum206 hm0) ⟨42023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum207 (mem210 Elkies28.K28Q061.datum207 hm1) ⟨42024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum208 (mem210 Elkies28.K28Q061.datum208 hm2) ⟨42025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140673

namespace Row140674
local instance : Fact (Nat.Prime 508129) := ⟨Elkies28.K28Q061.datum209.prime⟩
noncomputable def split : SplitData 508129 where
  t0 := Elkies28.K28Q061.datum209.translatedRoot
  t1 := Elkies28.K28Q061.datum210.translatedRoot
  t2 := Elkies28.K28Q061.datum211.translatedRoot
  exponent := Elkies28.K28Q061.datum209.exponent
  root0 := Elkies28.K28Q061.datum209.root
  root1 := Elkies28.K28Q061.datum210.root
  root2 := Elkies28.K28Q061.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42026, by decide⟩ ⟨42027, by decide⟩ ⟨42028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140674) = [(42026, 2), (42027, 2), (42028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum209 (mem210 Elkies28.K28Q061.datum209 hm0) ⟨42026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum210 (mem210 Elkies28.K28Q061.datum210 hm1) ⟨42027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum211 (mem210 Elkies28.K28Q061.datum211 hm2) ⟨42028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140674

namespace Row140675
local instance : Fact (Nat.Prime 508259) := ⟨Elkies28.K28Q061.datum214.prime⟩
noncomputable def split : SplitData 508259 where
  t0 := Elkies28.K28Q061.datum214.translatedRoot
  t1 := Elkies28.K28Q061.datum215.translatedRoot
  t2 := Elkies28.K28Q061.datum216.translatedRoot
  exponent := Elkies28.K28Q061.datum214.exponent
  root0 := Elkies28.K28Q061.datum214.root
  root1 := Elkies28.K28Q061.datum215.root
  root2 := Elkies28.K28Q061.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42031, by decide⟩ ⟨42032, by decide⟩ ⟨42033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140675) = [(42031, 2), (42032, 2), (42033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum214 (mem210 Elkies28.K28Q061.datum214 hm0) ⟨42031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum215 (mem210 Elkies28.K28Q061.datum215 hm1) ⟨42032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum216 (mem210 Elkies28.K28Q061.datum216 hm2) ⟨42033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140675

namespace Row140676
local instance : Fact (Nat.Prime 508271) := ⟨Elkies28.K28Q061.datum217.prime⟩
noncomputable def split : SplitData 508271 where
  t0 := Elkies28.K28Q061.datum217.translatedRoot
  t1 := Elkies28.K28Q061.datum218.translatedRoot
  t2 := Elkies28.K28Q061.datum219.translatedRoot
  exponent := Elkies28.K28Q061.datum217.exponent
  root0 := Elkies28.K28Q061.datum217.root
  root1 := Elkies28.K28Q061.datum218.root
  root2 := Elkies28.K28Q061.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42034, by decide⟩ ⟨42035, by decide⟩ ⟨42036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140676) = [(42034, 2), (42035, 2), (42036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum217 (mem210 Elkies28.K28Q061.datum217 hm0) ⟨42034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum218 (mem210 Elkies28.K28Q061.datum218 hm1) ⟨42035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum219 (mem210 Elkies28.K28Q061.datum219 hm2) ⟨42036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140676

namespace Row140677
local instance : Fact (Nat.Prime 508327) := ⟨Elkies28.K28Q061.datum223.prime⟩
noncomputable def split : SplitData 508327 where
  t0 := Elkies28.K28Q061.datum223.translatedRoot
  t1 := Elkies28.K28Q061.datum224.translatedRoot
  t2 := Elkies28.K28Q061.datum225.translatedRoot
  exponent := Elkies28.K28Q061.datum223.exponent
  root0 := Elkies28.K28Q061.datum223.root
  root1 := Elkies28.K28Q061.datum224.root
  root2 := Elkies28.K28Q061.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42040, by decide⟩ ⟨42041, by decide⟩ ⟨42042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140677) = [(42040, 2), (42041, 2), (42042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum223 (mem210 Elkies28.K28Q061.datum223 hm0) ⟨42040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum224 (mem210 Elkies28.K28Q061.datum224 hm1) ⟨42041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum225 (mem210 Elkies28.K28Q061.datum225 hm2) ⟨42042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140677

namespace Row140678
local instance : Fact (Nat.Prime 508549) := ⟨Elkies28.K28Q061.datum230.prime⟩
noncomputable def split : SplitData 508549 where
  t0 := Elkies28.K28Q061.datum230.translatedRoot
  t1 := Elkies28.K28Q061.datum231.translatedRoot
  t2 := Elkies28.K28Q061.datum232.translatedRoot
  exponent := Elkies28.K28Q061.datum230.exponent
  root0 := Elkies28.K28Q061.datum230.root
  root1 := Elkies28.K28Q061.datum231.root
  root2 := Elkies28.K28Q061.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42047, by decide⟩ ⟨42048, by decide⟩ ⟨42049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140678) = [(42047, 2), (42048, 2), (42049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum230 (mem210 Elkies28.K28Q061.datum230 hm0) ⟨42047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum231 (mem210 Elkies28.K28Q061.datum231 hm1) ⟨42048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum232 (mem210 Elkies28.K28Q061.datum232 hm2) ⟨42049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140678

namespace Row140679
local instance : Fact (Nat.Prime 508577) := ⟨Elkies28.K28Q061.datum234.prime⟩
noncomputable def split : SplitData 508577 where
  t0 := Elkies28.K28Q061.datum234.translatedRoot
  t1 := Elkies28.K28Q061.datum235.translatedRoot
  t2 := Elkies28.K28Q061.datum236.translatedRoot
  exponent := Elkies28.K28Q061.datum234.exponent
  root0 := Elkies28.K28Q061.datum234.root
  root1 := Elkies28.K28Q061.datum235.root
  root2 := Elkies28.K28Q061.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42051, by decide⟩ ⟨42052, by decide⟩ ⟨42053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140679) = [(42051, 2), (42052, 2), (42053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum234 (mem210 Elkies28.K28Q061.datum234 hm0) ⟨42051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum235 (mem210 Elkies28.K28Q061.datum235 hm1) ⟨42052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum236 (mem210 Elkies28.K28Q061.datum236 hm2) ⟨42053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140679

namespace Row140680
local instance : Fact (Nat.Prime 508901) := ⟨Elkies28.K28Q061.datum247.prime⟩
noncomputable def split : SplitData 508901 where
  t0 := Elkies28.K28Q061.datum247.translatedRoot
  t1 := Elkies28.K28Q061.datum248.translatedRoot
  t2 := Elkies28.K28Q061.datum249.translatedRoot
  exponent := Elkies28.K28Q061.datum247.exponent
  root0 := Elkies28.K28Q061.datum247.root
  root1 := Elkies28.K28Q061.datum248.root
  root2 := Elkies28.K28Q061.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42064, by decide⟩ ⟨42065, by decide⟩ ⟨42066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140680) = [(42064, 2), (42065, 2), (42066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum247 (mem210 Elkies28.K28Q061.datum247 hm0) ⟨42064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum248 (mem210 Elkies28.K28Q061.datum248 hm1) ⟨42065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum249 (mem210 Elkies28.K28Q061.datum249 hm2) ⟨42066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140680

namespace Row140681
local instance : Fact (Nat.Prime 508951) := ⟨Elkies28.K28Q061.datum254.prime⟩
noncomputable def split : SplitData 508951 where
  t0 := Elkies28.K28Q061.datum254.translatedRoot
  t1 := Elkies28.K28Q061.datum255.translatedRoot
  t2 := Elkies28.K28Q061.datum256.translatedRoot
  exponent := Elkies28.K28Q061.datum254.exponent
  root0 := Elkies28.K28Q061.datum254.root
  root1 := Elkies28.K28Q061.datum255.root
  root2 := Elkies28.K28Q061.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42071, by decide⟩ ⟨42072, by decide⟩ ⟨42073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140681) = [(42071, 2), (42072, 2), (42073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum254 (mem210 Elkies28.K28Q061.datum254 hm0) ⟨42071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum255 (mem210 Elkies28.K28Q061.datum255 hm1) ⟨42072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum256 (mem210 Elkies28.K28Q061.datum256 hm2) ⟨42073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140681

namespace Row140682
local instance : Fact (Nat.Prime 508961) := ⟨Elkies28.K28Q061.datum258.prime⟩
noncomputable def split : SplitData 508961 where
  t0 := Elkies28.K28Q061.datum258.translatedRoot
  t1 := Elkies28.K28Q061.datum259.translatedRoot
  t2 := Elkies28.K28Q061.datum260.translatedRoot
  exponent := Elkies28.K28Q061.datum258.exponent
  root0 := Elkies28.K28Q061.datum258.root
  root1 := Elkies28.K28Q061.datum259.root
  root2 := Elkies28.K28Q061.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42075, by decide⟩ ⟨42076, by decide⟩ ⟨42077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140682) = [(42075, 2), (42076, 2), (42077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum258 (mem210 Elkies28.K28Q061.datum258 hm0) ⟨42075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum259 (mem210 Elkies28.K28Q061.datum259 hm1) ⟨42076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum260 (mem210 Elkies28.K28Q061.datum260 hm2) ⟨42077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140682

namespace Row140683
local instance : Fact (Nat.Prime 509053) := ⟨Elkies28.K28Q061.datum264.prime⟩
noncomputable def split : SplitData 509053 where
  t0 := Elkies28.K28Q061.datum264.translatedRoot
  t1 := Elkies28.K28Q061.datum265.translatedRoot
  t2 := Elkies28.K28Q061.datum266.translatedRoot
  exponent := Elkies28.K28Q061.datum264.exponent
  root0 := Elkies28.K28Q061.datum264.root
  root1 := Elkies28.K28Q061.datum265.root
  root2 := Elkies28.K28Q061.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42081, by decide⟩ ⟨42082, by decide⟩ ⟨42083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140683) = [(42081, 2), (42082, 2), (42083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum264 (mem210 Elkies28.K28Q061.datum264 hm0) ⟨42081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum265 (mem210 Elkies28.K28Q061.datum265 hm1) ⟨42082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum266 (mem210 Elkies28.K28Q061.datum266 hm2) ⟨42083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140683

namespace Row140684
local instance : Fact (Nat.Prime 509087) := ⟨Elkies28.K28Q061.datum268.prime⟩
noncomputable def split : SplitData 509087 where
  t0 := Elkies28.K28Q061.datum268.translatedRoot
  t1 := Elkies28.K28Q061.datum269.translatedRoot
  t2 := Elkies28.K28Q061.datum270.translatedRoot
  exponent := Elkies28.K28Q061.datum268.exponent
  root0 := Elkies28.K28Q061.datum268.root
  root1 := Elkies28.K28Q061.datum269.root
  root2 := Elkies28.K28Q061.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42085, by decide⟩ ⟨42086, by decide⟩ ⟨42087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140684) = [(42085, 2), (42086, 2), (42087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum268 (mem210 Elkies28.K28Q061.datum268 hm0) ⟨42085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum269 (mem210 Elkies28.K28Q061.datum269 hm1) ⟨42086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum270 (mem210 Elkies28.K28Q061.datum270 hm2) ⟨42087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140684

namespace Row140685
local instance : Fact (Nat.Prime 509413) := ⟨Elkies28.K28Q061.datum279.prime⟩
noncomputable def split : SplitData 509413 where
  t0 := Elkies28.K28Q061.datum279.translatedRoot
  t1 := Elkies28.K28Q061.datum280.translatedRoot
  t2 := Elkies28.K28Q061.datum281.translatedRoot
  exponent := Elkies28.K28Q061.datum279.exponent
  root0 := Elkies28.K28Q061.datum279.root
  root1 := Elkies28.K28Q061.datum280.root
  root2 := Elkies28.K28Q061.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42096, by decide⟩ ⟨42097, by decide⟩ ⟨42098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140685) = [(42096, 2), (42097, 2), (42098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum279 (mem210 Elkies28.K28Q061.datum279 hm0) ⟨42096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum280 (mem210 Elkies28.K28Q061.datum280 hm1) ⟨42097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum281 (mem210 Elkies28.K28Q061.datum281 hm2) ⟨42098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140685

namespace Row140686
local instance : Fact (Nat.Prime 509441) := ⟨Elkies28.K28Q061.datum282.prime⟩
noncomputable def split : SplitData 509441 where
  t0 := Elkies28.K28Q061.datum282.translatedRoot
  t1 := Elkies28.K28Q061.datum283.translatedRoot
  t2 := Elkies28.K28Q061.datum284.translatedRoot
  exponent := Elkies28.K28Q061.datum282.exponent
  root0 := Elkies28.K28Q061.datum282.root
  root1 := Elkies28.K28Q061.datum283.root
  root2 := Elkies28.K28Q061.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42099, by decide⟩ ⟨42100, by decide⟩ ⟨42101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140686) = [(42099, 2), (42100, 2), (42101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum282 (mem210 Elkies28.K28Q061.datum282 hm0) ⟨42099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum283 (mem210 Elkies28.K28Q061.datum283 hm1) ⟨42100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum284 (mem210 Elkies28.K28Q061.datum284 hm2) ⟨42101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140686

namespace Row140687
local instance : Fact (Nat.Prime 509477) := ⟨Elkies28.K28Q061.datum285.prime⟩
noncomputable def split : SplitData 509477 where
  t0 := Elkies28.K28Q061.datum285.translatedRoot
  t1 := Elkies28.K28Q061.datum286.translatedRoot
  t2 := Elkies28.K28Q061.datum287.translatedRoot
  exponent := Elkies28.K28Q061.datum285.exponent
  root0 := Elkies28.K28Q061.datum285.root
  root1 := Elkies28.K28Q061.datum286.root
  root2 := Elkies28.K28Q061.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42102, by decide⟩ ⟨42103, by decide⟩ ⟨42104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140687) = [(42102, 2), (42103, 2), (42104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum285 (mem210 Elkies28.K28Q061.datum285 hm0) ⟨42102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum286 (mem210 Elkies28.K28Q061.datum286 hm1) ⟨42103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum287 (mem210 Elkies28.K28Q061.datum287 hm2) ⟨42104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140687

namespace Row140688
local instance : Fact (Nat.Prime 509513) := ⟨Elkies28.K28Q061.datum288.prime⟩
noncomputable def split : SplitData 509513 where
  t0 := Elkies28.K28Q061.datum288.translatedRoot
  t1 := Elkies28.K28Q061.datum289.translatedRoot
  t2 := Elkies28.K28Q061.datum290.translatedRoot
  exponent := Elkies28.K28Q061.datum288.exponent
  root0 := Elkies28.K28Q061.datum288.root
  root1 := Elkies28.K28Q061.datum289.root
  root2 := Elkies28.K28Q061.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42105, by decide⟩ ⟨42106, by decide⟩ ⟨42107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140688) = [(42105, 2), (42106, 2), (42107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum288 (mem210 Elkies28.K28Q061.datum288 hm0) ⟨42105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum289 (mem210 Elkies28.K28Q061.datum289 hm1) ⟨42106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum290 (mem210 Elkies28.K28Q061.datum290 hm2) ⟨42107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140688

namespace Row140689
local instance : Fact (Nat.Prime 509687) := ⟨Elkies28.K28Q061.datum301.prime⟩
noncomputable def split : SplitData 509687 where
  t0 := Elkies28.K28Q061.datum301.translatedRoot
  t1 := Elkies28.K28Q061.datum302.translatedRoot
  t2 := Elkies28.K28Q061.datum303.translatedRoot
  exponent := Elkies28.K28Q061.datum301.exponent
  root0 := Elkies28.K28Q061.datum301.root
  root1 := Elkies28.K28Q061.datum302.root
  root2 := Elkies28.K28Q061.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42118, by decide⟩ ⟨42119, by decide⟩ ⟨42120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140689) = [(42118, 2), (42119, 2), (42120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum301 (mem210 Elkies28.K28Q061.datum301 hm0) ⟨42118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum302 (mem210 Elkies28.K28Q061.datum302 hm1) ⟨42119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum303 (mem210 Elkies28.K28Q061.datum303 hm2) ⟨42120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140689

namespace Row140690
local instance : Fact (Nat.Prime 509689) := ⟨Elkies28.K28Q061.datum304.prime⟩
noncomputable def split : SplitData 509689 where
  t0 := Elkies28.K28Q061.datum304.translatedRoot
  t1 := Elkies28.K28Q061.datum305.translatedRoot
  t2 := Elkies28.K28Q061.datum306.translatedRoot
  exponent := Elkies28.K28Q061.datum304.exponent
  root0 := Elkies28.K28Q061.datum304.root
  root1 := Elkies28.K28Q061.datum305.root
  root2 := Elkies28.K28Q061.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42121, by decide⟩ ⟨42122, by decide⟩ ⟨42123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140690) = [(42121, 2), (42122, 2), (42123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum304 (mem210 Elkies28.K28Q061.datum304 hm0) ⟨42121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum305 (mem210 Elkies28.K28Q061.datum305 hm1) ⟨42122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum306 (mem210 Elkies28.K28Q061.datum306 hm2) ⟨42123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140690

namespace Row140691
local instance : Fact (Nat.Prime 509699) := ⟨Elkies28.K28Q061.datum307.prime⟩
noncomputable def split : SplitData 509699 where
  t0 := Elkies28.K28Q061.datum307.translatedRoot
  t1 := Elkies28.K28Q061.datum308.translatedRoot
  t2 := Elkies28.K28Q061.datum309.translatedRoot
  exponent := Elkies28.K28Q061.datum307.exponent
  root0 := Elkies28.K28Q061.datum307.root
  root1 := Elkies28.K28Q061.datum308.root
  root2 := Elkies28.K28Q061.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42124, by decide⟩ ⟨42125, by decide⟩ ⟨42126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140691) = [(42124, 2), (42125, 2), (42126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum307 (mem210 Elkies28.K28Q061.datum307 hm0) ⟨42124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum308 (mem210 Elkies28.K28Q061.datum308 hm1) ⟨42125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum309 (mem210 Elkies28.K28Q061.datum309 hm2) ⟨42126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140691

namespace Row140692
local instance : Fact (Nat.Prime 509909) := ⟨Elkies28.K28Q061.datum320.prime⟩
noncomputable def split : SplitData 509909 where
  t0 := Elkies28.K28Q061.datum320.translatedRoot
  t1 := Elkies28.K28Q061.datum321.translatedRoot
  t2 := Elkies28.K28Q061.datum322.translatedRoot
  exponent := Elkies28.K28Q061.datum320.exponent
  root0 := Elkies28.K28Q061.datum320.root
  root1 := Elkies28.K28Q061.datum321.root
  root2 := Elkies28.K28Q061.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42137, by decide⟩ ⟨42138, by decide⟩ ⟨42139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140692) = [(42137, 2), (42138, 2), (42139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum320 (mem210 Elkies28.K28Q061.datum320 hm0) ⟨42137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum321 (mem210 Elkies28.K28Q061.datum321 hm1) ⟨42138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum322 (mem210 Elkies28.K28Q061.datum322 hm2) ⟨42139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140692

namespace Row140693
local instance : Fact (Nat.Prime 510061) := ⟨Elkies28.K28Q061.datum329.prime⟩
noncomputable def split : SplitData 510061 where
  t0 := Elkies28.K28Q061.datum329.translatedRoot
  t1 := Elkies28.K28Q061.datum330.translatedRoot
  t2 := Elkies28.K28Q061.datum331.translatedRoot
  exponent := Elkies28.K28Q061.datum329.exponent
  root0 := Elkies28.K28Q061.datum329.root
  root1 := Elkies28.K28Q061.datum330.root
  root2 := Elkies28.K28Q061.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42146, by decide⟩ ⟨42147, by decide⟩ ⟨42148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140693) = [(42146, 2), (42147, 2), (42148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum329 (mem210 Elkies28.K28Q061.datum329 hm0) ⟨42146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum330 (mem210 Elkies28.K28Q061.datum330 hm1) ⟨42147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum331 (mem210 Elkies28.K28Q061.datum331 hm2) ⟨42148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140693

namespace Row140694
local instance : Fact (Nat.Prime 510073) := ⟨Elkies28.K28Q061.datum333.prime⟩
noncomputable def split : SplitData 510073 where
  t0 := Elkies28.K28Q061.datum333.translatedRoot
  t1 := Elkies28.K28Q061.datum334.translatedRoot
  t2 := Elkies28.K28Q061.datum335.translatedRoot
  exponent := Elkies28.K28Q061.datum333.exponent
  root0 := Elkies28.K28Q061.datum333.root
  root1 := Elkies28.K28Q061.datum334.root
  root2 := Elkies28.K28Q061.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42150, by decide⟩ ⟨42151, by decide⟩ ⟨42152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140694) = [(42150, 2), (42151, 2), (42152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum333 (mem210 Elkies28.K28Q061.datum333 hm0) ⟨42150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum334 (mem210 Elkies28.K28Q061.datum334 hm1) ⟨42151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum335 (mem210 Elkies28.K28Q061.datum335 hm2) ⟨42152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140694

namespace Row140695
local instance : Fact (Nat.Prime 510089) := ⟨Elkies28.K28Q061.datum338.prime⟩
noncomputable def split : SplitData 510089 where
  t0 := Elkies28.K28Q061.datum338.translatedRoot
  t1 := Elkies28.K28Q061.datum339.translatedRoot
  t2 := Elkies28.K28Q061.datum340.translatedRoot
  exponent := Elkies28.K28Q061.datum338.exponent
  root0 := Elkies28.K28Q061.datum338.root
  root1 := Elkies28.K28Q061.datum339.root
  root2 := Elkies28.K28Q061.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42155, by decide⟩ ⟨42156, by decide⟩ ⟨42157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140695) = [(42155, 2), (42156, 2), (42157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum338 (mem210 Elkies28.K28Q061.datum338 hm0) ⟨42155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum339 (mem210 Elkies28.K28Q061.datum339 hm1) ⟨42156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum340 (mem210 Elkies28.K28Q061.datum340 hm2) ⟨42157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140695

namespace Row140696
local instance : Fact (Nat.Prime 510199) := ⟨Elkies28.K28Q061.datum344.prime⟩
noncomputable def split : SplitData 510199 where
  t0 := Elkies28.K28Q061.datum344.translatedRoot
  t1 := Elkies28.K28Q061.datum345.translatedRoot
  t2 := Elkies28.K28Q061.datum346.translatedRoot
  exponent := Elkies28.K28Q061.datum344.exponent
  root0 := Elkies28.K28Q061.datum344.root
  root1 := Elkies28.K28Q061.datum345.root
  root2 := Elkies28.K28Q061.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42161, by decide⟩ ⟨42162, by decide⟩ ⟨42163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140696) = [(42161, 2), (42162, 2), (42163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum344 (mem210 Elkies28.K28Q061.datum344 hm0) ⟨42161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum345 (mem210 Elkies28.K28Q061.datum345 hm1) ⟨42162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum346 (mem210 Elkies28.K28Q061.datum346 hm2) ⟨42163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140696

namespace Row140697
local instance : Fact (Nat.Prime 510241) := ⟨Elkies28.K28Q061.datum348.prime⟩
noncomputable def split : SplitData 510241 where
  t0 := Elkies28.K28Q061.datum348.translatedRoot
  t1 := Elkies28.K28Q061.datum349.translatedRoot
  t2 := Elkies28.K28Q061.datum350.translatedRoot
  exponent := Elkies28.K28Q061.datum348.exponent
  root0 := Elkies28.K28Q061.datum348.root
  root1 := Elkies28.K28Q061.datum349.root
  root2 := Elkies28.K28Q061.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42165, by decide⟩ ⟨42166, by decide⟩ ⟨42167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140697) = [(42165, 2), (42166, 2), (42167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum348 (mem210 Elkies28.K28Q061.datum348 hm0) ⟨42165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum349 (mem210 Elkies28.K28Q061.datum349 hm1) ⟨42166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum350 (mem210 Elkies28.K28Q061.datum350 hm2) ⟨42167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140697

namespace Row140698
local instance : Fact (Nat.Prime 510247) := ⟨Elkies28.K28Q061.datum351.prime⟩
noncomputable def split : SplitData 510247 where
  t0 := Elkies28.K28Q061.datum351.translatedRoot
  t1 := Elkies28.K28Q061.datum352.translatedRoot
  t2 := Elkies28.K28Q061.datum353.translatedRoot
  exponent := Elkies28.K28Q061.datum351.exponent
  root0 := Elkies28.K28Q061.datum351.root
  root1 := Elkies28.K28Q061.datum352.root
  root2 := Elkies28.K28Q061.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42168, by decide⟩ ⟨42169, by decide⟩ ⟨42170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140698) = [(42168, 2), (42169, 2), (42170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum351 (mem210 Elkies28.K28Q061.datum351 hm0) ⟨42168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum352 (mem210 Elkies28.K28Q061.datum352 hm1) ⟨42169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum353 (mem210 Elkies28.K28Q061.datum353 hm2) ⟨42170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140698

namespace Row140699
local instance : Fact (Nat.Prime 510361) := ⟨Elkies28.K28Q061.datum359.prime⟩
noncomputable def split : SplitData 510361 where
  t0 := Elkies28.K28Q061.datum359.translatedRoot
  t1 := Elkies28.K28Q061.datum360.translatedRoot
  t2 := Elkies28.K28Q061.datum361.translatedRoot
  exponent := Elkies28.K28Q061.datum359.exponent
  root0 := Elkies28.K28Q061.datum359.root
  root1 := Elkies28.K28Q061.datum360.root
  root2 := Elkies28.K28Q061.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42176, by decide⟩ ⟨42177, by decide⟩ ⟨42178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140699) = [(42176, 2), (42177, 2), (42178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum359 (mem210 Elkies28.K28Q061.datum359 hm0) ⟨42176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum360 (mem210 Elkies28.K28Q061.datum360 hm1) ⟨42177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum361 (mem210 Elkies28.K28Q061.datum361 hm2) ⟨42178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140699

namespace Row140700
local instance : Fact (Nat.Prime 510449) := ⟨Elkies28.K28Q061.datum363.prime⟩
noncomputable def split : SplitData 510449 where
  t0 := Elkies28.K28Q061.datum363.translatedRoot
  t1 := Elkies28.K28Q061.datum364.translatedRoot
  t2 := Elkies28.K28Q061.datum365.translatedRoot
  exponent := Elkies28.K28Q061.datum363.exponent
  root0 := Elkies28.K28Q061.datum363.root
  root1 := Elkies28.K28Q061.datum364.root
  root2 := Elkies28.K28Q061.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42180, by decide⟩ ⟨42181, by decide⟩ ⟨42182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140700) = [(42180, 2), (42181, 2), (42182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum363 (mem210 Elkies28.K28Q061.datum363 hm0) ⟨42180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum364 (mem210 Elkies28.K28Q061.datum364 hm1) ⟨42181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum365 (mem210 Elkies28.K28Q061.datum365 hm2) ⟨42182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140700

namespace Row140701
local instance : Fact (Nat.Prime 510451) := ⟨Elkies28.K28Q061.datum366.prime⟩
noncomputable def split : SplitData 510451 where
  t0 := Elkies28.K28Q061.datum366.translatedRoot
  t1 := Elkies28.K28Q061.datum367.translatedRoot
  t2 := Elkies28.K28Q061.datum368.translatedRoot
  exponent := Elkies28.K28Q061.datum366.exponent
  root0 := Elkies28.K28Q061.datum366.root
  root1 := Elkies28.K28Q061.datum367.root
  root2 := Elkies28.K28Q061.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42183, by decide⟩ ⟨42184, by decide⟩ ⟨42185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140701) = [(42183, 2), (42184, 2), (42185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum366 (mem210 Elkies28.K28Q061.datum366 hm0) ⟨42183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum367 (mem210 Elkies28.K28Q061.datum367 hm1) ⟨42184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum368 (mem210 Elkies28.K28Q061.datum368 hm2) ⟨42185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140701

namespace Row140702
local instance : Fact (Nat.Prime 510457) := ⟨Elkies28.K28Q061.datum369.prime⟩
noncomputable def split : SplitData 510457 where
  t0 := Elkies28.K28Q061.datum369.translatedRoot
  t1 := Elkies28.K28Q061.datum370.translatedRoot
  t2 := Elkies28.K28Q061.datum371.translatedRoot
  exponent := Elkies28.K28Q061.datum369.exponent
  root0 := Elkies28.K28Q061.datum369.root
  root1 := Elkies28.K28Q061.datum370.root
  root2 := Elkies28.K28Q061.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42186, by decide⟩ ⟨42187, by decide⟩ ⟨42188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140702) = [(42186, 2), (42187, 2), (42188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum369 (mem210 Elkies28.K28Q061.datum369 hm0) ⟨42186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum370 (mem210 Elkies28.K28Q061.datum370 hm1) ⟨42187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum371 (mem210 Elkies28.K28Q061.datum371 hm2) ⟨42188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140702

namespace Row140703
local instance : Fact (Nat.Prime 510553) := ⟨Elkies28.K28Q061.datum374.prime⟩
noncomputable def split : SplitData 510553 where
  t0 := Elkies28.K28Q061.datum374.translatedRoot
  t1 := Elkies28.K28Q061.datum375.translatedRoot
  t2 := Elkies28.K28Q061.datum376.translatedRoot
  exponent := Elkies28.K28Q061.datum374.exponent
  root0 := Elkies28.K28Q061.datum374.root
  root1 := Elkies28.K28Q061.datum375.root
  root2 := Elkies28.K28Q061.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42191, by decide⟩ ⟨42192, by decide⟩ ⟨42193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140703) = [(42191, 2), (42192, 2), (42193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ Elkies28.K28C210.rawData := by simp [Elkies28.K28C210.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum374 (mem210 Elkies28.K28Q061.datum374 hm0) ⟨42191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum375 (mem210 Elkies28.K28Q061.datum375 hm1) ⟨42192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum376 (mem210 Elkies28.K28Q061.datum376 hm2) ⟨42193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140703

namespace Row140704
local instance : Fact (Nat.Prime 510817) := ⟨Elkies28.K28Q061.datum388.prime⟩
noncomputable def split : SplitData 510817 where
  t0 := Elkies28.K28Q061.datum388.translatedRoot
  t1 := Elkies28.K28Q061.datum389.translatedRoot
  t2 := Elkies28.K28Q061.datum390.translatedRoot
  exponent := Elkies28.K28Q061.datum388.exponent
  root0 := Elkies28.K28Q061.datum388.root
  root1 := Elkies28.K28Q061.datum389.root
  root2 := Elkies28.K28Q061.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42205, by decide⟩ ⟨42206, by decide⟩ ⟨42207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140704) = [(42205, 2), (42206, 2), (42207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum388 (mem211 Elkies28.K28Q061.datum388 hm0) ⟨42205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum389 (mem211 Elkies28.K28Q061.datum389 hm1) ⟨42206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum390 (mem211 Elkies28.K28Q061.datum390 hm2) ⟨42207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140704

namespace Row140705
local instance : Fact (Nat.Prime 510827) := ⟨Elkies28.K28Q061.datum392.prime⟩
noncomputable def split : SplitData 510827 where
  t0 := Elkies28.K28Q061.datum392.translatedRoot
  t1 := Elkies28.K28Q061.datum393.translatedRoot
  t2 := Elkies28.K28Q061.datum394.translatedRoot
  exponent := Elkies28.K28Q061.datum392.exponent
  root0 := Elkies28.K28Q061.datum392.root
  root1 := Elkies28.K28Q061.datum393.root
  root2 := Elkies28.K28Q061.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42209, by decide⟩ ⟨42210, by decide⟩ ⟨42211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140705) = [(42209, 2), (42210, 2), (42211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum392 (mem211 Elkies28.K28Q061.datum392 hm0) ⟨42209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum393 (mem211 Elkies28.K28Q061.datum393 hm1) ⟨42210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum394 (mem211 Elkies28.K28Q061.datum394 hm2) ⟨42211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140705

namespace Row140706
local instance : Fact (Nat.Prime 510847) := ⟨Elkies28.K28Q061.datum395.prime⟩
noncomputable def split : SplitData 510847 where
  t0 := Elkies28.K28Q061.datum395.translatedRoot
  t1 := Elkies28.K28Q061.datum396.translatedRoot
  t2 := Elkies28.K28Q061.datum397.translatedRoot
  exponent := Elkies28.K28Q061.datum395.exponent
  root0 := Elkies28.K28Q061.datum395.root
  root1 := Elkies28.K28Q061.datum396.root
  root2 := Elkies28.K28Q061.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42212, by decide⟩ ⟨42213, by decide⟩ ⟨42214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140706) = [(42212, 2), (42213, 2), (42214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum395 (mem211 Elkies28.K28Q061.datum395 hm0) ⟨42212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum396 (mem211 Elkies28.K28Q061.datum396 hm1) ⟨42213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum397 (mem211 Elkies28.K28Q061.datum397 hm2) ⟨42214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140706

namespace Row140707
local instance : Fact (Nat.Prime 510989) := ⟨Elkies28.K28Q062.datum003.prime⟩
noncomputable def split : SplitData 510989 where
  t0 := Elkies28.K28Q062.datum003.translatedRoot
  t1 := Elkies28.K28Q062.datum004.translatedRoot
  t2 := Elkies28.K28Q062.datum005.translatedRoot
  exponent := Elkies28.K28Q062.datum003.exponent
  root0 := Elkies28.K28Q062.datum003.root
  root1 := Elkies28.K28Q062.datum004.root
  root2 := Elkies28.K28Q062.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42220, by decide⟩ ⟨42221, by decide⟩ ⟨42222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140707) = [(42220, 2), (42221, 2), (42222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum003 (mem211 Elkies28.K28Q062.datum003 hm0) ⟨42220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum004 (mem211 Elkies28.K28Q062.datum004 hm1) ⟨42221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum005 (mem211 Elkies28.K28Q062.datum005 hm2) ⟨42222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140707

namespace Row140708
local instance : Fact (Nat.Prime 511033) := ⟨Elkies28.K28Q062.datum007.prime⟩
noncomputable def split : SplitData 511033 where
  t0 := Elkies28.K28Q062.datum007.translatedRoot
  t1 := Elkies28.K28Q062.datum008.translatedRoot
  t2 := Elkies28.K28Q062.datum009.translatedRoot
  exponent := Elkies28.K28Q062.datum007.exponent
  root0 := Elkies28.K28Q062.datum007.root
  root1 := Elkies28.K28Q062.datum008.root
  root2 := Elkies28.K28Q062.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42224, by decide⟩ ⟨42225, by decide⟩ ⟨42226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140708) = [(42224, 2), (42225, 2), (42226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum007 (mem211 Elkies28.K28Q062.datum007 hm0) ⟨42224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum008 (mem211 Elkies28.K28Q062.datum008 hm1) ⟨42225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum009 (mem211 Elkies28.K28Q062.datum009 hm2) ⟨42226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140708

namespace Row140709
local instance : Fact (Nat.Prime 511109) := ⟨Elkies28.K28Q062.datum013.prime⟩
noncomputable def split : SplitData 511109 where
  t0 := Elkies28.K28Q062.datum013.translatedRoot
  t1 := Elkies28.K28Q062.datum014.translatedRoot
  t2 := Elkies28.K28Q062.datum015.translatedRoot
  exponent := Elkies28.K28Q062.datum013.exponent
  root0 := Elkies28.K28Q062.datum013.root
  root1 := Elkies28.K28Q062.datum014.root
  root2 := Elkies28.K28Q062.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42230, by decide⟩ ⟨42231, by decide⟩ ⟨42232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140709) = [(42230, 2), (42231, 2), (42232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum013 (mem211 Elkies28.K28Q062.datum013 hm0) ⟨42230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum014 (mem211 Elkies28.K28Q062.datum014 hm1) ⟨42231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum015 (mem211 Elkies28.K28Q062.datum015 hm2) ⟨42232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140709

namespace Row140710
local instance : Fact (Nat.Prime 511163) := ⟨Elkies28.K28Q062.datum019.prime⟩
noncomputable def split : SplitData 511163 where
  t0 := Elkies28.K28Q062.datum019.translatedRoot
  t1 := Elkies28.K28Q062.datum020.translatedRoot
  t2 := Elkies28.K28Q062.datum021.translatedRoot
  exponent := Elkies28.K28Q062.datum019.exponent
  root0 := Elkies28.K28Q062.datum019.root
  root1 := Elkies28.K28Q062.datum020.root
  root2 := Elkies28.K28Q062.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42236, by decide⟩ ⟨42237, by decide⟩ ⟨42238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140710) = [(42236, 2), (42237, 2), (42238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum019 (mem211 Elkies28.K28Q062.datum019 hm0) ⟨42236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum020 (mem211 Elkies28.K28Q062.datum020 hm1) ⟨42237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum021 (mem211 Elkies28.K28Q062.datum021 hm2) ⟨42238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140710

namespace Row140711
local instance : Fact (Nat.Prime 511223) := ⟨Elkies28.K28Q062.datum026.prime⟩
noncomputable def split : SplitData 511223 where
  t0 := Elkies28.K28Q062.datum026.translatedRoot
  t1 := Elkies28.K28Q062.datum027.translatedRoot
  t2 := Elkies28.K28Q062.datum028.translatedRoot
  exponent := Elkies28.K28Q062.datum026.exponent
  root0 := Elkies28.K28Q062.datum026.root
  root1 := Elkies28.K28Q062.datum027.root
  root2 := Elkies28.K28Q062.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42243, by decide⟩ ⟨42244, by decide⟩ ⟨42245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140711) = [(42243, 2), (42244, 2), (42245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum026 (mem211 Elkies28.K28Q062.datum026 hm0) ⟨42243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum027 (mem211 Elkies28.K28Q062.datum027 hm1) ⟨42244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum028 (mem211 Elkies28.K28Q062.datum028 hm2) ⟨42245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140711

namespace Row140712
local instance : Fact (Nat.Prime 511289) := ⟨Elkies28.K28Q062.datum032.prime⟩
noncomputable def split : SplitData 511289 where
  t0 := Elkies28.K28Q062.datum032.translatedRoot
  t1 := Elkies28.K28Q062.datum033.translatedRoot
  t2 := Elkies28.K28Q062.datum034.translatedRoot
  exponent := Elkies28.K28Q062.datum032.exponent
  root0 := Elkies28.K28Q062.datum032.root
  root1 := Elkies28.K28Q062.datum033.root
  root2 := Elkies28.K28Q062.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42249, by decide⟩ ⟨42250, by decide⟩ ⟨42251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140712) = [(42249, 2), (42250, 2), (42251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum032 (mem211 Elkies28.K28Q062.datum032 hm0) ⟨42249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum033 (mem211 Elkies28.K28Q062.datum033 hm1) ⟨42250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum034 (mem211 Elkies28.K28Q062.datum034 hm2) ⟨42251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140712

namespace Row140713
local instance : Fact (Nat.Prime 511327) := ⟨Elkies28.K28Q062.datum036.prime⟩
noncomputable def split : SplitData 511327 where
  t0 := Elkies28.K28Q062.datum036.translatedRoot
  t1 := Elkies28.K28Q062.datum037.translatedRoot
  t2 := Elkies28.K28Q062.datum038.translatedRoot
  exponent := Elkies28.K28Q062.datum036.exponent
  root0 := Elkies28.K28Q062.datum036.root
  root1 := Elkies28.K28Q062.datum037.root
  root2 := Elkies28.K28Q062.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42253, by decide⟩ ⟨42254, by decide⟩ ⟨42255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140713) = [(42253, 2), (42254, 2), (42255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum036 (mem211 Elkies28.K28Q062.datum036 hm0) ⟨42253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum037 (mem211 Elkies28.K28Q062.datum037 hm1) ⟨42254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum038 (mem211 Elkies28.K28Q062.datum038 hm2) ⟨42255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140713

namespace Row140714
local instance : Fact (Nat.Prime 511391) := ⟨Elkies28.K28Q062.datum041.prime⟩
noncomputable def split : SplitData 511391 where
  t0 := Elkies28.K28Q062.datum041.translatedRoot
  t1 := Elkies28.K28Q062.datum042.translatedRoot
  t2 := Elkies28.K28Q062.datum043.translatedRoot
  exponent := Elkies28.K28Q062.datum041.exponent
  root0 := Elkies28.K28Q062.datum041.root
  root1 := Elkies28.K28Q062.datum042.root
  root2 := Elkies28.K28Q062.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42258, by decide⟩ ⟨42259, by decide⟩ ⟨42260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140714) = [(42258, 2), (42259, 2), (42260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum041 (mem211 Elkies28.K28Q062.datum041 hm0) ⟨42258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum042 (mem211 Elkies28.K28Q062.datum042 hm1) ⟨42259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum043 (mem211 Elkies28.K28Q062.datum043 hm2) ⟨42260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140714

namespace Row140715
local instance : Fact (Nat.Prime 511453) := ⟨Elkies28.K28Q062.datum046.prime⟩
noncomputable def split : SplitData 511453 where
  t0 := Elkies28.K28Q062.datum046.translatedRoot
  t1 := Elkies28.K28Q062.datum047.translatedRoot
  t2 := Elkies28.K28Q062.datum048.translatedRoot
  exponent := Elkies28.K28Q062.datum046.exponent
  root0 := Elkies28.K28Q062.datum046.root
  root1 := Elkies28.K28Q062.datum047.root
  root2 := Elkies28.K28Q062.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42263, by decide⟩ ⟨42264, by decide⟩ ⟨42265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140715) = [(42263, 2), (42264, 2), (42265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum046 (mem211 Elkies28.K28Q062.datum046 hm0) ⟨42263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum047 (mem211 Elkies28.K28Q062.datum047 hm1) ⟨42264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum048 (mem211 Elkies28.K28Q062.datum048 hm2) ⟨42265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140715

namespace Row140716
local instance : Fact (Nat.Prime 511457) := ⟨Elkies28.K28Q062.datum049.prime⟩
noncomputable def split : SplitData 511457 where
  t0 := Elkies28.K28Q062.datum049.translatedRoot
  t1 := Elkies28.K28Q062.datum050.translatedRoot
  t2 := Elkies28.K28Q062.datum051.translatedRoot
  exponent := Elkies28.K28Q062.datum049.exponent
  root0 := Elkies28.K28Q062.datum049.root
  root1 := Elkies28.K28Q062.datum050.root
  root2 := Elkies28.K28Q062.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42266, by decide⟩ ⟨42267, by decide⟩ ⟨42268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140716) = [(42266, 2), (42267, 2), (42268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum049 (mem211 Elkies28.K28Q062.datum049 hm0) ⟨42266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum050 (mem211 Elkies28.K28Q062.datum050 hm1) ⟨42267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum051 (mem211 Elkies28.K28Q062.datum051 hm2) ⟨42268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140716

namespace Row140717
local instance : Fact (Nat.Prime 511487) := ⟨Elkies28.K28Q062.datum054.prime⟩
noncomputable def split : SplitData 511487 where
  t0 := Elkies28.K28Q062.datum054.translatedRoot
  t1 := Elkies28.K28Q062.datum055.translatedRoot
  t2 := Elkies28.K28Q062.datum056.translatedRoot
  exponent := Elkies28.K28Q062.datum054.exponent
  root0 := Elkies28.K28Q062.datum054.root
  root1 := Elkies28.K28Q062.datum055.root
  root2 := Elkies28.K28Q062.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42271, by decide⟩ ⟨42272, by decide⟩ ⟨42273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140717) = [(42271, 2), (42272, 2), (42273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum054 (mem211 Elkies28.K28Q062.datum054 hm0) ⟨42271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum055 (mem211 Elkies28.K28Q062.datum055 hm1) ⟨42272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum056 (mem211 Elkies28.K28Q062.datum056 hm2) ⟨42273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140717

namespace Row140718
local instance : Fact (Nat.Prime 511541) := ⟨Elkies28.K28Q062.datum058.prime⟩
noncomputable def split : SplitData 511541 where
  t0 := Elkies28.K28Q062.datum058.translatedRoot
  t1 := Elkies28.K28Q062.datum059.translatedRoot
  t2 := Elkies28.K28Q062.datum060.translatedRoot
  exponent := Elkies28.K28Q062.datum058.exponent
  root0 := Elkies28.K28Q062.datum058.root
  root1 := Elkies28.K28Q062.datum059.root
  root2 := Elkies28.K28Q062.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42275, by decide⟩ ⟨42276, by decide⟩ ⟨42277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140718) = [(42275, 2), (42276, 2), (42277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum058 (mem211 Elkies28.K28Q062.datum058 hm0) ⟨42275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum059 (mem211 Elkies28.K28Q062.datum059 hm1) ⟨42276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum060 (mem211 Elkies28.K28Q062.datum060 hm2) ⟨42277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140718

namespace Row140719
local instance : Fact (Nat.Prime 511573) := ⟨Elkies28.K28Q062.datum063.prime⟩
noncomputable def split : SplitData 511573 where
  t0 := Elkies28.K28Q062.datum063.translatedRoot
  t1 := Elkies28.K28Q062.datum064.translatedRoot
  t2 := Elkies28.K28Q062.datum065.translatedRoot
  exponent := Elkies28.K28Q062.datum063.exponent
  root0 := Elkies28.K28Q062.datum063.root
  root1 := Elkies28.K28Q062.datum064.root
  root2 := Elkies28.K28Q062.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42280, by decide⟩ ⟨42281, by decide⟩ ⟨42282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140719) = [(42280, 2), (42281, 2), (42282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum063 (mem211 Elkies28.K28Q062.datum063 hm0) ⟨42280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum064 (mem211 Elkies28.K28Q062.datum064 hm1) ⟨42281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum065 (mem211 Elkies28.K28Q062.datum065 hm2) ⟨42282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140719

namespace Row140720
local instance : Fact (Nat.Prime 511579) := ⟨Elkies28.K28Q062.datum066.prime⟩
noncomputable def split : SplitData 511579 where
  t0 := Elkies28.K28Q062.datum066.translatedRoot
  t1 := Elkies28.K28Q062.datum067.translatedRoot
  t2 := Elkies28.K28Q062.datum068.translatedRoot
  exponent := Elkies28.K28Q062.datum066.exponent
  root0 := Elkies28.K28Q062.datum066.root
  root1 := Elkies28.K28Q062.datum067.root
  root2 := Elkies28.K28Q062.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42283, by decide⟩ ⟨42284, by decide⟩ ⟨42285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140720) = [(42283, 2), (42284, 2), (42285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum066 (mem211 Elkies28.K28Q062.datum066 hm0) ⟨42283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum067 (mem211 Elkies28.K28Q062.datum067 hm1) ⟨42284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum068 (mem211 Elkies28.K28Q062.datum068 hm2) ⟨42285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140720

namespace Row140721
local instance : Fact (Nat.Prime 511627) := ⟨Elkies28.K28Q062.datum072.prime⟩
noncomputable def split : SplitData 511627 where
  t0 := Elkies28.K28Q062.datum072.translatedRoot
  t1 := Elkies28.K28Q062.datum073.translatedRoot
  t2 := Elkies28.K28Q062.datum074.translatedRoot
  exponent := Elkies28.K28Q062.datum072.exponent
  root0 := Elkies28.K28Q062.datum072.root
  root1 := Elkies28.K28Q062.datum073.root
  root2 := Elkies28.K28Q062.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42289, by decide⟩ ⟨42290, by decide⟩ ⟨42291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140721) = [(42289, 2), (42290, 2), (42291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum072 (mem211 Elkies28.K28Q062.datum072 hm0) ⟨42289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum073 (mem211 Elkies28.K28Q062.datum073 hm1) ⟨42290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum074 (mem211 Elkies28.K28Q062.datum074 hm2) ⟨42291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140721

namespace Row140722
local instance : Fact (Nat.Prime 511633) := ⟨Elkies28.K28Q062.datum075.prime⟩
noncomputable def split : SplitData 511633 where
  t0 := Elkies28.K28Q062.datum075.translatedRoot
  t1 := Elkies28.K28Q062.datum076.translatedRoot
  t2 := Elkies28.K28Q062.datum077.translatedRoot
  exponent := Elkies28.K28Q062.datum075.exponent
  root0 := Elkies28.K28Q062.datum075.root
  root1 := Elkies28.K28Q062.datum076.root
  root2 := Elkies28.K28Q062.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42292, by decide⟩ ⟨42293, by decide⟩ ⟨42294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140722) = [(42292, 2), (42293, 2), (42294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum075 (mem211 Elkies28.K28Q062.datum075 hm0) ⟨42292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum076 (mem211 Elkies28.K28Q062.datum076 hm1) ⟨42293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum077 (mem211 Elkies28.K28Q062.datum077 hm2) ⟨42294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140722

namespace Row140723
local instance : Fact (Nat.Prime 511691) := ⟨Elkies28.K28Q062.datum078.prime⟩
noncomputable def split : SplitData 511691 where
  t0 := Elkies28.K28Q062.datum078.translatedRoot
  t1 := Elkies28.K28Q062.datum079.translatedRoot
  t2 := Elkies28.K28Q062.datum080.translatedRoot
  exponent := Elkies28.K28Q062.datum078.exponent
  root0 := Elkies28.K28Q062.datum078.root
  root1 := Elkies28.K28Q062.datum079.root
  root2 := Elkies28.K28Q062.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42295, by decide⟩ ⟨42296, by decide⟩ ⟨42297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140723) = [(42295, 2), (42296, 2), (42297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum078 (mem211 Elkies28.K28Q062.datum078 hm0) ⟨42295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum079 (mem211 Elkies28.K28Q062.datum079 hm1) ⟨42296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum080 (mem211 Elkies28.K28Q062.datum080 hm2) ⟨42297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140723

namespace Row140724
local instance : Fact (Nat.Prime 511873) := ⟨Elkies28.K28Q062.datum088.prime⟩
noncomputable def split : SplitData 511873 where
  t0 := Elkies28.K28Q062.datum088.translatedRoot
  t1 := Elkies28.K28Q062.datum089.translatedRoot
  t2 := Elkies28.K28Q062.datum090.translatedRoot
  exponent := Elkies28.K28Q062.datum088.exponent
  root0 := Elkies28.K28Q062.datum088.root
  root1 := Elkies28.K28Q062.datum089.root
  root2 := Elkies28.K28Q062.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42305, by decide⟩ ⟨42306, by decide⟩ ⟨42307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140724) = [(42305, 2), (42306, 2), (42307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum088 (mem211 Elkies28.K28Q062.datum088 hm0) ⟨42305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum089 (mem211 Elkies28.K28Q062.datum089 hm1) ⟨42306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum090 (mem211 Elkies28.K28Q062.datum090 hm2) ⟨42307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140724

namespace Row140725
local instance : Fact (Nat.Prime 512021) := ⟨Elkies28.K28Q062.datum101.prime⟩
noncomputable def split : SplitData 512021 where
  t0 := Elkies28.K28Q062.datum101.translatedRoot
  t1 := Elkies28.K28Q062.datum102.translatedRoot
  t2 := Elkies28.K28Q062.datum103.translatedRoot
  exponent := Elkies28.K28Q062.datum101.exponent
  root0 := Elkies28.K28Q062.datum101.root
  root1 := Elkies28.K28Q062.datum102.root
  root2 := Elkies28.K28Q062.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42318, by decide⟩ ⟨42319, by decide⟩ ⟨42320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140725) = [(42318, 2), (42319, 2), (42320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum101 (mem211 Elkies28.K28Q062.datum101 hm0) ⟨42318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum102 (mem211 Elkies28.K28Q062.datum102 hm1) ⟨42319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum103 (mem211 Elkies28.K28Q062.datum103 hm2) ⟨42320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140725

namespace Row140726
local instance : Fact (Nat.Prime 512093) := ⟨Elkies28.K28Q062.datum105.prime⟩
noncomputable def split : SplitData 512093 where
  t0 := Elkies28.K28Q062.datum105.translatedRoot
  t1 := Elkies28.K28Q062.datum106.translatedRoot
  t2 := Elkies28.K28Q062.datum107.translatedRoot
  exponent := Elkies28.K28Q062.datum105.exponent
  root0 := Elkies28.K28Q062.datum105.root
  root1 := Elkies28.K28Q062.datum106.root
  root2 := Elkies28.K28Q062.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42322, by decide⟩ ⟨42323, by decide⟩ ⟨42324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140726) = [(42322, 2), (42323, 2), (42324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum105 (mem211 Elkies28.K28Q062.datum105 hm0) ⟨42322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum106 (mem211 Elkies28.K28Q062.datum106 hm1) ⟨42323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum107 (mem211 Elkies28.K28Q062.datum107 hm2) ⟨42324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140726

namespace Row140727
local instance : Fact (Nat.Prime 512353) := ⟨Elkies28.K28Q062.datum115.prime⟩
noncomputable def split : SplitData 512353 where
  t0 := Elkies28.K28Q062.datum115.translatedRoot
  t1 := Elkies28.K28Q062.datum116.translatedRoot
  t2 := Elkies28.K28Q062.datum117.translatedRoot
  exponent := Elkies28.K28Q062.datum115.exponent
  root0 := Elkies28.K28Q062.datum115.root
  root1 := Elkies28.K28Q062.datum116.root
  root2 := Elkies28.K28Q062.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42332, by decide⟩ ⟨42333, by decide⟩ ⟨42334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140727) = [(42332, 2), (42333, 2), (42334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum115 (mem211 Elkies28.K28Q062.datum115 hm0) ⟨42332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum116 (mem211 Elkies28.K28Q062.datum116 hm1) ⟨42333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum117 (mem211 Elkies28.K28Q062.datum117 hm2) ⟨42334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140727

namespace Row140728
local instance : Fact (Nat.Prime 512429) := ⟨Elkies28.K28Q062.datum120.prime⟩
noncomputable def split : SplitData 512429 where
  t0 := Elkies28.K28Q062.datum120.translatedRoot
  t1 := Elkies28.K28Q062.datum121.translatedRoot
  t2 := Elkies28.K28Q062.datum122.translatedRoot
  exponent := Elkies28.K28Q062.datum120.exponent
  root0 := Elkies28.K28Q062.datum120.root
  root1 := Elkies28.K28Q062.datum121.root
  root2 := Elkies28.K28Q062.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42337, by decide⟩ ⟨42338, by decide⟩ ⟨42339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140728) = [(42337, 2), (42338, 2), (42339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum120 (mem211 Elkies28.K28Q062.datum120 hm0) ⟨42337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum121 (mem211 Elkies28.K28Q062.datum121 hm1) ⟨42338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum122 (mem211 Elkies28.K28Q062.datum122 hm2) ⟨42339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140728

namespace Row140729
local instance : Fact (Nat.Prime 512543) := ⟨Elkies28.K28Q062.datum128.prime⟩
noncomputable def split : SplitData 512543 where
  t0 := Elkies28.K28Q062.datum128.translatedRoot
  t1 := Elkies28.K28Q062.datum129.translatedRoot
  t2 := Elkies28.K28Q062.datum130.translatedRoot
  exponent := Elkies28.K28Q062.datum128.exponent
  root0 := Elkies28.K28Q062.datum128.root
  root1 := Elkies28.K28Q062.datum129.root
  root2 := Elkies28.K28Q062.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42345, by decide⟩ ⟨42346, by decide⟩ ⟨42347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140729) = [(42345, 2), (42346, 2), (42347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum128 (mem211 Elkies28.K28Q062.datum128 hm0) ⟨42345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum129 (mem211 Elkies28.K28Q062.datum129 hm1) ⟨42346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum130 (mem211 Elkies28.K28Q062.datum130 hm2) ⟨42347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140729

namespace Row140730
local instance : Fact (Nat.Prime 512593) := ⟨Elkies28.K28Q062.datum134.prime⟩
noncomputable def split : SplitData 512593 where
  t0 := Elkies28.K28Q062.datum134.translatedRoot
  t1 := Elkies28.K28Q062.datum135.translatedRoot
  t2 := Elkies28.K28Q062.datum136.translatedRoot
  exponent := Elkies28.K28Q062.datum134.exponent
  root0 := Elkies28.K28Q062.datum134.root
  root1 := Elkies28.K28Q062.datum135.root
  root2 := Elkies28.K28Q062.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42351, by decide⟩ ⟨42352, by decide⟩ ⟨42353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140730) = [(42351, 2), (42352, 2), (42353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum134 (mem211 Elkies28.K28Q062.datum134 hm0) ⟨42351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum135 (mem211 Elkies28.K28Q062.datum135 hm1) ⟨42352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum136 (mem211 Elkies28.K28Q062.datum136 hm2) ⟨42353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140730

namespace Row140731
local instance : Fact (Nat.Prime 512767) := ⟨Elkies28.K28Q062.datum147.prime⟩
noncomputable def split : SplitData 512767 where
  t0 := Elkies28.K28Q062.datum147.translatedRoot
  t1 := Elkies28.K28Q062.datum148.translatedRoot
  t2 := Elkies28.K28Q062.datum149.translatedRoot
  exponent := Elkies28.K28Q062.datum147.exponent
  root0 := Elkies28.K28Q062.datum147.root
  root1 := Elkies28.K28Q062.datum148.root
  root2 := Elkies28.K28Q062.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42364, by decide⟩ ⟨42365, by decide⟩ ⟨42366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140731) = [(42364, 2), (42365, 2), (42366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum147 (mem211 Elkies28.K28Q062.datum147 hm0) ⟨42364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum148 (mem211 Elkies28.K28Q062.datum148 hm1) ⟨42365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum149 (mem211 Elkies28.K28Q062.datum149 hm2) ⟨42366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140731

namespace Row140732
local instance : Fact (Nat.Prime 512917) := ⟨Elkies28.K28Q062.datum156.prime⟩
noncomputable def split : SplitData 512917 where
  t0 := Elkies28.K28Q062.datum156.translatedRoot
  t1 := Elkies28.K28Q062.datum157.translatedRoot
  t2 := Elkies28.K28Q062.datum158.translatedRoot
  exponent := Elkies28.K28Q062.datum156.exponent
  root0 := Elkies28.K28Q062.datum156.root
  root1 := Elkies28.K28Q062.datum157.root
  root2 := Elkies28.K28Q062.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42373, by decide⟩ ⟨42374, by decide⟩ ⟨42375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140732) = [(42373, 2), (42374, 2), (42375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum156 (mem211 Elkies28.K28Q062.datum156 hm0) ⟨42373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum157 (mem211 Elkies28.K28Q062.datum157 hm1) ⟨42374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum158 (mem211 Elkies28.K28Q062.datum158 hm2) ⟨42375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140732

namespace Row140733
local instance : Fact (Nat.Prime 512977) := ⟨Elkies28.K28Q062.datum161.prime⟩
noncomputable def split : SplitData 512977 where
  t0 := Elkies28.K28Q062.datum161.translatedRoot
  t1 := Elkies28.K28Q062.datum162.translatedRoot
  t2 := Elkies28.K28Q062.datum163.translatedRoot
  exponent := Elkies28.K28Q062.datum161.exponent
  root0 := Elkies28.K28Q062.datum161.root
  root1 := Elkies28.K28Q062.datum162.root
  root2 := Elkies28.K28Q062.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42378, by decide⟩ ⟨42379, by decide⟩ ⟨42380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140733) = [(42378, 2), (42379, 2), (42380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum161 (mem211 Elkies28.K28Q062.datum161 hm0) ⟨42378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum162 (mem211 Elkies28.K28Q062.datum162 hm1) ⟨42379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum163 (mem211 Elkies28.K28Q062.datum163 hm2) ⟨42380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140733

namespace Row140734
local instance : Fact (Nat.Prime 513109) := ⟨Elkies28.K28Q062.datum174.prime⟩
noncomputable def split : SplitData 513109 where
  t0 := Elkies28.K28Q062.datum174.translatedRoot
  t1 := Elkies28.K28Q062.datum175.translatedRoot
  t2 := Elkies28.K28Q062.datum176.translatedRoot
  exponent := Elkies28.K28Q062.datum174.exponent
  root0 := Elkies28.K28Q062.datum174.root
  root1 := Elkies28.K28Q062.datum175.root
  root2 := Elkies28.K28Q062.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42391, by decide⟩ ⟨42392, by decide⟩ ⟨42393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140734) = [(42391, 2), (42392, 2), (42393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum174 (mem211 Elkies28.K28Q062.datum174 hm0) ⟨42391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum175 (mem211 Elkies28.K28Q062.datum175 hm1) ⟨42392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum176 (mem211 Elkies28.K28Q062.datum176 hm2) ⟨42393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140734

namespace Row140735
local instance : Fact (Nat.Prime 513137) := ⟨Elkies28.K28Q062.datum177.prime⟩
noncomputable def split : SplitData 513137 where
  t0 := Elkies28.K28Q062.datum177.translatedRoot
  t1 := Elkies28.K28Q062.datum178.translatedRoot
  t2 := Elkies28.K28Q062.datum179.translatedRoot
  exponent := Elkies28.K28Q062.datum177.exponent
  root0 := Elkies28.K28Q062.datum177.root
  root1 := Elkies28.K28Q062.datum178.root
  root2 := Elkies28.K28Q062.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42394, by decide⟩ ⟨42395, by decide⟩ ⟨42396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140735) = [(42394, 2), (42395, 2), (42396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum177 (mem211 Elkies28.K28Q062.datum177 hm0) ⟨42394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum178 (mem211 Elkies28.K28Q062.datum178 hm1) ⟨42395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum179 (mem211 Elkies28.K28Q062.datum179 hm2) ⟨42396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140735

namespace Row140736
local instance : Fact (Nat.Prime 513167) := ⟨Elkies28.K28Q062.datum181.prime⟩
noncomputable def split : SplitData 513167 where
  t0 := Elkies28.K28Q062.datum181.translatedRoot
  t1 := Elkies28.K28Q062.datum182.translatedRoot
  t2 := Elkies28.K28Q062.datum183.translatedRoot
  exponent := Elkies28.K28Q062.datum181.exponent
  root0 := Elkies28.K28Q062.datum181.root
  root1 := Elkies28.K28Q062.datum182.root
  root2 := Elkies28.K28Q062.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42398, by decide⟩ ⟨42399, by decide⟩ ⟨42400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140736) = [(42398, 2), (42399, 2), (42400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ Elkies28.K28C211.rawData := by simp [Elkies28.K28C211.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum181 (mem211 Elkies28.K28Q062.datum181 hm0) ⟨42398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum182 (mem211 Elkies28.K28Q062.datum182 hm1) ⟨42399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum183 (mem212 Elkies28.K28Q062.datum183 hm2) ⟨42400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140736

namespace Row140737
local instance : Fact (Nat.Prime 513473) := ⟨Elkies28.K28Q062.datum196.prime⟩
noncomputable def split : SplitData 513473 where
  t0 := Elkies28.K28Q062.datum196.translatedRoot
  t1 := Elkies28.K28Q062.datum197.translatedRoot
  t2 := Elkies28.K28Q062.datum198.translatedRoot
  exponent := Elkies28.K28Q062.datum196.exponent
  root0 := Elkies28.K28Q062.datum196.root
  root1 := Elkies28.K28Q062.datum197.root
  root2 := Elkies28.K28Q062.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42413, by decide⟩ ⟨42414, by decide⟩ ⟨42415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140737) = [(42413, 2), (42414, 2), (42415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum196 (mem212 Elkies28.K28Q062.datum196 hm0) ⟨42413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum197 (mem212 Elkies28.K28Q062.datum197 hm1) ⟨42414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum198 (mem212 Elkies28.K28Q062.datum198 hm2) ⟨42415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140737

namespace Row140738
local instance : Fact (Nat.Prime 513649) := ⟨Elkies28.K28Q062.datum203.prime⟩
noncomputable def split : SplitData 513649 where
  t0 := Elkies28.K28Q062.datum203.translatedRoot
  t1 := Elkies28.K28Q062.datum204.translatedRoot
  t2 := Elkies28.K28Q062.datum205.translatedRoot
  exponent := Elkies28.K28Q062.datum203.exponent
  root0 := Elkies28.K28Q062.datum203.root
  root1 := Elkies28.K28Q062.datum204.root
  root2 := Elkies28.K28Q062.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42420, by decide⟩ ⟨42421, by decide⟩ ⟨42422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140738) = [(42420, 2), (42421, 2), (42422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum203 (mem212 Elkies28.K28Q062.datum203 hm0) ⟨42420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum204 (mem212 Elkies28.K28Q062.datum204 hm1) ⟨42421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum205 (mem212 Elkies28.K28Q062.datum205 hm2) ⟨42422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140738

namespace Row140739
local instance : Fact (Nat.Prime 513673) := ⟨Elkies28.K28Q062.datum206.prime⟩
noncomputable def split : SplitData 513673 where
  t0 := Elkies28.K28Q062.datum206.translatedRoot
  t1 := Elkies28.K28Q062.datum207.translatedRoot
  t2 := Elkies28.K28Q062.datum208.translatedRoot
  exponent := Elkies28.K28Q062.datum206.exponent
  root0 := Elkies28.K28Q062.datum206.root
  root1 := Elkies28.K28Q062.datum207.root
  root2 := Elkies28.K28Q062.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42423, by decide⟩ ⟨42424, by decide⟩ ⟨42425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140739) = [(42423, 2), (42424, 2), (42425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum206 (mem212 Elkies28.K28Q062.datum206 hm0) ⟨42423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum207 (mem212 Elkies28.K28Q062.datum207 hm1) ⟨42424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum208 (mem212 Elkies28.K28Q062.datum208 hm2) ⟨42425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140739

namespace Row140740
local instance : Fact (Nat.Prime 513767) := ⟨Elkies28.K28Q062.datum213.prime⟩
noncomputable def split : SplitData 513767 where
  t0 := Elkies28.K28Q062.datum213.translatedRoot
  t1 := Elkies28.K28Q062.datum214.translatedRoot
  t2 := Elkies28.K28Q062.datum215.translatedRoot
  exponent := Elkies28.K28Q062.datum213.exponent
  root0 := Elkies28.K28Q062.datum213.root
  root1 := Elkies28.K28Q062.datum214.root
  root2 := Elkies28.K28Q062.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42430, by decide⟩ ⟨42431, by decide⟩ ⟨42432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140740) = [(42430, 2), (42431, 2), (42432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum213 (mem212 Elkies28.K28Q062.datum213 hm0) ⟨42430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum214 (mem212 Elkies28.K28Q062.datum214 hm1) ⟨42431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum215 (mem212 Elkies28.K28Q062.datum215 hm2) ⟨42432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140740

namespace Row140741
local instance : Fact (Nat.Prime 513781) := ⟨Elkies28.K28Q062.datum217.prime⟩
noncomputable def split : SplitData 513781 where
  t0 := Elkies28.K28Q062.datum217.translatedRoot
  t1 := Elkies28.K28Q062.datum218.translatedRoot
  t2 := Elkies28.K28Q062.datum219.translatedRoot
  exponent := Elkies28.K28Q062.datum217.exponent
  root0 := Elkies28.K28Q062.datum217.root
  root1 := Elkies28.K28Q062.datum218.root
  root2 := Elkies28.K28Q062.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42434, by decide⟩ ⟨42435, by decide⟩ ⟨42436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140741) = [(42434, 2), (42435, 2), (42436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum217 (mem212 Elkies28.K28Q062.datum217 hm0) ⟨42434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum218 (mem212 Elkies28.K28Q062.datum218 hm1) ⟨42435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum219 (mem212 Elkies28.K28Q062.datum219 hm2) ⟨42436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140741

namespace Row140742
local instance : Fact (Nat.Prime 513839) := ⟨Elkies28.K28Q062.datum220.prime⟩
noncomputable def split : SplitData 513839 where
  t0 := Elkies28.K28Q062.datum220.translatedRoot
  t1 := Elkies28.K28Q062.datum221.translatedRoot
  t2 := Elkies28.K28Q062.datum222.translatedRoot
  exponent := Elkies28.K28Q062.datum220.exponent
  root0 := Elkies28.K28Q062.datum220.root
  root1 := Elkies28.K28Q062.datum221.root
  root2 := Elkies28.K28Q062.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42437, by decide⟩ ⟨42438, by decide⟩ ⟨42439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140742) = [(42437, 2), (42438, 2), (42439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum220 (mem212 Elkies28.K28Q062.datum220 hm0) ⟨42437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum221 (mem212 Elkies28.K28Q062.datum221 hm1) ⟨42438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum222 (mem212 Elkies28.K28Q062.datum222 hm2) ⟨42439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140742

namespace Row140743
local instance : Fact (Nat.Prime 514081) := ⟨Elkies28.K28Q062.datum237.prime⟩
noncomputable def split : SplitData 514081 where
  t0 := Elkies28.K28Q062.datum237.translatedRoot
  t1 := Elkies28.K28Q062.datum238.translatedRoot
  t2 := Elkies28.K28Q062.datum239.translatedRoot
  exponent := Elkies28.K28Q062.datum237.exponent
  root0 := Elkies28.K28Q062.datum237.root
  root1 := Elkies28.K28Q062.datum238.root
  root2 := Elkies28.K28Q062.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42454, by decide⟩ ⟨42455, by decide⟩ ⟨42456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140743) = [(42454, 2), (42455, 2), (42456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum237 (mem212 Elkies28.K28Q062.datum237 hm0) ⟨42454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum238 (mem212 Elkies28.K28Q062.datum238 hm1) ⟨42455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum239 (mem212 Elkies28.K28Q062.datum239 hm2) ⟨42456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140743

namespace Row140744
local instance : Fact (Nat.Prime 514127) := ⟨Elkies28.K28Q062.datum242.prime⟩
noncomputable def split : SplitData 514127 where
  t0 := Elkies28.K28Q062.datum242.translatedRoot
  t1 := Elkies28.K28Q062.datum243.translatedRoot
  t2 := Elkies28.K28Q062.datum244.translatedRoot
  exponent := Elkies28.K28Q062.datum242.exponent
  root0 := Elkies28.K28Q062.datum242.root
  root1 := Elkies28.K28Q062.datum243.root
  root2 := Elkies28.K28Q062.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42459, by decide⟩ ⟨42460, by decide⟩ ⟨42461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140744) = [(42459, 2), (42460, 2), (42461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum242 (mem212 Elkies28.K28Q062.datum242 hm0) ⟨42459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum243 (mem212 Elkies28.K28Q062.datum243 hm1) ⟨42460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum244 (mem212 Elkies28.K28Q062.datum244 hm2) ⟨42461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140744

namespace Row140745
local instance : Fact (Nat.Prime 514147) := ⟨Elkies28.K28Q062.datum245.prime⟩
noncomputable def split : SplitData 514147 where
  t0 := Elkies28.K28Q062.datum245.translatedRoot
  t1 := Elkies28.K28Q062.datum246.translatedRoot
  t2 := Elkies28.K28Q062.datum247.translatedRoot
  exponent := Elkies28.K28Q062.datum245.exponent
  root0 := Elkies28.K28Q062.datum245.root
  root1 := Elkies28.K28Q062.datum246.root
  root2 := Elkies28.K28Q062.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42462, by decide⟩ ⟨42463, by decide⟩ ⟨42464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140745) = [(42462, 2), (42463, 2), (42464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum245 (mem212 Elkies28.K28Q062.datum245 hm0) ⟨42462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum246 (mem212 Elkies28.K28Q062.datum246 hm1) ⟨42463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum247 (mem212 Elkies28.K28Q062.datum247 hm2) ⟨42464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140745

namespace Row140746
local instance : Fact (Nat.Prime 514187) := ⟨Elkies28.K28Q062.datum249.prime⟩
noncomputable def split : SplitData 514187 where
  t0 := Elkies28.K28Q062.datum249.translatedRoot
  t1 := Elkies28.K28Q062.datum250.translatedRoot
  t2 := Elkies28.K28Q062.datum251.translatedRoot
  exponent := Elkies28.K28Q062.datum249.exponent
  root0 := Elkies28.K28Q062.datum249.root
  root1 := Elkies28.K28Q062.datum250.root
  root2 := Elkies28.K28Q062.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42466, by decide⟩ ⟨42467, by decide⟩ ⟨42468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140746) = [(42466, 2), (42467, 2), (42468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum249 (mem212 Elkies28.K28Q062.datum249 hm0) ⟨42466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum250 (mem212 Elkies28.K28Q062.datum250 hm1) ⟨42467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum251 (mem212 Elkies28.K28Q062.datum251 hm2) ⟨42468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140746

namespace Row140747
local instance : Fact (Nat.Prime 514229) := ⟨Elkies28.K28Q062.datum254.prime⟩
noncomputable def split : SplitData 514229 where
  t0 := Elkies28.K28Q062.datum254.translatedRoot
  t1 := Elkies28.K28Q062.datum255.translatedRoot
  t2 := Elkies28.K28Q062.datum256.translatedRoot
  exponent := Elkies28.K28Q062.datum254.exponent
  root0 := Elkies28.K28Q062.datum254.root
  root1 := Elkies28.K28Q062.datum255.root
  root2 := Elkies28.K28Q062.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42471, by decide⟩ ⟨42472, by decide⟩ ⟨42473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140747) = [(42471, 2), (42472, 2), (42473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum254 (mem212 Elkies28.K28Q062.datum254 hm0) ⟨42471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum255 (mem212 Elkies28.K28Q062.datum255 hm1) ⟨42472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum256 (mem212 Elkies28.K28Q062.datum256 hm2) ⟨42473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140747

def part000 : List (Fin 149155) := [rowFin 140648, rowFin 140649, rowFin 140650, rowFin 140651, rowFin 140652, rowFin 140653, rowFin 140654, rowFin 140655, rowFin 140656, rowFin 140657]

def part001 : List (Fin 149155) := [rowFin 140658, rowFin 140659, rowFin 140660, rowFin 140661, rowFin 140662, rowFin 140663, rowFin 140664, rowFin 140665, rowFin 140666, rowFin 140667]

def part002 : List (Fin 149155) := [rowFin 140668, rowFin 140669, rowFin 140670, rowFin 140671, rowFin 140672, rowFin 140673, rowFin 140674, rowFin 140675, rowFin 140676, rowFin 140677]

def part003 : List (Fin 149155) := [rowFin 140678, rowFin 140679, rowFin 140680, rowFin 140681, rowFin 140682, rowFin 140683, rowFin 140684, rowFin 140685, rowFin 140686, rowFin 140687]

def part004 : List (Fin 149155) := [rowFin 140688, rowFin 140689, rowFin 140690, rowFin 140691, rowFin 140692, rowFin 140693, rowFin 140694, rowFin 140695, rowFin 140696, rowFin 140697]

def part005 : List (Fin 149155) := [rowFin 140698, rowFin 140699, rowFin 140700, rowFin 140701, rowFin 140702, rowFin 140703, rowFin 140704, rowFin 140705, rowFin 140706, rowFin 140707]

def part006 : List (Fin 149155) := [rowFin 140708, rowFin 140709, rowFin 140710, rowFin 140711, rowFin 140712, rowFin 140713, rowFin 140714, rowFin 140715, rowFin 140716, rowFin 140717]

def part007 : List (Fin 149155) := [rowFin 140718, rowFin 140719, rowFin 140720, rowFin 140721, rowFin 140722, rowFin 140723, rowFin 140724, rowFin 140725, rowFin 140726, rowFin 140727]

def part008 : List (Fin 149155) := [rowFin 140728, rowFin 140729, rowFin 140730, rowFin 140731, rowFin 140732, rowFin 140733, rowFin 140734, rowFin 140735, rowFin 140736, rowFin 140737]

def part009 : List (Fin 149155) := [rowFin 140738, rowFin 140739, rowFin 140740, rowFin 140741, rowFin 140742, rowFin 140743, rowFin 140744, rowFin 140745, rowFin 140746, rowFin 140747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140648.done (And.intro Row140649.done (And.intro Row140650.done (And.intro Row140651.done (And.intro Row140652.done (And.intro Row140653.done (And.intro Row140654.done (And.intro Row140655.done (And.intro Row140656.done (Row140657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140658.done (And.intro Row140659.done (And.intro Row140660.done (And.intro Row140661.done (And.intro Row140662.done (And.intro Row140663.done (And.intro Row140664.done (And.intro Row140665.done (And.intro Row140666.done (Row140667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140668.done (And.intro Row140669.done (And.intro Row140670.done (And.intro Row140671.done (And.intro Row140672.done (And.intro Row140673.done (And.intro Row140674.done (And.intro Row140675.done (And.intro Row140676.done (Row140677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140678.done (And.intro Row140679.done (And.intro Row140680.done (And.intro Row140681.done (And.intro Row140682.done (And.intro Row140683.done (And.intro Row140684.done (And.intro Row140685.done (And.intro Row140686.done (Row140687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140688.done (And.intro Row140689.done (And.intro Row140690.done (And.intro Row140691.done (And.intro Row140692.done (And.intro Row140693.done (And.intro Row140694.done (And.intro Row140695.done (And.intro Row140696.done (Row140697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140698.done (And.intro Row140699.done (And.intro Row140700.done (And.intro Row140701.done (And.intro Row140702.done (And.intro Row140703.done (And.intro Row140704.done (And.intro Row140705.done (And.intro Row140706.done (Row140707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140708.done (And.intro Row140709.done (And.intro Row140710.done (And.intro Row140711.done (And.intro Row140712.done (And.intro Row140713.done (And.intro Row140714.done (And.intro Row140715.done (And.intro Row140716.done (Row140717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140718.done (And.intro Row140719.done (And.intro Row140720.done (And.intro Row140721.done (And.intro Row140722.done (And.intro Row140723.done (And.intro Row140724.done (And.intro Row140725.done (And.intro Row140726.done (Row140727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140728.done (And.intro Row140729.done (And.intro Row140730.done (And.intro Row140731.done (And.intro Row140732.done (And.intro Row140733.done (And.intro Row140734.done (And.intro Row140735.done (And.intro Row140736.done (Row140737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140738.done (And.intro Row140739.done (And.intro Row140740.done (And.intro Row140741.done (And.intro Row140742.done (And.intro Row140743.done (And.intro Row140744.done (And.intro Row140745.done (And.intro Row140746.done (Row140747.done)))))))))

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
end Elkies28.ScalarShards.G071
