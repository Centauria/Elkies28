import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R018
import roots.K28R019
import roots.K28R020
import roots.K28R021

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G006
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem018 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C018.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem019 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C019.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem020 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C020.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem021 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C021.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row134245
local instance : Fact (Nat.Prime 34807) := ⟨Elkies28.K28R018.datum055.prime⟩
noncomputable def split : SplitData 34807 where
  t0 := Elkies28.K28R018.datum055.translatedRoot
  t1 := Elkies28.K28R018.datum056.translatedRoot
  t2 := Elkies28.K28R018.datum057.translatedRoot
  exponent := Elkies28.K28R018.datum055.exponent
  root0 := Elkies28.K28R018.datum055.root
  root1 := Elkies28.K28R018.datum056.root
  root2 := Elkies28.K28R018.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3670, by decide⟩ ⟨3671, by decide⟩ ⟨3672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134245) = [(3670, 2), (3671, 2), (3672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum055 (mem018 Elkies28.K28R018.datum055 hm0) ⟨3670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum056 (mem018 Elkies28.K28R018.datum056 hm1) ⟨3671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum057 (mem018 Elkies28.K28R018.datum057 hm2) ⟨3672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134245

namespace Row134246
local instance : Fact (Nat.Prime 34819) := ⟨Elkies28.K28R018.datum058.prime⟩
noncomputable def split : SplitData 34819 where
  t0 := Elkies28.K28R018.datum058.translatedRoot
  t1 := Elkies28.K28R018.datum059.translatedRoot
  t2 := Elkies28.K28R018.datum060.translatedRoot
  exponent := Elkies28.K28R018.datum058.exponent
  root0 := Elkies28.K28R018.datum058.root
  root1 := Elkies28.K28R018.datum059.root
  root2 := Elkies28.K28R018.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3673, by decide⟩ ⟨3674, by decide⟩ ⟨3675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134246) = [(3673, 2), (3674, 2), (3675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum058 (mem018 Elkies28.K28R018.datum058 hm0) ⟨3673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum059 (mem018 Elkies28.K28R018.datum059 hm1) ⟨3674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum060 (mem018 Elkies28.K28R018.datum060 hm2) ⟨3675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134246

namespace Row134247
local instance : Fact (Nat.Prime 35053) := ⟨Elkies28.K28R018.datum071.prime⟩
noncomputable def split : SplitData 35053 where
  t0 := Elkies28.K28R018.datum071.translatedRoot
  t1 := Elkies28.K28R018.datum072.translatedRoot
  t2 := Elkies28.K28R018.datum073.translatedRoot
  exponent := Elkies28.K28R018.datum071.exponent
  root0 := Elkies28.K28R018.datum071.root
  root1 := Elkies28.K28R018.datum072.root
  root2 := Elkies28.K28R018.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3686, by decide⟩ ⟨3687, by decide⟩ ⟨3688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134247) = [(3686, 2), (3687, 2), (3688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum071 (mem018 Elkies28.K28R018.datum071 hm0) ⟨3686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum072 (mem018 Elkies28.K28R018.datum072 hm1) ⟨3687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum073 (mem018 Elkies28.K28R018.datum073 hm2) ⟨3688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134247

namespace Row134248
local instance : Fact (Nat.Prime 35081) := ⟨Elkies28.K28R018.datum075.prime⟩
noncomputable def split : SplitData 35081 where
  t0 := Elkies28.K28R018.datum075.translatedRoot
  t1 := Elkies28.K28R018.datum076.translatedRoot
  t2 := Elkies28.K28R018.datum077.translatedRoot
  exponent := Elkies28.K28R018.datum075.exponent
  root0 := Elkies28.K28R018.datum075.root
  root1 := Elkies28.K28R018.datum076.root
  root2 := Elkies28.K28R018.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3690, by decide⟩ ⟨3691, by decide⟩ ⟨3692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134248) = [(3690, 2), (3691, 2), (3692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum075 (mem018 Elkies28.K28R018.datum075 hm0) ⟨3690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum076 (mem018 Elkies28.K28R018.datum076 hm1) ⟨3691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum077 (mem018 Elkies28.K28R018.datum077 hm2) ⟨3692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134248

namespace Row134249
local instance : Fact (Nat.Prime 35129) := ⟨Elkies28.K28R018.datum082.prime⟩
noncomputable def split : SplitData 35129 where
  t0 := Elkies28.K28R018.datum082.translatedRoot
  t1 := Elkies28.K28R018.datum083.translatedRoot
  t2 := Elkies28.K28R018.datum084.translatedRoot
  exponent := Elkies28.K28R018.datum082.exponent
  root0 := Elkies28.K28R018.datum082.root
  root1 := Elkies28.K28R018.datum083.root
  root2 := Elkies28.K28R018.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3697, by decide⟩ ⟨3698, by decide⟩ ⟨3699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134249) = [(3697, 2), (3698, 2), (3699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum082 (mem018 Elkies28.K28R018.datum082 hm0) ⟨3697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum083 (mem018 Elkies28.K28R018.datum083 hm1) ⟨3698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum084 (mem018 Elkies28.K28R018.datum084 hm2) ⟨3699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134249

namespace Row134250
local instance : Fact (Nat.Prime 35149) := ⟨Elkies28.K28R018.datum086.prime⟩
noncomputable def split : SplitData 35149 where
  t0 := Elkies28.K28R018.datum086.translatedRoot
  t1 := Elkies28.K28R018.datum087.translatedRoot
  t2 := Elkies28.K28R018.datum088.translatedRoot
  exponent := Elkies28.K28R018.datum086.exponent
  root0 := Elkies28.K28R018.datum086.root
  root1 := Elkies28.K28R018.datum087.root
  root2 := Elkies28.K28R018.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3701, by decide⟩ ⟨3702, by decide⟩ ⟨3703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134250) = [(3701, 2), (3702, 2), (3703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum086 (mem018 Elkies28.K28R018.datum086 hm0) ⟨3701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum087 (mem018 Elkies28.K28R018.datum087 hm1) ⟨3702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum088 (mem018 Elkies28.K28R018.datum088 hm2) ⟨3703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134250

namespace Row134251
local instance : Fact (Nat.Prime 35407) := ⟨Elkies28.K28R018.datum102.prime⟩
noncomputable def split : SplitData 35407 where
  t0 := Elkies28.K28R018.datum102.translatedRoot
  t1 := Elkies28.K28R018.datum103.translatedRoot
  t2 := Elkies28.K28R018.datum104.translatedRoot
  exponent := Elkies28.K28R018.datum102.exponent
  root0 := Elkies28.K28R018.datum102.root
  root1 := Elkies28.K28R018.datum103.root
  root2 := Elkies28.K28R018.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3717, by decide⟩ ⟨3718, by decide⟩ ⟨3719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134251) = [(3717, 2), (3718, 2), (3719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum102 (mem018 Elkies28.K28R018.datum102 hm0) ⟨3717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum103 (mem018 Elkies28.K28R018.datum103 hm1) ⟨3718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum104 (mem018 Elkies28.K28R018.datum104 hm2) ⟨3719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134251

namespace Row134252
local instance : Fact (Nat.Prime 35419) := ⟨Elkies28.K28R018.datum105.prime⟩
noncomputable def split : SplitData 35419 where
  t0 := Elkies28.K28R018.datum105.translatedRoot
  t1 := Elkies28.K28R018.datum106.translatedRoot
  t2 := Elkies28.K28R018.datum107.translatedRoot
  exponent := Elkies28.K28R018.datum105.exponent
  root0 := Elkies28.K28R018.datum105.root
  root1 := Elkies28.K28R018.datum106.root
  root2 := Elkies28.K28R018.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3720, by decide⟩ ⟨3721, by decide⟩ ⟨3722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134252) = [(3720, 2), (3721, 2), (3722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum105 (mem018 Elkies28.K28R018.datum105 hm0) ⟨3720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum106 (mem018 Elkies28.K28R018.datum106 hm1) ⟨3721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum107 (mem018 Elkies28.K28R018.datum107 hm2) ⟨3722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134252

namespace Row134253
local instance : Fact (Nat.Prime 35491) := ⟨Elkies28.K28R018.datum111.prime⟩
noncomputable def split : SplitData 35491 where
  t0 := Elkies28.K28R018.datum111.translatedRoot
  t1 := Elkies28.K28R018.datum112.translatedRoot
  t2 := Elkies28.K28R018.datum113.translatedRoot
  exponent := Elkies28.K28R018.datum111.exponent
  root0 := Elkies28.K28R018.datum111.root
  root1 := Elkies28.K28R018.datum112.root
  root2 := Elkies28.K28R018.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3726, by decide⟩ ⟨3727, by decide⟩ ⟨3728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134253) = [(3726, 2), (3727, 2), (3728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum111 (mem018 Elkies28.K28R018.datum111 hm0) ⟨3726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum112 (mem018 Elkies28.K28R018.datum112 hm1) ⟨3727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum113 (mem018 Elkies28.K28R018.datum113 hm2) ⟨3728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134253

namespace Row134254
local instance : Fact (Nat.Prime 35527) := ⟨Elkies28.K28R018.datum115.prime⟩
noncomputable def split : SplitData 35527 where
  t0 := Elkies28.K28R018.datum115.translatedRoot
  t1 := Elkies28.K28R018.datum116.translatedRoot
  t2 := Elkies28.K28R018.datum117.translatedRoot
  exponent := Elkies28.K28R018.datum115.exponent
  root0 := Elkies28.K28R018.datum115.root
  root1 := Elkies28.K28R018.datum116.root
  root2 := Elkies28.K28R018.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3730, by decide⟩ ⟨3731, by decide⟩ ⟨3732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134254) = [(3730, 2), (3731, 2), (3732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum115 (mem018 Elkies28.K28R018.datum115 hm0) ⟨3730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum116 (mem018 Elkies28.K28R018.datum116 hm1) ⟨3731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum117 (mem018 Elkies28.K28R018.datum117 hm2) ⟨3732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134254

namespace Row134255
local instance : Fact (Nat.Prime 35533) := ⟨Elkies28.K28R018.datum118.prime⟩
noncomputable def split : SplitData 35533 where
  t0 := Elkies28.K28R018.datum118.translatedRoot
  t1 := Elkies28.K28R018.datum119.translatedRoot
  t2 := Elkies28.K28R018.datum120.translatedRoot
  exponent := Elkies28.K28R018.datum118.exponent
  root0 := Elkies28.K28R018.datum118.root
  root1 := Elkies28.K28R018.datum119.root
  root2 := Elkies28.K28R018.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3733, by decide⟩ ⟨3734, by decide⟩ ⟨3735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134255) = [(3733, 2), (3734, 2), (3735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum118 (mem018 Elkies28.K28R018.datum118 hm0) ⟨3733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum119 (mem018 Elkies28.K28R018.datum119 hm1) ⟨3734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum120 (mem018 Elkies28.K28R018.datum120 hm2) ⟨3735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134255

namespace Row134256
local instance : Fact (Nat.Prime 35591) := ⟨Elkies28.K28R018.datum122.prime⟩
noncomputable def split : SplitData 35591 where
  t0 := Elkies28.K28R018.datum122.translatedRoot
  t1 := Elkies28.K28R018.datum123.translatedRoot
  t2 := Elkies28.K28R018.datum124.translatedRoot
  exponent := Elkies28.K28R018.datum122.exponent
  root0 := Elkies28.K28R018.datum122.root
  root1 := Elkies28.K28R018.datum123.root
  root2 := Elkies28.K28R018.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3737, by decide⟩ ⟨3738, by decide⟩ ⟨3739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134256) = [(3737, 2), (3738, 2), (3739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum122 (mem018 Elkies28.K28R018.datum122 hm0) ⟨3737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum123 (mem018 Elkies28.K28R018.datum123 hm1) ⟨3738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum124 (mem018 Elkies28.K28R018.datum124 hm2) ⟨3739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134256

namespace Row134257
local instance : Fact (Nat.Prime 35759) := ⟨Elkies28.K28R018.datum131.prime⟩
noncomputable def split : SplitData 35759 where
  t0 := Elkies28.K28R018.datum131.translatedRoot
  t1 := Elkies28.K28R018.datum132.translatedRoot
  t2 := Elkies28.K28R018.datum133.translatedRoot
  exponent := Elkies28.K28R018.datum131.exponent
  root0 := Elkies28.K28R018.datum131.root
  root1 := Elkies28.K28R018.datum132.root
  root2 := Elkies28.K28R018.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3746, by decide⟩ ⟨3747, by decide⟩ ⟨3748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134257) = [(3746, 2), (3747, 2), (3748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum131 (mem018 Elkies28.K28R018.datum131 hm0) ⟨3746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum132 (mem018 Elkies28.K28R018.datum132 hm1) ⟨3747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum133 (mem018 Elkies28.K28R018.datum133 hm2) ⟨3748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134257

namespace Row134258
local instance : Fact (Nat.Prime 35801) := ⟨Elkies28.K28R018.datum136.prime⟩
noncomputable def split : SplitData 35801 where
  t0 := Elkies28.K28R018.datum136.translatedRoot
  t1 := Elkies28.K28R018.datum137.translatedRoot
  t2 := Elkies28.K28R018.datum138.translatedRoot
  exponent := Elkies28.K28R018.datum136.exponent
  root0 := Elkies28.K28R018.datum136.root
  root1 := Elkies28.K28R018.datum137.root
  root2 := Elkies28.K28R018.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3751, by decide⟩ ⟨3752, by decide⟩ ⟨3753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134258) = [(3751, 2), (3752, 2), (3753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum136 (mem018 Elkies28.K28R018.datum136 hm0) ⟨3751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum137 (mem018 Elkies28.K28R018.datum137 hm1) ⟨3752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum138 (mem018 Elkies28.K28R018.datum138 hm2) ⟨3753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134258

namespace Row134259
local instance : Fact (Nat.Prime 35803) := ⟨Elkies28.K28R018.datum139.prime⟩
noncomputable def split : SplitData 35803 where
  t0 := Elkies28.K28R018.datum139.translatedRoot
  t1 := Elkies28.K28R018.datum140.translatedRoot
  t2 := Elkies28.K28R018.datum141.translatedRoot
  exponent := Elkies28.K28R018.datum139.exponent
  root0 := Elkies28.K28R018.datum139.root
  root1 := Elkies28.K28R018.datum140.root
  root2 := Elkies28.K28R018.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3754, by decide⟩ ⟨3755, by decide⟩ ⟨3756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134259) = [(3754, 2), (3755, 2), (3756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum139 (mem018 Elkies28.K28R018.datum139 hm0) ⟨3754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum140 (mem018 Elkies28.K28R018.datum140 hm1) ⟨3755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum141 (mem018 Elkies28.K28R018.datum141 hm2) ⟨3756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134259

namespace Row134260
local instance : Fact (Nat.Prime 35831) := ⟨Elkies28.K28R018.datum143.prime⟩
noncomputable def split : SplitData 35831 where
  t0 := Elkies28.K28R018.datum143.translatedRoot
  t1 := Elkies28.K28R018.datum144.translatedRoot
  t2 := Elkies28.K28R018.datum145.translatedRoot
  exponent := Elkies28.K28R018.datum143.exponent
  root0 := Elkies28.K28R018.datum143.root
  root1 := Elkies28.K28R018.datum144.root
  root2 := Elkies28.K28R018.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3758, by decide⟩ ⟨3759, by decide⟩ ⟨3760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134260) = [(3758, 2), (3759, 2), (3760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum143 (mem018 Elkies28.K28R018.datum143 hm0) ⟨3758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum144 (mem018 Elkies28.K28R018.datum144 hm1) ⟨3759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum145 (mem018 Elkies28.K28R018.datum145 hm2) ⟨3760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134260

namespace Row134261
local instance : Fact (Nat.Prime 35851) := ⟨Elkies28.K28R018.datum147.prime⟩
noncomputable def split : SplitData 35851 where
  t0 := Elkies28.K28R018.datum147.translatedRoot
  t1 := Elkies28.K28R018.datum148.translatedRoot
  t2 := Elkies28.K28R018.datum149.translatedRoot
  exponent := Elkies28.K28R018.datum147.exponent
  root0 := Elkies28.K28R018.datum147.root
  root1 := Elkies28.K28R018.datum148.root
  root2 := Elkies28.K28R018.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3762, by decide⟩ ⟨3763, by decide⟩ ⟨3764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134261) = [(3762, 2), (3763, 2), (3764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum147 (mem018 Elkies28.K28R018.datum147 hm0) ⟨3762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum148 (mem018 Elkies28.K28R018.datum148 hm1) ⟨3763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum149 (mem018 Elkies28.K28R018.datum149 hm2) ⟨3764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134261

namespace Row134262
local instance : Fact (Nat.Prime 35993) := ⟨Elkies28.K28R018.datum157.prime⟩
noncomputable def split : SplitData 35993 where
  t0 := Elkies28.K28R018.datum157.translatedRoot
  t1 := Elkies28.K28R018.datum158.translatedRoot
  t2 := Elkies28.K28R018.datum159.translatedRoot
  exponent := Elkies28.K28R018.datum157.exponent
  root0 := Elkies28.K28R018.datum157.root
  root1 := Elkies28.K28R018.datum158.root
  root2 := Elkies28.K28R018.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3772, by decide⟩ ⟨3773, by decide⟩ ⟨3774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134262) = [(3772, 2), (3773, 2), (3774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum157 (mem018 Elkies28.K28R018.datum157 hm0) ⟨3772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum158 (mem018 Elkies28.K28R018.datum158 hm1) ⟨3773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum159 (mem018 Elkies28.K28R018.datum159 hm2) ⟨3774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134262

namespace Row134263
local instance : Fact (Nat.Prime 36083) := ⟨Elkies28.K28R018.datum166.prime⟩
noncomputable def split : SplitData 36083 where
  t0 := Elkies28.K28R018.datum166.translatedRoot
  t1 := Elkies28.K28R018.datum167.translatedRoot
  t2 := Elkies28.K28R018.datum168.translatedRoot
  exponent := Elkies28.K28R018.datum166.exponent
  root0 := Elkies28.K28R018.datum166.root
  root1 := Elkies28.K28R018.datum167.root
  root2 := Elkies28.K28R018.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3781, by decide⟩ ⟨3782, by decide⟩ ⟨3783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134263) = [(3781, 2), (3782, 2), (3783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum166 (mem018 Elkies28.K28R018.datum166 hm0) ⟨3781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum167 (mem018 Elkies28.K28R018.datum167 hm1) ⟨3782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum168 (mem018 Elkies28.K28R018.datum168 hm2) ⟨3783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134263

namespace Row134264
local instance : Fact (Nat.Prime 36293) := ⟨Elkies28.K28R018.datum180.prime⟩
noncomputable def split : SplitData 36293 where
  t0 := Elkies28.K28R018.datum180.translatedRoot
  t1 := Elkies28.K28R018.datum181.translatedRoot
  t2 := Elkies28.K28R018.datum182.translatedRoot
  exponent := Elkies28.K28R018.datum180.exponent
  root0 := Elkies28.K28R018.datum180.root
  root1 := Elkies28.K28R018.datum181.root
  root2 := Elkies28.K28R018.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3795, by decide⟩ ⟨3796, by decide⟩ ⟨3797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134264) = [(3795, 2), (3796, 2), (3797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum180 (mem018 Elkies28.K28R018.datum180 hm0) ⟨3795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum181 (mem018 Elkies28.K28R018.datum181 hm1) ⟨3796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum182 (mem018 Elkies28.K28R018.datum182 hm2) ⟨3797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134264

namespace Row134265
local instance : Fact (Nat.Prime 36299) := ⟨Elkies28.K28R018.datum183.prime⟩
noncomputable def split : SplitData 36299 where
  t0 := Elkies28.K28R018.datum183.translatedRoot
  t1 := Elkies28.K28R018.datum184.translatedRoot
  t2 := Elkies28.K28R018.datum185.translatedRoot
  exponent := Elkies28.K28R018.datum183.exponent
  root0 := Elkies28.K28R018.datum183.root
  root1 := Elkies28.K28R018.datum184.root
  root2 := Elkies28.K28R018.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3798, by decide⟩ ⟨3799, by decide⟩ ⟨3800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134265) = [(3798, 2), (3799, 2), (3800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum183 (mem018 Elkies28.K28R018.datum183 hm0) ⟨3798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum184 (mem018 Elkies28.K28R018.datum184 hm1) ⟨3799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum185 (mem019 Elkies28.K28R018.datum185 hm2) ⟨3800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134265

namespace Row134266
local instance : Fact (Nat.Prime 36341) := ⟨Elkies28.K28R018.datum187.prime⟩
noncomputable def split : SplitData 36341 where
  t0 := Elkies28.K28R018.datum187.translatedRoot
  t1 := Elkies28.K28R018.datum188.translatedRoot
  t2 := Elkies28.K28R018.datum189.translatedRoot
  exponent := Elkies28.K28R018.datum187.exponent
  root0 := Elkies28.K28R018.datum187.root
  root1 := Elkies28.K28R018.datum188.root
  root2 := Elkies28.K28R018.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3802, by decide⟩ ⟨3803, by decide⟩ ⟨3804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134266) = [(3802, 2), (3803, 2), (3804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum187 (mem019 Elkies28.K28R018.datum187 hm0) ⟨3802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum188 (mem019 Elkies28.K28R018.datum188 hm1) ⟨3803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum189 (mem019 Elkies28.K28R018.datum189 hm2) ⟨3804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134266

namespace Row134267
local instance : Fact (Nat.Prime 36451) := ⟨Elkies28.K28R018.datum192.prime⟩
noncomputable def split : SplitData 36451 where
  t0 := Elkies28.K28R018.datum192.translatedRoot
  t1 := Elkies28.K28R018.datum193.translatedRoot
  t2 := Elkies28.K28R018.datum194.translatedRoot
  exponent := Elkies28.K28R018.datum192.exponent
  root0 := Elkies28.K28R018.datum192.root
  root1 := Elkies28.K28R018.datum193.root
  root2 := Elkies28.K28R018.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3807, by decide⟩ ⟨3808, by decide⟩ ⟨3809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134267) = [(3807, 2), (3808, 2), (3809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum192 (mem019 Elkies28.K28R018.datum192 hm0) ⟨3807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum193 (mem019 Elkies28.K28R018.datum193 hm1) ⟨3808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum194 (mem019 Elkies28.K28R018.datum194 hm2) ⟨3809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134267

namespace Row134268
local instance : Fact (Nat.Prime 36457) := ⟨Elkies28.K28R018.datum195.prime⟩
noncomputable def split : SplitData 36457 where
  t0 := Elkies28.K28R018.datum195.translatedRoot
  t1 := Elkies28.K28R018.datum196.translatedRoot
  t2 := Elkies28.K28R018.datum197.translatedRoot
  exponent := Elkies28.K28R018.datum195.exponent
  root0 := Elkies28.K28R018.datum195.root
  root1 := Elkies28.K28R018.datum196.root
  root2 := Elkies28.K28R018.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3810, by decide⟩ ⟨3811, by decide⟩ ⟨3812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134268) = [(3810, 2), (3811, 2), (3812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum195 (mem019 Elkies28.K28R018.datum195 hm0) ⟨3810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum196 (mem019 Elkies28.K28R018.datum196 hm1) ⟨3811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum197 (mem019 Elkies28.K28R018.datum197 hm2) ⟨3812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134268

namespace Row134269
local instance : Fact (Nat.Prime 36563) := ⟨Elkies28.K28R019.datum005.prime⟩
noncomputable def split : SplitData 36563 where
  t0 := Elkies28.K28R019.datum005.translatedRoot
  t1 := Elkies28.K28R019.datum006.translatedRoot
  t2 := Elkies28.K28R019.datum007.translatedRoot
  exponent := Elkies28.K28R019.datum005.exponent
  root0 := Elkies28.K28R019.datum005.root
  root1 := Elkies28.K28R019.datum006.root
  root2 := Elkies28.K28R019.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3820, by decide⟩ ⟨3821, by decide⟩ ⟨3822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134269) = [(3820, 2), (3821, 2), (3822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum005 (mem019 Elkies28.K28R019.datum005 hm0) ⟨3820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum006 (mem019 Elkies28.K28R019.datum006 hm1) ⟨3821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum007 (mem019 Elkies28.K28R019.datum007 hm2) ⟨3822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134269

namespace Row134270
local instance : Fact (Nat.Prime 36583) := ⟨Elkies28.K28R019.datum009.prime⟩
noncomputable def split : SplitData 36583 where
  t0 := Elkies28.K28R019.datum009.translatedRoot
  t1 := Elkies28.K28R019.datum010.translatedRoot
  t2 := Elkies28.K28R019.datum011.translatedRoot
  exponent := Elkies28.K28R019.datum009.exponent
  root0 := Elkies28.K28R019.datum009.root
  root1 := Elkies28.K28R019.datum010.root
  root2 := Elkies28.K28R019.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3824, by decide⟩ ⟨3825, by decide⟩ ⟨3826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134270) = [(3824, 2), (3825, 2), (3826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum009 (mem019 Elkies28.K28R019.datum009 hm0) ⟨3824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum010 (mem019 Elkies28.K28R019.datum010 hm1) ⟨3825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum011 (mem019 Elkies28.K28R019.datum011 hm2) ⟨3826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134270

namespace Row134271
local instance : Fact (Nat.Prime 36587) := ⟨Elkies28.K28R019.datum012.prime⟩
noncomputable def split : SplitData 36587 where
  t0 := Elkies28.K28R019.datum012.translatedRoot
  t1 := Elkies28.K28R019.datum013.translatedRoot
  t2 := Elkies28.K28R019.datum014.translatedRoot
  exponent := Elkies28.K28R019.datum012.exponent
  root0 := Elkies28.K28R019.datum012.root
  root1 := Elkies28.K28R019.datum013.root
  root2 := Elkies28.K28R019.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3827, by decide⟩ ⟨3828, by decide⟩ ⟨3829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134271) = [(3827, 2), (3828, 2), (3829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum012 (mem019 Elkies28.K28R019.datum012 hm0) ⟨3827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum013 (mem019 Elkies28.K28R019.datum013 hm1) ⟨3828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum014 (mem019 Elkies28.K28R019.datum014 hm2) ⟨3829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134271

namespace Row134272
local instance : Fact (Nat.Prime 36713) := ⟨Elkies28.K28R019.datum021.prime⟩
noncomputable def split : SplitData 36713 where
  t0 := Elkies28.K28R019.datum021.translatedRoot
  t1 := Elkies28.K28R019.datum022.translatedRoot
  t2 := Elkies28.K28R019.datum023.translatedRoot
  exponent := Elkies28.K28R019.datum021.exponent
  root0 := Elkies28.K28R019.datum021.root
  root1 := Elkies28.K28R019.datum022.root
  root2 := Elkies28.K28R019.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3836, by decide⟩ ⟨3837, by decide⟩ ⟨3838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134272) = [(3836, 2), (3837, 2), (3838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum021 (mem019 Elkies28.K28R019.datum021 hm0) ⟨3836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum022 (mem019 Elkies28.K28R019.datum022 hm1) ⟨3837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum023 (mem019 Elkies28.K28R019.datum023 hm2) ⟨3838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134272

namespace Row134273
local instance : Fact (Nat.Prime 36721) := ⟨Elkies28.K28R019.datum024.prime⟩
noncomputable def split : SplitData 36721 where
  t0 := Elkies28.K28R019.datum024.translatedRoot
  t1 := Elkies28.K28R019.datum025.translatedRoot
  t2 := Elkies28.K28R019.datum026.translatedRoot
  exponent := Elkies28.K28R019.datum024.exponent
  root0 := Elkies28.K28R019.datum024.root
  root1 := Elkies28.K28R019.datum025.root
  root2 := Elkies28.K28R019.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3839, by decide⟩ ⟨3840, by decide⟩ ⟨3841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134273) = [(3839, 2), (3840, 2), (3841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum024 (mem019 Elkies28.K28R019.datum024 hm0) ⟨3839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum025 (mem019 Elkies28.K28R019.datum025 hm1) ⟨3840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum026 (mem019 Elkies28.K28R019.datum026 hm2) ⟨3841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134273

namespace Row134274
local instance : Fact (Nat.Prime 36761) := ⟨Elkies28.K28R019.datum027.prime⟩
noncomputable def split : SplitData 36761 where
  t0 := Elkies28.K28R019.datum027.translatedRoot
  t1 := Elkies28.K28R019.datum028.translatedRoot
  t2 := Elkies28.K28R019.datum029.translatedRoot
  exponent := Elkies28.K28R019.datum027.exponent
  root0 := Elkies28.K28R019.datum027.root
  root1 := Elkies28.K28R019.datum028.root
  root2 := Elkies28.K28R019.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3842, by decide⟩ ⟨3843, by decide⟩ ⟨3844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134274) = [(3842, 2), (3843, 2), (3844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum027 (mem019 Elkies28.K28R019.datum027 hm0) ⟨3842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum028 (mem019 Elkies28.K28R019.datum028 hm1) ⟨3843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum029 (mem019 Elkies28.K28R019.datum029 hm2) ⟨3844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134274

namespace Row134275
local instance : Fact (Nat.Prime 36877) := ⟨Elkies28.K28R019.datum036.prime⟩
noncomputable def split : SplitData 36877 where
  t0 := Elkies28.K28R019.datum036.translatedRoot
  t1 := Elkies28.K28R019.datum037.translatedRoot
  t2 := Elkies28.K28R019.datum038.translatedRoot
  exponent := Elkies28.K28R019.datum036.exponent
  root0 := Elkies28.K28R019.datum036.root
  root1 := Elkies28.K28R019.datum037.root
  root2 := Elkies28.K28R019.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3851, by decide⟩ ⟨3852, by decide⟩ ⟨3853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134275) = [(3851, 2), (3852, 2), (3853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum036 (mem019 Elkies28.K28R019.datum036 hm0) ⟨3851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum037 (mem019 Elkies28.K28R019.datum037 hm1) ⟨3852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum038 (mem019 Elkies28.K28R019.datum038 hm2) ⟨3853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134275

namespace Row134276
local instance : Fact (Nat.Prime 36929) := ⟨Elkies28.K28R019.datum041.prime⟩
noncomputable def split : SplitData 36929 where
  t0 := Elkies28.K28R019.datum041.translatedRoot
  t1 := Elkies28.K28R019.datum042.translatedRoot
  t2 := Elkies28.K28R019.datum043.translatedRoot
  exponent := Elkies28.K28R019.datum041.exponent
  root0 := Elkies28.K28R019.datum041.root
  root1 := Elkies28.K28R019.datum042.root
  root2 := Elkies28.K28R019.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3856, by decide⟩ ⟨3857, by decide⟩ ⟨3858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134276) = [(3856, 2), (3857, 2), (3858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum041 (mem019 Elkies28.K28R019.datum041 hm0) ⟨3856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum042 (mem019 Elkies28.K28R019.datum042 hm1) ⟨3857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum043 (mem019 Elkies28.K28R019.datum043 hm2) ⟨3858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134276

namespace Row134277
local instance : Fact (Nat.Prime 37039) := ⟨Elkies28.K28R019.datum051.prime⟩
noncomputable def split : SplitData 37039 where
  t0 := Elkies28.K28R019.datum051.translatedRoot
  t1 := Elkies28.K28R019.datum052.translatedRoot
  t2 := Elkies28.K28R019.datum053.translatedRoot
  exponent := Elkies28.K28R019.datum051.exponent
  root0 := Elkies28.K28R019.datum051.root
  root1 := Elkies28.K28R019.datum052.root
  root2 := Elkies28.K28R019.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3866, by decide⟩ ⟨3867, by decide⟩ ⟨3868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134277) = [(3866, 2), (3867, 2), (3868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum051 (mem019 Elkies28.K28R019.datum051 hm0) ⟨3866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum052 (mem019 Elkies28.K28R019.datum052 hm1) ⟨3867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum053 (mem019 Elkies28.K28R019.datum053 hm2) ⟨3868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134277

namespace Row134278
local instance : Fact (Nat.Prime 37123) := ⟨Elkies28.K28R019.datum057.prime⟩
noncomputable def split : SplitData 37123 where
  t0 := Elkies28.K28R019.datum057.translatedRoot
  t1 := Elkies28.K28R019.datum058.translatedRoot
  t2 := Elkies28.K28R019.datum059.translatedRoot
  exponent := Elkies28.K28R019.datum057.exponent
  root0 := Elkies28.K28R019.datum057.root
  root1 := Elkies28.K28R019.datum058.root
  root2 := Elkies28.K28R019.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3872, by decide⟩ ⟨3873, by decide⟩ ⟨3874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134278) = [(3872, 2), (3873, 2), (3874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum057 (mem019 Elkies28.K28R019.datum057 hm0) ⟨3872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum058 (mem019 Elkies28.K28R019.datum058 hm1) ⟨3873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum059 (mem019 Elkies28.K28R019.datum059 hm2) ⟨3874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134278

namespace Row134279
local instance : Fact (Nat.Prime 37181) := ⟨Elkies28.K28R019.datum061.prime⟩
noncomputable def split : SplitData 37181 where
  t0 := Elkies28.K28R019.datum061.translatedRoot
  t1 := Elkies28.K28R019.datum062.translatedRoot
  t2 := Elkies28.K28R019.datum063.translatedRoot
  exponent := Elkies28.K28R019.datum061.exponent
  root0 := Elkies28.K28R019.datum061.root
  root1 := Elkies28.K28R019.datum062.root
  root2 := Elkies28.K28R019.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3876, by decide⟩ ⟨3877, by decide⟩ ⟨3878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134279) = [(3876, 2), (3877, 2), (3878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum061 (mem019 Elkies28.K28R019.datum061 hm0) ⟨3876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum062 (mem019 Elkies28.K28R019.datum062 hm1) ⟨3877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum063 (mem019 Elkies28.K28R019.datum063 hm2) ⟨3878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134279

namespace Row134280
local instance : Fact (Nat.Prime 37243) := ⟨Elkies28.K28R019.datum067.prime⟩
noncomputable def split : SplitData 37243 where
  t0 := Elkies28.K28R019.datum067.translatedRoot
  t1 := Elkies28.K28R019.datum068.translatedRoot
  t2 := Elkies28.K28R019.datum069.translatedRoot
  exponent := Elkies28.K28R019.datum067.exponent
  root0 := Elkies28.K28R019.datum067.root
  root1 := Elkies28.K28R019.datum068.root
  root2 := Elkies28.K28R019.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3882, by decide⟩ ⟨3883, by decide⟩ ⟨3884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134280) = [(3882, 2), (3883, 2), (3884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum067 (mem019 Elkies28.K28R019.datum067 hm0) ⟨3882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum068 (mem019 Elkies28.K28R019.datum068 hm1) ⟨3883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum069 (mem019 Elkies28.K28R019.datum069 hm2) ⟨3884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134280

namespace Row134281
local instance : Fact (Nat.Prime 37409) := ⟨Elkies28.K28R019.datum079.prime⟩
noncomputable def split : SplitData 37409 where
  t0 := Elkies28.K28R019.datum079.translatedRoot
  t1 := Elkies28.K28R019.datum080.translatedRoot
  t2 := Elkies28.K28R019.datum081.translatedRoot
  exponent := Elkies28.K28R019.datum079.exponent
  root0 := Elkies28.K28R019.datum079.root
  root1 := Elkies28.K28R019.datum080.root
  root2 := Elkies28.K28R019.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3894, by decide⟩ ⟨3895, by decide⟩ ⟨3896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134281) = [(3894, 2), (3895, 2), (3896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum079 (mem019 Elkies28.K28R019.datum079 hm0) ⟨3894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum080 (mem019 Elkies28.K28R019.datum080 hm1) ⟨3895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum081 (mem019 Elkies28.K28R019.datum081 hm2) ⟨3896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134281

namespace Row134282
local instance : Fact (Nat.Prime 37493) := ⟨Elkies28.K28R019.datum085.prime⟩
noncomputable def split : SplitData 37493 where
  t0 := Elkies28.K28R019.datum085.translatedRoot
  t1 := Elkies28.K28R019.datum086.translatedRoot
  t2 := Elkies28.K28R019.datum087.translatedRoot
  exponent := Elkies28.K28R019.datum085.exponent
  root0 := Elkies28.K28R019.datum085.root
  root1 := Elkies28.K28R019.datum086.root
  root2 := Elkies28.K28R019.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3900, by decide⟩ ⟨3901, by decide⟩ ⟨3902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134282) = [(3900, 2), (3901, 2), (3902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum085 (mem019 Elkies28.K28R019.datum085 hm0) ⟨3900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum086 (mem019 Elkies28.K28R019.datum086 hm1) ⟨3901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum087 (mem019 Elkies28.K28R019.datum087 hm2) ⟨3902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134282

namespace Row134283
local instance : Fact (Nat.Prime 37549) := ⟨Elkies28.K28R019.datum093.prime⟩
noncomputable def split : SplitData 37549 where
  t0 := Elkies28.K28R019.datum093.translatedRoot
  t1 := Elkies28.K28R019.datum094.translatedRoot
  t2 := Elkies28.K28R019.datum095.translatedRoot
  exponent := Elkies28.K28R019.datum093.exponent
  root0 := Elkies28.K28R019.datum093.root
  root1 := Elkies28.K28R019.datum094.root
  root2 := Elkies28.K28R019.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3908, by decide⟩ ⟨3909, by decide⟩ ⟨3910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134283) = [(3908, 2), (3909, 2), (3910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum093 (mem019 Elkies28.K28R019.datum093 hm0) ⟨3908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum094 (mem019 Elkies28.K28R019.datum094 hm1) ⟨3909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum095 (mem019 Elkies28.K28R019.datum095 hm2) ⟨3910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134283

namespace Row134284
local instance : Fact (Nat.Prime 37619) := ⟨Elkies28.K28R019.datum101.prime⟩
noncomputable def split : SplitData 37619 where
  t0 := Elkies28.K28R019.datum101.translatedRoot
  t1 := Elkies28.K28R019.datum102.translatedRoot
  t2 := Elkies28.K28R019.datum103.translatedRoot
  exponent := Elkies28.K28R019.datum101.exponent
  root0 := Elkies28.K28R019.datum101.root
  root1 := Elkies28.K28R019.datum102.root
  root2 := Elkies28.K28R019.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3916, by decide⟩ ⟨3917, by decide⟩ ⟨3918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134284) = [(3916, 2), (3917, 2), (3918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum101 (mem019 Elkies28.K28R019.datum101 hm0) ⟨3916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum102 (mem019 Elkies28.K28R019.datum102 hm1) ⟨3917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum103 (mem019 Elkies28.K28R019.datum103 hm2) ⟨3918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134284

namespace Row134285
local instance : Fact (Nat.Prime 37657) := ⟨Elkies28.K28R019.datum105.prime⟩
noncomputable def split : SplitData 37657 where
  t0 := Elkies28.K28R019.datum105.translatedRoot
  t1 := Elkies28.K28R019.datum106.translatedRoot
  t2 := Elkies28.K28R019.datum107.translatedRoot
  exponent := Elkies28.K28R019.datum105.exponent
  root0 := Elkies28.K28R019.datum105.root
  root1 := Elkies28.K28R019.datum106.root
  root2 := Elkies28.K28R019.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3920, by decide⟩ ⟨3921, by decide⟩ ⟨3922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134285) = [(3920, 2), (3921, 2), (3922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum105 (mem019 Elkies28.K28R019.datum105 hm0) ⟨3920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum106 (mem019 Elkies28.K28R019.datum106 hm1) ⟨3921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum107 (mem019 Elkies28.K28R019.datum107 hm2) ⟨3922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134285

namespace Row134286
local instance : Fact (Nat.Prime 37693) := ⟨Elkies28.K28R019.datum109.prime⟩
noncomputable def split : SplitData 37693 where
  t0 := Elkies28.K28R019.datum109.translatedRoot
  t1 := Elkies28.K28R019.datum110.translatedRoot
  t2 := Elkies28.K28R019.datum111.translatedRoot
  exponent := Elkies28.K28R019.datum109.exponent
  root0 := Elkies28.K28R019.datum109.root
  root1 := Elkies28.K28R019.datum110.root
  root2 := Elkies28.K28R019.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3924, by decide⟩ ⟨3925, by decide⟩ ⟨3926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134286) = [(3924, 2), (3925, 2), (3926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum109 (mem019 Elkies28.K28R019.datum109 hm0) ⟨3924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum110 (mem019 Elkies28.K28R019.datum110 hm1) ⟨3925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum111 (mem019 Elkies28.K28R019.datum111 hm2) ⟨3926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134286

namespace Row134287
local instance : Fact (Nat.Prime 37783) := ⟨Elkies28.K28R019.datum114.prime⟩
noncomputable def split : SplitData 37783 where
  t0 := Elkies28.K28R019.datum114.translatedRoot
  t1 := Elkies28.K28R019.datum115.translatedRoot
  t2 := Elkies28.K28R019.datum116.translatedRoot
  exponent := Elkies28.K28R019.datum114.exponent
  root0 := Elkies28.K28R019.datum114.root
  root1 := Elkies28.K28R019.datum115.root
  root2 := Elkies28.K28R019.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3929, by decide⟩ ⟨3930, by decide⟩ ⟨3931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134287) = [(3929, 2), (3930, 2), (3931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum114 (mem019 Elkies28.K28R019.datum114 hm0) ⟨3929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum115 (mem019 Elkies28.K28R019.datum115 hm1) ⟨3930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum116 (mem019 Elkies28.K28R019.datum116 hm2) ⟨3931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134287

namespace Row134288
local instance : Fact (Nat.Prime 37847) := ⟨Elkies28.K28R019.datum119.prime⟩
noncomputable def split : SplitData 37847 where
  t0 := Elkies28.K28R019.datum119.translatedRoot
  t1 := Elkies28.K28R019.datum120.translatedRoot
  t2 := Elkies28.K28R019.datum121.translatedRoot
  exponent := Elkies28.K28R019.datum119.exponent
  root0 := Elkies28.K28R019.datum119.root
  root1 := Elkies28.K28R019.datum120.root
  root2 := Elkies28.K28R019.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3934, by decide⟩ ⟨3935, by decide⟩ ⟨3936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134288) = [(3934, 2), (3935, 2), (3936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum119 (mem019 Elkies28.K28R019.datum119 hm0) ⟨3934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum120 (mem019 Elkies28.K28R019.datum120 hm1) ⟨3935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum121 (mem019 Elkies28.K28R019.datum121 hm2) ⟨3936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134288

namespace Row134289
local instance : Fact (Nat.Prime 37957) := ⟨Elkies28.K28R019.datum128.prime⟩
noncomputable def split : SplitData 37957 where
  t0 := Elkies28.K28R019.datum128.translatedRoot
  t1 := Elkies28.K28R019.datum129.translatedRoot
  t2 := Elkies28.K28R019.datum130.translatedRoot
  exponent := Elkies28.K28R019.datum128.exponent
  root0 := Elkies28.K28R019.datum128.root
  root1 := Elkies28.K28R019.datum129.root
  root2 := Elkies28.K28R019.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3943, by decide⟩ ⟨3944, by decide⟩ ⟨3945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134289) = [(3943, 2), (3944, 2), (3945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum128 (mem019 Elkies28.K28R019.datum128 hm0) ⟨3943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum129 (mem019 Elkies28.K28R019.datum129 hm1) ⟨3944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum130 (mem019 Elkies28.K28R019.datum130 hm2) ⟨3945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134289

namespace Row134290
local instance : Fact (Nat.Prime 38167) := ⟨Elkies28.K28R019.datum141.prime⟩
noncomputable def split : SplitData 38167 where
  t0 := Elkies28.K28R019.datum141.translatedRoot
  t1 := Elkies28.K28R019.datum142.translatedRoot
  t2 := Elkies28.K28R019.datum143.translatedRoot
  exponent := Elkies28.K28R019.datum141.exponent
  root0 := Elkies28.K28R019.datum141.root
  root1 := Elkies28.K28R019.datum142.root
  root2 := Elkies28.K28R019.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3956, by decide⟩ ⟨3957, by decide⟩ ⟨3958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134290) = [(3956, 2), (3957, 2), (3958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum141 (mem019 Elkies28.K28R019.datum141 hm0) ⟨3956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum142 (mem019 Elkies28.K28R019.datum142 hm1) ⟨3957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum143 (mem019 Elkies28.K28R019.datum143 hm2) ⟨3958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134290

namespace Row134291
local instance : Fact (Nat.Prime 38231) := ⟨Elkies28.K28R019.datum147.prime⟩
noncomputable def split : SplitData 38231 where
  t0 := Elkies28.K28R019.datum147.translatedRoot
  t1 := Elkies28.K28R019.datum148.translatedRoot
  t2 := Elkies28.K28R019.datum149.translatedRoot
  exponent := Elkies28.K28R019.datum147.exponent
  root0 := Elkies28.K28R019.datum147.root
  root1 := Elkies28.K28R019.datum148.root
  root2 := Elkies28.K28R019.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3962, by decide⟩ ⟨3963, by decide⟩ ⟨3964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134291) = [(3962, 2), (3963, 2), (3964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum147 (mem019 Elkies28.K28R019.datum147 hm0) ⟨3962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum148 (mem019 Elkies28.K28R019.datum148 hm1) ⟨3963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum149 (mem019 Elkies28.K28R019.datum149 hm2) ⟨3964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134291

namespace Row134292
local instance : Fact (Nat.Prime 38273) := ⟨Elkies28.K28R019.datum151.prime⟩
noncomputable def split : SplitData 38273 where
  t0 := Elkies28.K28R019.datum151.translatedRoot
  t1 := Elkies28.K28R019.datum152.translatedRoot
  t2 := Elkies28.K28R019.datum153.translatedRoot
  exponent := Elkies28.K28R019.datum151.exponent
  root0 := Elkies28.K28R019.datum151.root
  root1 := Elkies28.K28R019.datum152.root
  root2 := Elkies28.K28R019.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3966, by decide⟩ ⟨3967, by decide⟩ ⟨3968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134292) = [(3966, 2), (3967, 2), (3968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum151 (mem019 Elkies28.K28R019.datum151 hm0) ⟨3966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum152 (mem019 Elkies28.K28R019.datum152 hm1) ⟨3967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum153 (mem019 Elkies28.K28R019.datum153 hm2) ⟨3968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134292

namespace Row134293
local instance : Fact (Nat.Prime 38327) := ⟨Elkies28.K28R019.datum157.prime⟩
noncomputable def split : SplitData 38327 where
  t0 := Elkies28.K28R019.datum157.translatedRoot
  t1 := Elkies28.K28R019.datum158.translatedRoot
  t2 := Elkies28.K28R019.datum159.translatedRoot
  exponent := Elkies28.K28R019.datum157.exponent
  root0 := Elkies28.K28R019.datum157.root
  root1 := Elkies28.K28R019.datum158.root
  root2 := Elkies28.K28R019.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3972, by decide⟩ ⟨3973, by decide⟩ ⟨3974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134293) = [(3972, 2), (3973, 2), (3974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum157 (mem019 Elkies28.K28R019.datum157 hm0) ⟨3972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum158 (mem019 Elkies28.K28R019.datum158 hm1) ⟨3973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum159 (mem019 Elkies28.K28R019.datum159 hm2) ⟨3974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134293

namespace Row134294
local instance : Fact (Nat.Prime 38377) := ⟨Elkies28.K28R019.datum162.prime⟩
noncomputable def split : SplitData 38377 where
  t0 := Elkies28.K28R019.datum162.translatedRoot
  t1 := Elkies28.K28R019.datum163.translatedRoot
  t2 := Elkies28.K28R019.datum164.translatedRoot
  exponent := Elkies28.K28R019.datum162.exponent
  root0 := Elkies28.K28R019.datum162.root
  root1 := Elkies28.K28R019.datum163.root
  root2 := Elkies28.K28R019.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3977, by decide⟩ ⟨3978, by decide⟩ ⟨3979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134294) = [(3977, 2), (3978, 2), (3979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum162 (mem019 Elkies28.K28R019.datum162 hm0) ⟨3977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum163 (mem019 Elkies28.K28R019.datum163 hm1) ⟨3978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum164 (mem019 Elkies28.K28R019.datum164 hm2) ⟨3979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134294

namespace Row134295
local instance : Fact (Nat.Prime 38393) := ⟨Elkies28.K28R019.datum165.prime⟩
noncomputable def split : SplitData 38393 where
  t0 := Elkies28.K28R019.datum165.translatedRoot
  t1 := Elkies28.K28R019.datum166.translatedRoot
  t2 := Elkies28.K28R019.datum167.translatedRoot
  exponent := Elkies28.K28R019.datum165.exponent
  root0 := Elkies28.K28R019.datum165.root
  root1 := Elkies28.K28R019.datum166.root
  root2 := Elkies28.K28R019.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3980, by decide⟩ ⟨3981, by decide⟩ ⟨3982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134295) = [(3980, 2), (3981, 2), (3982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum165 (mem019 Elkies28.K28R019.datum165 hm0) ⟨3980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum166 (mem019 Elkies28.K28R019.datum166 hm1) ⟨3981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum167 (mem019 Elkies28.K28R019.datum167 hm2) ⟨3982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134295

namespace Row134296
local instance : Fact (Nat.Prime 38639) := ⟨Elkies28.K28R019.datum175.prime⟩
noncomputable def split : SplitData 38639 where
  t0 := Elkies28.K28R019.datum175.translatedRoot
  t1 := Elkies28.K28R019.datum176.translatedRoot
  t2 := Elkies28.K28R019.datum177.translatedRoot
  exponent := Elkies28.K28R019.datum175.exponent
  root0 := Elkies28.K28R019.datum175.root
  root1 := Elkies28.K28R019.datum176.root
  root2 := Elkies28.K28R019.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3990, by decide⟩ ⟨3991, by decide⟩ ⟨3992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134296) = [(3990, 2), (3991, 2), (3992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum175 (mem019 Elkies28.K28R019.datum175 hm0) ⟨3990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum176 (mem019 Elkies28.K28R019.datum176 hm1) ⟨3991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum177 (mem019 Elkies28.K28R019.datum177 hm2) ⟨3992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134296

namespace Row134297
local instance : Fact (Nat.Prime 38671) := ⟨Elkies28.K28R019.datum179.prime⟩
noncomputable def split : SplitData 38671 where
  t0 := Elkies28.K28R019.datum179.translatedRoot
  t1 := Elkies28.K28R019.datum180.translatedRoot
  t2 := Elkies28.K28R019.datum181.translatedRoot
  exponent := Elkies28.K28R019.datum179.exponent
  root0 := Elkies28.K28R019.datum179.root
  root1 := Elkies28.K28R019.datum180.root
  root2 := Elkies28.K28R019.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3994, by decide⟩ ⟨3995, by decide⟩ ⟨3996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134297) = [(3994, 2), (3995, 2), (3996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum179 (mem019 Elkies28.K28R019.datum179 hm0) ⟨3994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum180 (mem019 Elkies28.K28R019.datum180 hm1) ⟨3995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum181 (mem019 Elkies28.K28R019.datum181 hm2) ⟨3996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134297

namespace Row134298
local instance : Fact (Nat.Prime 38677) := ⟨Elkies28.K28R019.datum182.prime⟩
noncomputable def split : SplitData 38677 where
  t0 := Elkies28.K28R019.datum182.translatedRoot
  t1 := Elkies28.K28R019.datum183.translatedRoot
  t2 := Elkies28.K28R019.datum184.translatedRoot
  exponent := Elkies28.K28R019.datum182.exponent
  root0 := Elkies28.K28R019.datum182.root
  root1 := Elkies28.K28R019.datum183.root
  root2 := Elkies28.K28R019.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3997, by decide⟩ ⟨3998, by decide⟩ ⟨3999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134298) = [(3997, 2), (3998, 2), (3999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ Elkies28.K28C019.rawData := by simp [Elkies28.K28C019.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum182 (mem019 Elkies28.K28R019.datum182 hm0) ⟨3997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum183 (mem019 Elkies28.K28R019.datum183 hm1) ⟨3998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum184 (mem019 Elkies28.K28R019.datum184 hm2) ⟨3999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134298

namespace Row134299
local instance : Fact (Nat.Prime 38749) := ⟨Elkies28.K28R019.datum192.prime⟩
noncomputable def split : SplitData 38749 where
  t0 := Elkies28.K28R019.datum192.translatedRoot
  t1 := Elkies28.K28R019.datum193.translatedRoot
  t2 := Elkies28.K28R019.datum194.translatedRoot
  exponent := Elkies28.K28R019.datum192.exponent
  root0 := Elkies28.K28R019.datum192.root
  root1 := Elkies28.K28R019.datum193.root
  root2 := Elkies28.K28R019.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4007, by decide⟩ ⟨4008, by decide⟩ ⟨4009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134299) = [(4007, 2), (4008, 2), (4009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum192 (mem020 Elkies28.K28R019.datum192 hm0) ⟨4007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum193 (mem020 Elkies28.K28R019.datum193 hm1) ⟨4008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R019.datum194 (mem020 Elkies28.K28R019.datum194 hm2) ⟨4009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134299

namespace Row134300
local instance : Fact (Nat.Prime 38833) := ⟨Elkies28.K28R019.datum199.prime⟩
noncomputable def split : SplitData 38833 where
  t0 := Elkies28.K28R019.datum199.translatedRoot
  t1 := Elkies28.K28R020.datum000.translatedRoot
  t2 := Elkies28.K28R020.datum001.translatedRoot
  exponent := Elkies28.K28R019.datum199.exponent
  root0 := Elkies28.K28R019.datum199.root
  root1 := Elkies28.K28R020.datum000.root
  root2 := Elkies28.K28R020.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4014, by decide⟩ ⟨4015, by decide⟩ ⟨4016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134300) = [(4014, 2), (4015, 2), (4016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R019.datum199 (mem020 Elkies28.K28R019.datum199 hm0) ⟨4014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum000 (mem020 Elkies28.K28R020.datum000 hm1) ⟨4015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum001 (mem020 Elkies28.K28R020.datum001 hm2) ⟨4016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134300

namespace Row134301
local instance : Fact (Nat.Prime 38891) := ⟨Elkies28.K28R020.datum005.prime⟩
noncomputable def split : SplitData 38891 where
  t0 := Elkies28.K28R020.datum005.translatedRoot
  t1 := Elkies28.K28R020.datum006.translatedRoot
  t2 := Elkies28.K28R020.datum007.translatedRoot
  exponent := Elkies28.K28R020.datum005.exponent
  root0 := Elkies28.K28R020.datum005.root
  root1 := Elkies28.K28R020.datum006.root
  root2 := Elkies28.K28R020.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4020, by decide⟩ ⟨4021, by decide⟩ ⟨4022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134301) = [(4020, 2), (4021, 2), (4022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum005 (mem020 Elkies28.K28R020.datum005 hm0) ⟨4020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum006 (mem020 Elkies28.K28R020.datum006 hm1) ⟨4021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum007 (mem020 Elkies28.K28R020.datum007 hm2) ⟨4022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134301

namespace Row134302
local instance : Fact (Nat.Prime 38953) := ⟨Elkies28.K28R020.datum011.prime⟩
noncomputable def split : SplitData 38953 where
  t0 := Elkies28.K28R020.datum011.translatedRoot
  t1 := Elkies28.K28R020.datum012.translatedRoot
  t2 := Elkies28.K28R020.datum013.translatedRoot
  exponent := Elkies28.K28R020.datum011.exponent
  root0 := Elkies28.K28R020.datum011.root
  root1 := Elkies28.K28R020.datum012.root
  root2 := Elkies28.K28R020.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4026, by decide⟩ ⟨4027, by decide⟩ ⟨4028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134302) = [(4026, 2), (4027, 2), (4028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum011 (mem020 Elkies28.K28R020.datum011 hm0) ⟨4026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum012 (mem020 Elkies28.K28R020.datum012 hm1) ⟨4027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum013 (mem020 Elkies28.K28R020.datum013 hm2) ⟨4028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134302

namespace Row134303
local instance : Fact (Nat.Prime 38977) := ⟨Elkies28.K28R020.datum014.prime⟩
noncomputable def split : SplitData 38977 where
  t0 := Elkies28.K28R020.datum014.translatedRoot
  t1 := Elkies28.K28R020.datum015.translatedRoot
  t2 := Elkies28.K28R020.datum016.translatedRoot
  exponent := Elkies28.K28R020.datum014.exponent
  root0 := Elkies28.K28R020.datum014.root
  root1 := Elkies28.K28R020.datum015.root
  root2 := Elkies28.K28R020.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4029, by decide⟩ ⟨4030, by decide⟩ ⟨4031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134303) = [(4029, 2), (4030, 2), (4031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum014 (mem020 Elkies28.K28R020.datum014 hm0) ⟨4029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum015 (mem020 Elkies28.K28R020.datum015 hm1) ⟨4030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum016 (mem020 Elkies28.K28R020.datum016 hm2) ⟨4031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134303

namespace Row134304
local instance : Fact (Nat.Prime 39019) := ⟨Elkies28.K28R020.datum018.prime⟩
noncomputable def split : SplitData 39019 where
  t0 := Elkies28.K28R020.datum018.translatedRoot
  t1 := Elkies28.K28R020.datum019.translatedRoot
  t2 := Elkies28.K28R020.datum020.translatedRoot
  exponent := Elkies28.K28R020.datum018.exponent
  root0 := Elkies28.K28R020.datum018.root
  root1 := Elkies28.K28R020.datum019.root
  root2 := Elkies28.K28R020.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4033, by decide⟩ ⟨4034, by decide⟩ ⟨4035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134304) = [(4033, 2), (4034, 2), (4035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum018 (mem020 Elkies28.K28R020.datum018 hm0) ⟨4033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum019 (mem020 Elkies28.K28R020.datum019 hm1) ⟨4034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum020 (mem020 Elkies28.K28R020.datum020 hm2) ⟨4035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134304

namespace Row134305
local instance : Fact (Nat.Prime 39199) := ⟨Elkies28.K28R020.datum029.prime⟩
noncomputable def split : SplitData 39199 where
  t0 := Elkies28.K28R020.datum029.translatedRoot
  t1 := Elkies28.K28R020.datum030.translatedRoot
  t2 := Elkies28.K28R020.datum031.translatedRoot
  exponent := Elkies28.K28R020.datum029.exponent
  root0 := Elkies28.K28R020.datum029.root
  root1 := Elkies28.K28R020.datum030.root
  root2 := Elkies28.K28R020.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4044, by decide⟩ ⟨4045, by decide⟩ ⟨4046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134305) = [(4044, 2), (4045, 2), (4046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum029 (mem020 Elkies28.K28R020.datum029 hm0) ⟨4044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum030 (mem020 Elkies28.K28R020.datum030 hm1) ⟨4045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum031 (mem020 Elkies28.K28R020.datum031 hm2) ⟨4046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134305

namespace Row134306
local instance : Fact (Nat.Prime 39301) := ⟨Elkies28.K28R020.datum038.prime⟩
noncomputable def split : SplitData 39301 where
  t0 := Elkies28.K28R020.datum038.translatedRoot
  t1 := Elkies28.K28R020.datum039.translatedRoot
  t2 := Elkies28.K28R020.datum040.translatedRoot
  exponent := Elkies28.K28R020.datum038.exponent
  root0 := Elkies28.K28R020.datum038.root
  root1 := Elkies28.K28R020.datum039.root
  root2 := Elkies28.K28R020.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4053, by decide⟩ ⟨4054, by decide⟩ ⟨4055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134306) = [(4053, 2), (4054, 2), (4055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum038 (mem020 Elkies28.K28R020.datum038 hm0) ⟨4053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum039 (mem020 Elkies28.K28R020.datum039 hm1) ⟨4054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum040 (mem020 Elkies28.K28R020.datum040 hm2) ⟨4055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134306

namespace Row134307
local instance : Fact (Nat.Prime 39317) := ⟨Elkies28.K28R020.datum042.prime⟩
noncomputable def split : SplitData 39317 where
  t0 := Elkies28.K28R020.datum042.translatedRoot
  t1 := Elkies28.K28R020.datum043.translatedRoot
  t2 := Elkies28.K28R020.datum044.translatedRoot
  exponent := Elkies28.K28R020.datum042.exponent
  root0 := Elkies28.K28R020.datum042.root
  root1 := Elkies28.K28R020.datum043.root
  root2 := Elkies28.K28R020.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4057, by decide⟩ ⟨4058, by decide⟩ ⟨4059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134307) = [(4057, 2), (4058, 2), (4059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum042 (mem020 Elkies28.K28R020.datum042 hm0) ⟨4057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum043 (mem020 Elkies28.K28R020.datum043 hm1) ⟨4058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum044 (mem020 Elkies28.K28R020.datum044 hm2) ⟨4059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134307

namespace Row134308
local instance : Fact (Nat.Prime 39323) := ⟨Elkies28.K28R020.datum045.prime⟩
noncomputable def split : SplitData 39323 where
  t0 := Elkies28.K28R020.datum045.translatedRoot
  t1 := Elkies28.K28R020.datum046.translatedRoot
  t2 := Elkies28.K28R020.datum047.translatedRoot
  exponent := Elkies28.K28R020.datum045.exponent
  root0 := Elkies28.K28R020.datum045.root
  root1 := Elkies28.K28R020.datum046.root
  root2 := Elkies28.K28R020.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4060, by decide⟩ ⟨4061, by decide⟩ ⟨4062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134308) = [(4060, 2), (4061, 2), (4062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum045 (mem020 Elkies28.K28R020.datum045 hm0) ⟨4060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum046 (mem020 Elkies28.K28R020.datum046 hm1) ⟨4061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum047 (mem020 Elkies28.K28R020.datum047 hm2) ⟨4062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134308

namespace Row134309
local instance : Fact (Nat.Prime 39371) := ⟨Elkies28.K28R020.datum051.prime⟩
noncomputable def split : SplitData 39371 where
  t0 := Elkies28.K28R020.datum051.translatedRoot
  t1 := Elkies28.K28R020.datum052.translatedRoot
  t2 := Elkies28.K28R020.datum053.translatedRoot
  exponent := Elkies28.K28R020.datum051.exponent
  root0 := Elkies28.K28R020.datum051.root
  root1 := Elkies28.K28R020.datum052.root
  root2 := Elkies28.K28R020.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4066, by decide⟩ ⟨4067, by decide⟩ ⟨4068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134309) = [(4066, 2), (4067, 2), (4068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum051 (mem020 Elkies28.K28R020.datum051 hm0) ⟨4066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum052 (mem020 Elkies28.K28R020.datum052 hm1) ⟨4067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum053 (mem020 Elkies28.K28R020.datum053 hm2) ⟨4068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134309

namespace Row134310
local instance : Fact (Nat.Prime 39397) := ⟨Elkies28.K28R020.datum056.prime⟩
noncomputable def split : SplitData 39397 where
  t0 := Elkies28.K28R020.datum056.translatedRoot
  t1 := Elkies28.K28R020.datum057.translatedRoot
  t2 := Elkies28.K28R020.datum058.translatedRoot
  exponent := Elkies28.K28R020.datum056.exponent
  root0 := Elkies28.K28R020.datum056.root
  root1 := Elkies28.K28R020.datum057.root
  root2 := Elkies28.K28R020.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4071, by decide⟩ ⟨4072, by decide⟩ ⟨4073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134310) = [(4071, 2), (4072, 2), (4073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum056 (mem020 Elkies28.K28R020.datum056 hm0) ⟨4071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum057 (mem020 Elkies28.K28R020.datum057 hm1) ⟨4072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum058 (mem020 Elkies28.K28R020.datum058 hm2) ⟨4073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134310

namespace Row134311
local instance : Fact (Nat.Prime 39461) := ⟨Elkies28.K28R020.datum061.prime⟩
noncomputable def split : SplitData 39461 where
  t0 := Elkies28.K28R020.datum061.translatedRoot
  t1 := Elkies28.K28R020.datum062.translatedRoot
  t2 := Elkies28.K28R020.datum063.translatedRoot
  exponent := Elkies28.K28R020.datum061.exponent
  root0 := Elkies28.K28R020.datum061.root
  root1 := Elkies28.K28R020.datum062.root
  root2 := Elkies28.K28R020.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4076, by decide⟩ ⟨4077, by decide⟩ ⟨4078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134311) = [(4076, 2), (4077, 2), (4078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum061 (mem020 Elkies28.K28R020.datum061 hm0) ⟨4076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum062 (mem020 Elkies28.K28R020.datum062 hm1) ⟨4077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum063 (mem020 Elkies28.K28R020.datum063 hm2) ⟨4078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134311

namespace Row134312
local instance : Fact (Nat.Prime 39659) := ⟨Elkies28.K28R020.datum068.prime⟩
noncomputable def split : SplitData 39659 where
  t0 := Elkies28.K28R020.datum068.translatedRoot
  t1 := Elkies28.K28R020.datum069.translatedRoot
  t2 := Elkies28.K28R020.datum070.translatedRoot
  exponent := Elkies28.K28R020.datum068.exponent
  root0 := Elkies28.K28R020.datum068.root
  root1 := Elkies28.K28R020.datum069.root
  root2 := Elkies28.K28R020.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4083, by decide⟩ ⟨4084, by decide⟩ ⟨4085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134312) = [(4083, 2), (4084, 2), (4085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum068 (mem020 Elkies28.K28R020.datum068 hm0) ⟨4083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum069 (mem020 Elkies28.K28R020.datum069 hm1) ⟨4084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum070 (mem020 Elkies28.K28R020.datum070 hm2) ⟨4085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134312

namespace Row134313
local instance : Fact (Nat.Prime 39821) := ⟨Elkies28.K28R020.datum081.prime⟩
noncomputable def split : SplitData 39821 where
  t0 := Elkies28.K28R020.datum081.translatedRoot
  t1 := Elkies28.K28R020.datum082.translatedRoot
  t2 := Elkies28.K28R020.datum083.translatedRoot
  exponent := Elkies28.K28R020.datum081.exponent
  root0 := Elkies28.K28R020.datum081.root
  root1 := Elkies28.K28R020.datum082.root
  root2 := Elkies28.K28R020.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4096, by decide⟩ ⟨4097, by decide⟩ ⟨4098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134313) = [(4096, 2), (4097, 2), (4098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum081 (mem020 Elkies28.K28R020.datum081 hm0) ⟨4096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum082 (mem020 Elkies28.K28R020.datum082 hm1) ⟨4097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum083 (mem020 Elkies28.K28R020.datum083 hm2) ⟨4098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134313

namespace Row134314
local instance : Fact (Nat.Prime 39863) := ⟨Elkies28.K28R020.datum088.prime⟩
noncomputable def split : SplitData 39863 where
  t0 := Elkies28.K28R020.datum088.translatedRoot
  t1 := Elkies28.K28R020.datum089.translatedRoot
  t2 := Elkies28.K28R020.datum090.translatedRoot
  exponent := Elkies28.K28R020.datum088.exponent
  root0 := Elkies28.K28R020.datum088.root
  root1 := Elkies28.K28R020.datum089.root
  root2 := Elkies28.K28R020.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4103, by decide⟩ ⟨4104, by decide⟩ ⟨4105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134314) = [(4103, 2), (4104, 2), (4105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum088 (mem020 Elkies28.K28R020.datum088 hm0) ⟨4103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum089 (mem020 Elkies28.K28R020.datum089 hm1) ⟨4104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum090 (mem020 Elkies28.K28R020.datum090 hm2) ⟨4105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134314

namespace Row134315
local instance : Fact (Nat.Prime 39883) := ⟨Elkies28.K28R020.datum092.prime⟩
noncomputable def split : SplitData 39883 where
  t0 := Elkies28.K28R020.datum092.translatedRoot
  t1 := Elkies28.K28R020.datum093.translatedRoot
  t2 := Elkies28.K28R020.datum094.translatedRoot
  exponent := Elkies28.K28R020.datum092.exponent
  root0 := Elkies28.K28R020.datum092.root
  root1 := Elkies28.K28R020.datum093.root
  root2 := Elkies28.K28R020.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4107, by decide⟩ ⟨4108, by decide⟩ ⟨4109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134315) = [(4107, 2), (4108, 2), (4109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum092 (mem020 Elkies28.K28R020.datum092 hm0) ⟨4107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum093 (mem020 Elkies28.K28R020.datum093 hm1) ⟨4108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum094 (mem020 Elkies28.K28R020.datum094 hm2) ⟨4109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134315

namespace Row134316
local instance : Fact (Nat.Prime 39887) := ⟨Elkies28.K28R020.datum095.prime⟩
noncomputable def split : SplitData 39887 where
  t0 := Elkies28.K28R020.datum095.translatedRoot
  t1 := Elkies28.K28R020.datum096.translatedRoot
  t2 := Elkies28.K28R020.datum097.translatedRoot
  exponent := Elkies28.K28R020.datum095.exponent
  root0 := Elkies28.K28R020.datum095.root
  root1 := Elkies28.K28R020.datum096.root
  root2 := Elkies28.K28R020.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4110, by decide⟩ ⟨4111, by decide⟩ ⟨4112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134316) = [(4110, 2), (4111, 2), (4112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum095 (mem020 Elkies28.K28R020.datum095 hm0) ⟨4110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum096 (mem020 Elkies28.K28R020.datum096 hm1) ⟨4111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum097 (mem020 Elkies28.K28R020.datum097 hm2) ⟨4112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134316

namespace Row134317
local instance : Fact (Nat.Prime 39929) := ⟨Elkies28.K28R020.datum098.prime⟩
noncomputable def split : SplitData 39929 where
  t0 := Elkies28.K28R020.datum098.translatedRoot
  t1 := Elkies28.K28R020.datum099.translatedRoot
  t2 := Elkies28.K28R020.datum100.translatedRoot
  exponent := Elkies28.K28R020.datum098.exponent
  root0 := Elkies28.K28R020.datum098.root
  root1 := Elkies28.K28R020.datum099.root
  root2 := Elkies28.K28R020.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4113, by decide⟩ ⟨4114, by decide⟩ ⟨4115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134317) = [(4113, 2), (4114, 2), (4115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum098 (mem020 Elkies28.K28R020.datum098 hm0) ⟨4113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum099 (mem020 Elkies28.K28R020.datum099 hm1) ⟨4114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum100 (mem020 Elkies28.K28R020.datum100 hm2) ⟨4115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134317

namespace Row134318
local instance : Fact (Nat.Prime 39937) := ⟨Elkies28.K28R020.datum101.prime⟩
noncomputable def split : SplitData 39937 where
  t0 := Elkies28.K28R020.datum101.translatedRoot
  t1 := Elkies28.K28R020.datum102.translatedRoot
  t2 := Elkies28.K28R020.datum103.translatedRoot
  exponent := Elkies28.K28R020.datum101.exponent
  root0 := Elkies28.K28R020.datum101.root
  root1 := Elkies28.K28R020.datum102.root
  root2 := Elkies28.K28R020.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4116, by decide⟩ ⟨4117, by decide⟩ ⟨4118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134318) = [(4116, 2), (4117, 2), (4118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum101 (mem020 Elkies28.K28R020.datum101 hm0) ⟨4116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum102 (mem020 Elkies28.K28R020.datum102 hm1) ⟨4117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum103 (mem020 Elkies28.K28R020.datum103 hm2) ⟨4118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134318

namespace Row134319
local instance : Fact (Nat.Prime 39953) := ⟨Elkies28.K28R020.datum104.prime⟩
noncomputable def split : SplitData 39953 where
  t0 := Elkies28.K28R020.datum104.translatedRoot
  t1 := Elkies28.K28R020.datum105.translatedRoot
  t2 := Elkies28.K28R020.datum106.translatedRoot
  exponent := Elkies28.K28R020.datum104.exponent
  root0 := Elkies28.K28R020.datum104.root
  root1 := Elkies28.K28R020.datum105.root
  root2 := Elkies28.K28R020.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4119, by decide⟩ ⟨4120, by decide⟩ ⟨4121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134319) = [(4119, 2), (4120, 2), (4121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum104 (mem020 Elkies28.K28R020.datum104 hm0) ⟨4119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum105 (mem020 Elkies28.K28R020.datum105 hm1) ⟨4120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum106 (mem020 Elkies28.K28R020.datum106 hm2) ⟨4121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134319

namespace Row134320
local instance : Fact (Nat.Prime 40009) := ⟨Elkies28.K28R020.datum110.prime⟩
noncomputable def split : SplitData 40009 where
  t0 := Elkies28.K28R020.datum110.translatedRoot
  t1 := Elkies28.K28R020.datum111.translatedRoot
  t2 := Elkies28.K28R020.datum112.translatedRoot
  exponent := Elkies28.K28R020.datum110.exponent
  root0 := Elkies28.K28R020.datum110.root
  root1 := Elkies28.K28R020.datum111.root
  root2 := Elkies28.K28R020.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4125, by decide⟩ ⟨4126, by decide⟩ ⟨4127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134320) = [(4125, 2), (4126, 2), (4127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum110 (mem020 Elkies28.K28R020.datum110 hm0) ⟨4125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum111 (mem020 Elkies28.K28R020.datum111 hm1) ⟨4126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum112 (mem020 Elkies28.K28R020.datum112 hm2) ⟨4127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134320

namespace Row134321
local instance : Fact (Nat.Prime 40013) := ⟨Elkies28.K28R020.datum113.prime⟩
noncomputable def split : SplitData 40013 where
  t0 := Elkies28.K28R020.datum113.translatedRoot
  t1 := Elkies28.K28R020.datum114.translatedRoot
  t2 := Elkies28.K28R020.datum115.translatedRoot
  exponent := Elkies28.K28R020.datum113.exponent
  root0 := Elkies28.K28R020.datum113.root
  root1 := Elkies28.K28R020.datum114.root
  root2 := Elkies28.K28R020.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4128, by decide⟩ ⟨4129, by decide⟩ ⟨4130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134321) = [(4128, 2), (4129, 2), (4130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum113 (mem020 Elkies28.K28R020.datum113 hm0) ⟨4128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum114 (mem020 Elkies28.K28R020.datum114 hm1) ⟨4129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum115 (mem020 Elkies28.K28R020.datum115 hm2) ⟨4130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134321

namespace Row134322
local instance : Fact (Nat.Prime 40037) := ⟨Elkies28.K28R020.datum117.prime⟩
noncomputable def split : SplitData 40037 where
  t0 := Elkies28.K28R020.datum117.translatedRoot
  t1 := Elkies28.K28R020.datum118.translatedRoot
  t2 := Elkies28.K28R020.datum119.translatedRoot
  exponent := Elkies28.K28R020.datum117.exponent
  root0 := Elkies28.K28R020.datum117.root
  root1 := Elkies28.K28R020.datum118.root
  root2 := Elkies28.K28R020.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4132, by decide⟩ ⟨4133, by decide⟩ ⟨4134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134322) = [(4132, 2), (4133, 2), (4134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum117 (mem020 Elkies28.K28R020.datum117 hm0) ⟨4132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum118 (mem020 Elkies28.K28R020.datum118 hm1) ⟨4133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum119 (mem020 Elkies28.K28R020.datum119 hm2) ⟨4134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134322

namespace Row134323
local instance : Fact (Nat.Prime 40039) := ⟨Elkies28.K28R020.datum120.prime⟩
noncomputable def split : SplitData 40039 where
  t0 := Elkies28.K28R020.datum120.translatedRoot
  t1 := Elkies28.K28R020.datum121.translatedRoot
  t2 := Elkies28.K28R020.datum122.translatedRoot
  exponent := Elkies28.K28R020.datum120.exponent
  root0 := Elkies28.K28R020.datum120.root
  root1 := Elkies28.K28R020.datum121.root
  root2 := Elkies28.K28R020.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4135, by decide⟩ ⟨4136, by decide⟩ ⟨4137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134323) = [(4135, 2), (4136, 2), (4137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum120 (mem020 Elkies28.K28R020.datum120 hm0) ⟨4135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum121 (mem020 Elkies28.K28R020.datum121 hm1) ⟨4136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum122 (mem020 Elkies28.K28R020.datum122 hm2) ⟨4137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134323

namespace Row134324
local instance : Fact (Nat.Prime 40153) := ⟨Elkies28.K28R020.datum130.prime⟩
noncomputable def split : SplitData 40153 where
  t0 := Elkies28.K28R020.datum130.translatedRoot
  t1 := Elkies28.K28R020.datum131.translatedRoot
  t2 := Elkies28.K28R020.datum132.translatedRoot
  exponent := Elkies28.K28R020.datum130.exponent
  root0 := Elkies28.K28R020.datum130.root
  root1 := Elkies28.K28R020.datum131.root
  root2 := Elkies28.K28R020.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4145, by decide⟩ ⟨4146, by decide⟩ ⟨4147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134324) = [(4145, 2), (4146, 2), (4147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum130 (mem020 Elkies28.K28R020.datum130 hm0) ⟨4145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum131 (mem020 Elkies28.K28R020.datum131 hm1) ⟨4146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum132 (mem020 Elkies28.K28R020.datum132 hm2) ⟨4147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134324

namespace Row134325
local instance : Fact (Nat.Prime 40169) := ⟨Elkies28.K28R020.datum134.prime⟩
noncomputable def split : SplitData 40169 where
  t0 := Elkies28.K28R020.datum134.translatedRoot
  t1 := Elkies28.K28R020.datum135.translatedRoot
  t2 := Elkies28.K28R020.datum136.translatedRoot
  exponent := Elkies28.K28R020.datum134.exponent
  root0 := Elkies28.K28R020.datum134.root
  root1 := Elkies28.K28R020.datum135.root
  root2 := Elkies28.K28R020.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4149, by decide⟩ ⟨4150, by decide⟩ ⟨4151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134325) = [(4149, 2), (4150, 2), (4151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum134 (mem020 Elkies28.K28R020.datum134 hm0) ⟨4149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum135 (mem020 Elkies28.K28R020.datum135 hm1) ⟨4150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum136 (mem020 Elkies28.K28R020.datum136 hm2) ⟨4151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134325

namespace Row134326
local instance : Fact (Nat.Prime 40189) := ⟨Elkies28.K28R020.datum138.prime⟩
noncomputable def split : SplitData 40189 where
  t0 := Elkies28.K28R020.datum138.translatedRoot
  t1 := Elkies28.K28R020.datum139.translatedRoot
  t2 := Elkies28.K28R020.datum140.translatedRoot
  exponent := Elkies28.K28R020.datum138.exponent
  root0 := Elkies28.K28R020.datum138.root
  root1 := Elkies28.K28R020.datum139.root
  root2 := Elkies28.K28R020.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4153, by decide⟩ ⟨4154, by decide⟩ ⟨4155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134326) = [(4153, 2), (4154, 2), (4155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum138 (mem020 Elkies28.K28R020.datum138 hm0) ⟨4153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum139 (mem020 Elkies28.K28R020.datum139 hm1) ⟨4154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum140 (mem020 Elkies28.K28R020.datum140 hm2) ⟨4155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134326

namespace Row134327
local instance : Fact (Nat.Prime 40289) := ⟨Elkies28.K28R020.datum143.prime⟩
noncomputable def split : SplitData 40289 where
  t0 := Elkies28.K28R020.datum143.translatedRoot
  t1 := Elkies28.K28R020.datum144.translatedRoot
  t2 := Elkies28.K28R020.datum145.translatedRoot
  exponent := Elkies28.K28R020.datum143.exponent
  root0 := Elkies28.K28R020.datum143.root
  root1 := Elkies28.K28R020.datum144.root
  root2 := Elkies28.K28R020.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4158, by decide⟩ ⟨4159, by decide⟩ ⟨4160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134327) = [(4158, 2), (4159, 2), (4160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum143 (mem020 Elkies28.K28R020.datum143 hm0) ⟨4158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum144 (mem020 Elkies28.K28R020.datum144 hm1) ⟨4159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum145 (mem020 Elkies28.K28R020.datum145 hm2) ⟨4160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134327

namespace Row134328
local instance : Fact (Nat.Prime 40351) := ⟨Elkies28.K28R020.datum147.prime⟩
noncomputable def split : SplitData 40351 where
  t0 := Elkies28.K28R020.datum147.translatedRoot
  t1 := Elkies28.K28R020.datum148.translatedRoot
  t2 := Elkies28.K28R020.datum149.translatedRoot
  exponent := Elkies28.K28R020.datum147.exponent
  root0 := Elkies28.K28R020.datum147.root
  root1 := Elkies28.K28R020.datum148.root
  root2 := Elkies28.K28R020.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4162, by decide⟩ ⟨4163, by decide⟩ ⟨4164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134328) = [(4162, 2), (4163, 2), (4164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum147 (mem020 Elkies28.K28R020.datum147 hm0) ⟨4162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum148 (mem020 Elkies28.K28R020.datum148 hm1) ⟨4163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum149 (mem020 Elkies28.K28R020.datum149 hm2) ⟨4164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134328

namespace Row134329
local instance : Fact (Nat.Prime 40483) := ⟨Elkies28.K28R020.datum156.prime⟩
noncomputable def split : SplitData 40483 where
  t0 := Elkies28.K28R020.datum156.translatedRoot
  t1 := Elkies28.K28R020.datum157.translatedRoot
  t2 := Elkies28.K28R020.datum158.translatedRoot
  exponent := Elkies28.K28R020.datum156.exponent
  root0 := Elkies28.K28R020.datum156.root
  root1 := Elkies28.K28R020.datum157.root
  root2 := Elkies28.K28R020.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4171, by decide⟩ ⟨4172, by decide⟩ ⟨4173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134329) = [(4171, 2), (4172, 2), (4173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum156 (mem020 Elkies28.K28R020.datum156 hm0) ⟨4171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum157 (mem020 Elkies28.K28R020.datum157 hm1) ⟨4172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum158 (mem020 Elkies28.K28R020.datum158 hm2) ⟨4173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134329

namespace Row134330
local instance : Fact (Nat.Prime 40559) := ⟨Elkies28.K28R020.datum166.prime⟩
noncomputable def split : SplitData 40559 where
  t0 := Elkies28.K28R020.datum166.translatedRoot
  t1 := Elkies28.K28R020.datum167.translatedRoot
  t2 := Elkies28.K28R020.datum168.translatedRoot
  exponent := Elkies28.K28R020.datum166.exponent
  root0 := Elkies28.K28R020.datum166.root
  root1 := Elkies28.K28R020.datum167.root
  root2 := Elkies28.K28R020.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4181, by decide⟩ ⟨4182, by decide⟩ ⟨4183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134330) = [(4181, 2), (4182, 2), (4183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum166 (mem020 Elkies28.K28R020.datum166 hm0) ⟨4181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum167 (mem020 Elkies28.K28R020.datum167 hm1) ⟨4182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum168 (mem020 Elkies28.K28R020.datum168 hm2) ⟨4183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134330

namespace Row134331
local instance : Fact (Nat.Prime 40577) := ⟨Elkies28.K28R020.datum169.prime⟩
noncomputable def split : SplitData 40577 where
  t0 := Elkies28.K28R020.datum169.translatedRoot
  t1 := Elkies28.K28R020.datum170.translatedRoot
  t2 := Elkies28.K28R020.datum171.translatedRoot
  exponent := Elkies28.K28R020.datum169.exponent
  root0 := Elkies28.K28R020.datum169.root
  root1 := Elkies28.K28R020.datum170.root
  root2 := Elkies28.K28R020.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4184, by decide⟩ ⟨4185, by decide⟩ ⟨4186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134331) = [(4184, 2), (4185, 2), (4186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum169 (mem020 Elkies28.K28R020.datum169 hm0) ⟨4184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum170 (mem020 Elkies28.K28R020.datum170 hm1) ⟨4185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum171 (mem020 Elkies28.K28R020.datum171 hm2) ⟨4186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134331

namespace Row134332
local instance : Fact (Nat.Prime 40591) := ⟨Elkies28.K28R020.datum173.prime⟩
noncomputable def split : SplitData 40591 where
  t0 := Elkies28.K28R020.datum173.translatedRoot
  t1 := Elkies28.K28R020.datum174.translatedRoot
  t2 := Elkies28.K28R020.datum175.translatedRoot
  exponent := Elkies28.K28R020.datum173.exponent
  root0 := Elkies28.K28R020.datum173.root
  root1 := Elkies28.K28R020.datum174.root
  root2 := Elkies28.K28R020.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4188, by decide⟩ ⟨4189, by decide⟩ ⟨4190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134332) = [(4188, 2), (4189, 2), (4190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum173 (mem020 Elkies28.K28R020.datum173 hm0) ⟨4188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum174 (mem020 Elkies28.K28R020.datum174 hm1) ⟨4189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum175 (mem020 Elkies28.K28R020.datum175 hm2) ⟨4190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134332

namespace Row134333
local instance : Fact (Nat.Prime 40609) := ⟨Elkies28.K28R020.datum177.prime⟩
noncomputable def split : SplitData 40609 where
  t0 := Elkies28.K28R020.datum177.translatedRoot
  t1 := Elkies28.K28R020.datum178.translatedRoot
  t2 := Elkies28.K28R020.datum179.translatedRoot
  exponent := Elkies28.K28R020.datum177.exponent
  root0 := Elkies28.K28R020.datum177.root
  root1 := Elkies28.K28R020.datum178.root
  root2 := Elkies28.K28R020.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4192, by decide⟩ ⟨4193, by decide⟩ ⟨4194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134333) = [(4192, 2), (4193, 2), (4194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum177 (mem020 Elkies28.K28R020.datum177 hm0) ⟨4192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum178 (mem020 Elkies28.K28R020.datum178 hm1) ⟨4193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum179 (mem020 Elkies28.K28R020.datum179 hm2) ⟨4194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134333

namespace Row134334
local instance : Fact (Nat.Prime 40627) := ⟨Elkies28.K28R020.datum180.prime⟩
noncomputable def split : SplitData 40627 where
  t0 := Elkies28.K28R020.datum180.translatedRoot
  t1 := Elkies28.K28R020.datum181.translatedRoot
  t2 := Elkies28.K28R020.datum182.translatedRoot
  exponent := Elkies28.K28R020.datum180.exponent
  root0 := Elkies28.K28R020.datum180.root
  root1 := Elkies28.K28R020.datum181.root
  root2 := Elkies28.K28R020.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4195, by decide⟩ ⟨4196, by decide⟩ ⟨4197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134334) = [(4195, 2), (4196, 2), (4197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum180 (mem020 Elkies28.K28R020.datum180 hm0) ⟨4195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum181 (mem020 Elkies28.K28R020.datum181 hm1) ⟨4196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum182 (mem020 Elkies28.K28R020.datum182 hm2) ⟨4197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134334

namespace Row134335
local instance : Fact (Nat.Prime 40639) := ⟨Elkies28.K28R020.datum184.prime⟩
noncomputable def split : SplitData 40639 where
  t0 := Elkies28.K28R020.datum184.translatedRoot
  t1 := Elkies28.K28R020.datum185.translatedRoot
  t2 := Elkies28.K28R020.datum186.translatedRoot
  exponent := Elkies28.K28R020.datum184.exponent
  root0 := Elkies28.K28R020.datum184.root
  root1 := Elkies28.K28R020.datum185.root
  root2 := Elkies28.K28R020.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4199, by decide⟩ ⟨4200, by decide⟩ ⟨4201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134335) = [(4199, 2), (4200, 2), (4201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ Elkies28.K28C020.rawData := by simp [Elkies28.K28C020.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum184 (mem020 Elkies28.K28R020.datum184 hm0) ⟨4199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum185 (mem021 Elkies28.K28R020.datum185 hm1) ⟨4200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum186 (mem021 Elkies28.K28R020.datum186 hm2) ⟨4201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134335

namespace Row134336
local instance : Fact (Nat.Prime 40699) := ⟨Elkies28.K28R020.datum189.prime⟩
noncomputable def split : SplitData 40699 where
  t0 := Elkies28.K28R020.datum189.translatedRoot
  t1 := Elkies28.K28R020.datum190.translatedRoot
  t2 := Elkies28.K28R020.datum191.translatedRoot
  exponent := Elkies28.K28R020.datum189.exponent
  root0 := Elkies28.K28R020.datum189.root
  root1 := Elkies28.K28R020.datum190.root
  root2 := Elkies28.K28R020.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4204, by decide⟩ ⟨4205, by decide⟩ ⟨4206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134336) = [(4204, 2), (4205, 2), (4206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum189 (mem021 Elkies28.K28R020.datum189 hm0) ⟨4204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum190 (mem021 Elkies28.K28R020.datum190 hm1) ⟨4205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum191 (mem021 Elkies28.K28R020.datum191 hm2) ⟨4206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134336

namespace Row134337
local instance : Fact (Nat.Prime 40853) := ⟨Elkies28.K28R020.datum195.prime⟩
noncomputable def split : SplitData 40853 where
  t0 := Elkies28.K28R020.datum195.translatedRoot
  t1 := Elkies28.K28R020.datum196.translatedRoot
  t2 := Elkies28.K28R020.datum197.translatedRoot
  exponent := Elkies28.K28R020.datum195.exponent
  root0 := Elkies28.K28R020.datum195.root
  root1 := Elkies28.K28R020.datum196.root
  root2 := Elkies28.K28R020.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4210, by decide⟩ ⟨4211, by decide⟩ ⟨4212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134337) = [(4210, 2), (4211, 2), (4212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R020.datum195 (mem021 Elkies28.K28R020.datum195 hm0) ⟨4210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum196 (mem021 Elkies28.K28R020.datum196 hm1) ⟨4211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R020.datum197 (mem021 Elkies28.K28R020.datum197 hm2) ⟨4212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134337

namespace Row134338
local instance : Fact (Nat.Prime 40933) := ⟨Elkies28.K28R021.datum002.prime⟩
noncomputable def split : SplitData 40933 where
  t0 := Elkies28.K28R021.datum002.translatedRoot
  t1 := Elkies28.K28R021.datum003.translatedRoot
  t2 := Elkies28.K28R021.datum004.translatedRoot
  exponent := Elkies28.K28R021.datum002.exponent
  root0 := Elkies28.K28R021.datum002.root
  root1 := Elkies28.K28R021.datum003.root
  root2 := Elkies28.K28R021.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4217, by decide⟩ ⟨4218, by decide⟩ ⟨4219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134338) = [(4217, 2), (4218, 2), (4219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum002 (mem021 Elkies28.K28R021.datum002 hm0) ⟨4217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum003 (mem021 Elkies28.K28R021.datum003 hm1) ⟨4218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum004 (mem021 Elkies28.K28R021.datum004 hm2) ⟨4219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134338

namespace Row134339
local instance : Fact (Nat.Prime 40961) := ⟨Elkies28.K28R021.datum006.prime⟩
noncomputable def split : SplitData 40961 where
  t0 := Elkies28.K28R021.datum006.translatedRoot
  t1 := Elkies28.K28R021.datum007.translatedRoot
  t2 := Elkies28.K28R021.datum008.translatedRoot
  exponent := Elkies28.K28R021.datum006.exponent
  root0 := Elkies28.K28R021.datum006.root
  root1 := Elkies28.K28R021.datum007.root
  root2 := Elkies28.K28R021.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4221, by decide⟩ ⟨4222, by decide⟩ ⟨4223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134339) = [(4221, 2), (4222, 2), (4223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum006 (mem021 Elkies28.K28R021.datum006 hm0) ⟨4221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum007 (mem021 Elkies28.K28R021.datum007 hm1) ⟨4222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum008 (mem021 Elkies28.K28R021.datum008 hm2) ⟨4223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134339

namespace Row134340
local instance : Fact (Nat.Prime 40973) := ⟨Elkies28.K28R021.datum009.prime⟩
noncomputable def split : SplitData 40973 where
  t0 := Elkies28.K28R021.datum009.translatedRoot
  t1 := Elkies28.K28R021.datum010.translatedRoot
  t2 := Elkies28.K28R021.datum011.translatedRoot
  exponent := Elkies28.K28R021.datum009.exponent
  root0 := Elkies28.K28R021.datum009.root
  root1 := Elkies28.K28R021.datum010.root
  root2 := Elkies28.K28R021.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4224, by decide⟩ ⟨4225, by decide⟩ ⟨4226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134340) = [(4224, 2), (4225, 2), (4226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum009 (mem021 Elkies28.K28R021.datum009 hm0) ⟨4224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum010 (mem021 Elkies28.K28R021.datum010 hm1) ⟨4225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum011 (mem021 Elkies28.K28R021.datum011 hm2) ⟨4226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134340

namespace Row134341
local instance : Fact (Nat.Prime 41039) := ⟨Elkies28.K28R021.datum014.prime⟩
noncomputable def split : SplitData 41039 where
  t0 := Elkies28.K28R021.datum014.translatedRoot
  t1 := Elkies28.K28R021.datum015.translatedRoot
  t2 := Elkies28.K28R021.datum016.translatedRoot
  exponent := Elkies28.K28R021.datum014.exponent
  root0 := Elkies28.K28R021.datum014.root
  root1 := Elkies28.K28R021.datum015.root
  root2 := Elkies28.K28R021.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4229, by decide⟩ ⟨4230, by decide⟩ ⟨4231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134341) = [(4229, 2), (4230, 2), (4231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum014 (mem021 Elkies28.K28R021.datum014 hm0) ⟨4229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum015 (mem021 Elkies28.K28R021.datum015 hm1) ⟨4230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum016 (mem021 Elkies28.K28R021.datum016 hm2) ⟨4231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134341

namespace Row134342
local instance : Fact (Nat.Prime 41077) := ⟨Elkies28.K28R021.datum020.prime⟩
noncomputable def split : SplitData 41077 where
  t0 := Elkies28.K28R021.datum020.translatedRoot
  t1 := Elkies28.K28R021.datum021.translatedRoot
  t2 := Elkies28.K28R021.datum022.translatedRoot
  exponent := Elkies28.K28R021.datum020.exponent
  root0 := Elkies28.K28R021.datum020.root
  root1 := Elkies28.K28R021.datum021.root
  root2 := Elkies28.K28R021.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4235, by decide⟩ ⟨4236, by decide⟩ ⟨4237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134342) = [(4235, 2), (4236, 2), (4237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum020 (mem021 Elkies28.K28R021.datum020 hm0) ⟨4235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum021 (mem021 Elkies28.K28R021.datum021 hm1) ⟨4236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum022 (mem021 Elkies28.K28R021.datum022 hm2) ⟨4237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134342

namespace Row134343
local instance : Fact (Nat.Prime 41141) := ⟨Elkies28.K28R021.datum026.prime⟩
noncomputable def split : SplitData 41141 where
  t0 := Elkies28.K28R021.datum026.translatedRoot
  t1 := Elkies28.K28R021.datum027.translatedRoot
  t2 := Elkies28.K28R021.datum028.translatedRoot
  exponent := Elkies28.K28R021.datum026.exponent
  root0 := Elkies28.K28R021.datum026.root
  root1 := Elkies28.K28R021.datum027.root
  root2 := Elkies28.K28R021.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4241, by decide⟩ ⟨4242, by decide⟩ ⟨4243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134343) = [(4241, 2), (4242, 2), (4243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum026 (mem021 Elkies28.K28R021.datum026 hm0) ⟨4241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum027 (mem021 Elkies28.K28R021.datum027 hm1) ⟨4242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum028 (mem021 Elkies28.K28R021.datum028 hm2) ⟨4243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134343

namespace Row134344
local instance : Fact (Nat.Prime 41143) := ⟨Elkies28.K28R021.datum029.prime⟩
noncomputable def split : SplitData 41143 where
  t0 := Elkies28.K28R021.datum029.translatedRoot
  t1 := Elkies28.K28R021.datum030.translatedRoot
  t2 := Elkies28.K28R021.datum031.translatedRoot
  exponent := Elkies28.K28R021.datum029.exponent
  root0 := Elkies28.K28R021.datum029.root
  root1 := Elkies28.K28R021.datum030.root
  root2 := Elkies28.K28R021.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4244, by decide⟩ ⟨4245, by decide⟩ ⟨4246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134344) = [(4244, 2), (4245, 2), (4246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum029 (mem021 Elkies28.K28R021.datum029 hm0) ⟨4244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum030 (mem021 Elkies28.K28R021.datum030 hm1) ⟨4245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum031 (mem021 Elkies28.K28R021.datum031 hm2) ⟨4246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134344

def part000 : List (Fin 149155) := [rowFin 134245, rowFin 134246, rowFin 134247, rowFin 134248, rowFin 134249, rowFin 134250, rowFin 134251, rowFin 134252, rowFin 134253, rowFin 134254]

def part001 : List (Fin 149155) := [rowFin 134255, rowFin 134256, rowFin 134257, rowFin 134258, rowFin 134259, rowFin 134260, rowFin 134261, rowFin 134262, rowFin 134263, rowFin 134264]

def part002 : List (Fin 149155) := [rowFin 134265, rowFin 134266, rowFin 134267, rowFin 134268, rowFin 134269, rowFin 134270, rowFin 134271, rowFin 134272, rowFin 134273, rowFin 134274]

def part003 : List (Fin 149155) := [rowFin 134275, rowFin 134276, rowFin 134277, rowFin 134278, rowFin 134279, rowFin 134280, rowFin 134281, rowFin 134282, rowFin 134283, rowFin 134284]

def part004 : List (Fin 149155) := [rowFin 134285, rowFin 134286, rowFin 134287, rowFin 134288, rowFin 134289, rowFin 134290, rowFin 134291, rowFin 134292, rowFin 134293, rowFin 134294]

def part005 : List (Fin 149155) := [rowFin 134295, rowFin 134296, rowFin 134297, rowFin 134298, rowFin 134299, rowFin 134300, rowFin 134301, rowFin 134302, rowFin 134303, rowFin 134304]

def part006 : List (Fin 149155) := [rowFin 134305, rowFin 134306, rowFin 134307, rowFin 134308, rowFin 134309, rowFin 134310, rowFin 134311, rowFin 134312, rowFin 134313, rowFin 134314]

def part007 : List (Fin 149155) := [rowFin 134315, rowFin 134316, rowFin 134317, rowFin 134318, rowFin 134319, rowFin 134320, rowFin 134321, rowFin 134322, rowFin 134323, rowFin 134324]

def part008 : List (Fin 149155) := [rowFin 134325, rowFin 134326, rowFin 134327, rowFin 134328, rowFin 134329, rowFin 134330, rowFin 134331, rowFin 134332, rowFin 134333, rowFin 134334]

def part009 : List (Fin 149155) := [rowFin 134335, rowFin 134336, rowFin 134337, rowFin 134338, rowFin 134339, rowFin 134340, rowFin 134341, rowFin 134342, rowFin 134343, rowFin 134344]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134245.done (And.intro Row134246.done (And.intro Row134247.done (And.intro Row134248.done (And.intro Row134249.done (And.intro Row134250.done (And.intro Row134251.done (And.intro Row134252.done (And.intro Row134253.done (Row134254.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134255.done (And.intro Row134256.done (And.intro Row134257.done (And.intro Row134258.done (And.intro Row134259.done (And.intro Row134260.done (And.intro Row134261.done (And.intro Row134262.done (And.intro Row134263.done (Row134264.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134265.done (And.intro Row134266.done (And.intro Row134267.done (And.intro Row134268.done (And.intro Row134269.done (And.intro Row134270.done (And.intro Row134271.done (And.intro Row134272.done (And.intro Row134273.done (Row134274.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134275.done (And.intro Row134276.done (And.intro Row134277.done (And.intro Row134278.done (And.intro Row134279.done (And.intro Row134280.done (And.intro Row134281.done (And.intro Row134282.done (And.intro Row134283.done (Row134284.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134285.done (And.intro Row134286.done (And.intro Row134287.done (And.intro Row134288.done (And.intro Row134289.done (And.intro Row134290.done (And.intro Row134291.done (And.intro Row134292.done (And.intro Row134293.done (Row134294.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134295.done (And.intro Row134296.done (And.intro Row134297.done (And.intro Row134298.done (And.intro Row134299.done (And.intro Row134300.done (And.intro Row134301.done (And.intro Row134302.done (And.intro Row134303.done (Row134304.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134305.done (And.intro Row134306.done (And.intro Row134307.done (And.intro Row134308.done (And.intro Row134309.done (And.intro Row134310.done (And.intro Row134311.done (And.intro Row134312.done (And.intro Row134313.done (Row134314.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134315.done (And.intro Row134316.done (And.intro Row134317.done (And.intro Row134318.done (And.intro Row134319.done (And.intro Row134320.done (And.intro Row134321.done (And.intro Row134322.done (And.intro Row134323.done (Row134324.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134325.done (And.intro Row134326.done (And.intro Row134327.done (And.intro Row134328.done (And.intro Row134329.done (And.intro Row134330.done (And.intro Row134331.done (And.intro Row134332.done (And.intro Row134333.done (Row134334.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134335.done (And.intro Row134336.done (And.intro Row134337.done (And.intro Row134338.done (And.intro Row134339.done (And.intro Row134340.done (And.intro Row134341.done (And.intro Row134342.done (And.intro Row134343.done (Row134344.done)))))))))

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
end Elkies28.ScalarShards.G006
