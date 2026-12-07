import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R015
import roots.K28R016
import roots.K28R017
import roots.K28R018

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G005
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem015 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C015.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))))

private lemma mem016 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C016.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

private lemma mem017 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C017.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem018 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C018.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

namespace Row134145
local instance : Fact (Nat.Prime 28591) := ⟨Elkies28.K28R015.datum057.prime⟩
noncomputable def split : SplitData 28591 where
  t0 := Elkies28.K28R015.datum057.translatedRoot
  t1 := Elkies28.K28R015.datum058.translatedRoot
  t2 := Elkies28.K28R015.datum059.translatedRoot
  exponent := Elkies28.K28R015.datum057.exponent
  root0 := Elkies28.K28R015.datum057.root
  root1 := Elkies28.K28R015.datum058.root
  root2 := Elkies28.K28R015.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3072, by decide⟩ ⟨3073, by decide⟩ ⟨3074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134145) = [(3072, 2), (3073, 2), (3074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum057 (mem015 Elkies28.K28R015.datum057 hm0) ⟨3072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum058 (mem015 Elkies28.K28R015.datum058 hm1) ⟨3073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum059 (mem015 Elkies28.K28R015.datum059 hm2) ⟨3074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134145

namespace Row134146
local instance : Fact (Nat.Prime 28619) := ⟨Elkies28.K28R015.datum062.prime⟩
noncomputable def split : SplitData 28619 where
  t0 := Elkies28.K28R015.datum062.translatedRoot
  t1 := Elkies28.K28R015.datum063.translatedRoot
  t2 := Elkies28.K28R015.datum064.translatedRoot
  exponent := Elkies28.K28R015.datum062.exponent
  root0 := Elkies28.K28R015.datum062.root
  root1 := Elkies28.K28R015.datum063.root
  root2 := Elkies28.K28R015.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3077, by decide⟩ ⟨3078, by decide⟩ ⟨3079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134146) = [(3077, 2), (3078, 2), (3079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum062 (mem015 Elkies28.K28R015.datum062 hm0) ⟨3077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum063 (mem015 Elkies28.K28R015.datum063 hm1) ⟨3078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum064 (mem015 Elkies28.K28R015.datum064 hm2) ⟨3079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134146

namespace Row134147
local instance : Fact (Nat.Prime 28859) := ⟨Elkies28.K28R015.datum081.prime⟩
noncomputable def split : SplitData 28859 where
  t0 := Elkies28.K28R015.datum081.translatedRoot
  t1 := Elkies28.K28R015.datum082.translatedRoot
  t2 := Elkies28.K28R015.datum083.translatedRoot
  exponent := Elkies28.K28R015.datum081.exponent
  root0 := Elkies28.K28R015.datum081.root
  root1 := Elkies28.K28R015.datum082.root
  root2 := Elkies28.K28R015.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3096, by decide⟩ ⟨3097, by decide⟩ ⟨3098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134147) = [(3096, 2), (3097, 2), (3098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum081 (mem015 Elkies28.K28R015.datum081 hm0) ⟨3096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum082 (mem015 Elkies28.K28R015.datum082 hm1) ⟨3097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum083 (mem015 Elkies28.K28R015.datum083 hm2) ⟨3098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134147

namespace Row134148
local instance : Fact (Nat.Prime 28871) := ⟨Elkies28.K28R015.datum085.prime⟩
noncomputable def split : SplitData 28871 where
  t0 := Elkies28.K28R015.datum085.translatedRoot
  t1 := Elkies28.K28R015.datum086.translatedRoot
  t2 := Elkies28.K28R015.datum087.translatedRoot
  exponent := Elkies28.K28R015.datum085.exponent
  root0 := Elkies28.K28R015.datum085.root
  root1 := Elkies28.K28R015.datum086.root
  root2 := Elkies28.K28R015.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3100, by decide⟩ ⟨3101, by decide⟩ ⟨3102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134148) = [(3100, 2), (3101, 2), (3102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum085 (mem015 Elkies28.K28R015.datum085 hm0) ⟨3100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum086 (mem015 Elkies28.K28R015.datum086 hm1) ⟨3101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum087 (mem015 Elkies28.K28R015.datum087 hm2) ⟨3102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134148

namespace Row134149
local instance : Fact (Nat.Prime 28879) := ⟨Elkies28.K28R015.datum088.prime⟩
noncomputable def split : SplitData 28879 where
  t0 := Elkies28.K28R015.datum088.translatedRoot
  t1 := Elkies28.K28R015.datum089.translatedRoot
  t2 := Elkies28.K28R015.datum090.translatedRoot
  exponent := Elkies28.K28R015.datum088.exponent
  root0 := Elkies28.K28R015.datum088.root
  root1 := Elkies28.K28R015.datum089.root
  root2 := Elkies28.K28R015.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3103, by decide⟩ ⟨3104, by decide⟩ ⟨3105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134149) = [(3103, 2), (3104, 2), (3105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum088 (mem015 Elkies28.K28R015.datum088 hm0) ⟨3103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum089 (mem015 Elkies28.K28R015.datum089 hm1) ⟨3104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum090 (mem015 Elkies28.K28R015.datum090 hm2) ⟨3105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134149

namespace Row134150
local instance : Fact (Nat.Prime 29009) := ⟨Elkies28.K28R015.datum096.prime⟩
noncomputable def split : SplitData 29009 where
  t0 := Elkies28.K28R015.datum096.translatedRoot
  t1 := Elkies28.K28R015.datum097.translatedRoot
  t2 := Elkies28.K28R015.datum098.translatedRoot
  exponent := Elkies28.K28R015.datum096.exponent
  root0 := Elkies28.K28R015.datum096.root
  root1 := Elkies28.K28R015.datum097.root
  root2 := Elkies28.K28R015.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3111, by decide⟩ ⟨3112, by decide⟩ ⟨3113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134150) = [(3111, 2), (3112, 2), (3113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum096 (mem015 Elkies28.K28R015.datum096 hm0) ⟨3111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum097 (mem015 Elkies28.K28R015.datum097 hm1) ⟨3112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum098 (mem015 Elkies28.K28R015.datum098 hm2) ⟨3113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134150

namespace Row134151
local instance : Fact (Nat.Prime 29023) := ⟨Elkies28.K28R015.datum099.prime⟩
noncomputable def split : SplitData 29023 where
  t0 := Elkies28.K28R015.datum099.translatedRoot
  t1 := Elkies28.K28R015.datum100.translatedRoot
  t2 := Elkies28.K28R015.datum101.translatedRoot
  exponent := Elkies28.K28R015.datum099.exponent
  root0 := Elkies28.K28R015.datum099.root
  root1 := Elkies28.K28R015.datum100.root
  root2 := Elkies28.K28R015.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3114, by decide⟩ ⟨3115, by decide⟩ ⟨3116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134151) = [(3114, 2), (3115, 2), (3116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum099 (mem015 Elkies28.K28R015.datum099 hm0) ⟨3114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum100 (mem015 Elkies28.K28R015.datum100 hm1) ⟨3115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum101 (mem015 Elkies28.K28R015.datum101 hm2) ⟨3116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134151

namespace Row134152
local instance : Fact (Nat.Prime 29137) := ⟨Elkies28.K28R015.datum108.prime⟩
noncomputable def split : SplitData 29137 where
  t0 := Elkies28.K28R015.datum108.translatedRoot
  t1 := Elkies28.K28R015.datum109.translatedRoot
  t2 := Elkies28.K28R015.datum110.translatedRoot
  exponent := Elkies28.K28R015.datum108.exponent
  root0 := Elkies28.K28R015.datum108.root
  root1 := Elkies28.K28R015.datum109.root
  root2 := Elkies28.K28R015.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3123, by decide⟩ ⟨3124, by decide⟩ ⟨3125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134152) = [(3123, 2), (3124, 2), (3125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum108 (mem015 Elkies28.K28R015.datum108 hm0) ⟨3123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum109 (mem015 Elkies28.K28R015.datum109 hm1) ⟨3124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum110 (mem015 Elkies28.K28R015.datum110 hm2) ⟨3125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134152

namespace Row134153
local instance : Fact (Nat.Prime 29153) := ⟨Elkies28.K28R015.datum112.prime⟩
noncomputable def split : SplitData 29153 where
  t0 := Elkies28.K28R015.datum112.translatedRoot
  t1 := Elkies28.K28R015.datum113.translatedRoot
  t2 := Elkies28.K28R015.datum114.translatedRoot
  exponent := Elkies28.K28R015.datum112.exponent
  root0 := Elkies28.K28R015.datum112.root
  root1 := Elkies28.K28R015.datum113.root
  root2 := Elkies28.K28R015.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3127, by decide⟩ ⟨3128, by decide⟩ ⟨3129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134153) = [(3127, 2), (3128, 2), (3129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum112 (mem015 Elkies28.K28R015.datum112 hm0) ⟨3127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum113 (mem015 Elkies28.K28R015.datum113 hm1) ⟨3128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum114 (mem015 Elkies28.K28R015.datum114 hm2) ⟨3129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134153

namespace Row134154
local instance : Fact (Nat.Prime 29167) := ⟨Elkies28.K28R015.datum115.prime⟩
noncomputable def split : SplitData 29167 where
  t0 := Elkies28.K28R015.datum115.translatedRoot
  t1 := Elkies28.K28R015.datum116.translatedRoot
  t2 := Elkies28.K28R015.datum117.translatedRoot
  exponent := Elkies28.K28R015.datum115.exponent
  root0 := Elkies28.K28R015.datum115.root
  root1 := Elkies28.K28R015.datum116.root
  root2 := Elkies28.K28R015.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3130, by decide⟩ ⟨3131, by decide⟩ ⟨3132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134154) = [(3130, 2), (3131, 2), (3132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum115 (mem015 Elkies28.K28R015.datum115 hm0) ⟨3130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum116 (mem015 Elkies28.K28R015.datum116 hm1) ⟨3131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum117 (mem015 Elkies28.K28R015.datum117 hm2) ⟨3132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134154

namespace Row134155
local instance : Fact (Nat.Prime 29287) := ⟨Elkies28.K28R015.datum125.prime⟩
noncomputable def split : SplitData 29287 where
  t0 := Elkies28.K28R015.datum125.translatedRoot
  t1 := Elkies28.K28R015.datum126.translatedRoot
  t2 := Elkies28.K28R015.datum127.translatedRoot
  exponent := Elkies28.K28R015.datum125.exponent
  root0 := Elkies28.K28R015.datum125.root
  root1 := Elkies28.K28R015.datum126.root
  root2 := Elkies28.K28R015.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3140, by decide⟩ ⟨3141, by decide⟩ ⟨3142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134155) = [(3140, 2), (3141, 2), (3142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum125 (mem015 Elkies28.K28R015.datum125 hm0) ⟨3140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum126 (mem015 Elkies28.K28R015.datum126 hm1) ⟨3141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum127 (mem015 Elkies28.K28R015.datum127 hm2) ⟨3142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134155

namespace Row134156
local instance : Fact (Nat.Prime 29303) := ⟨Elkies28.K28R015.datum129.prime⟩
noncomputable def split : SplitData 29303 where
  t0 := Elkies28.K28R015.datum129.translatedRoot
  t1 := Elkies28.K28R015.datum130.translatedRoot
  t2 := Elkies28.K28R015.datum131.translatedRoot
  exponent := Elkies28.K28R015.datum129.exponent
  root0 := Elkies28.K28R015.datum129.root
  root1 := Elkies28.K28R015.datum130.root
  root2 := Elkies28.K28R015.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3144, by decide⟩ ⟨3145, by decide⟩ ⟨3146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134156) = [(3144, 2), (3145, 2), (3146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum129 (mem015 Elkies28.K28R015.datum129 hm0) ⟨3144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum130 (mem015 Elkies28.K28R015.datum130 hm1) ⟨3145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum131 (mem015 Elkies28.K28R015.datum131 hm2) ⟨3146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134156

namespace Row134157
local instance : Fact (Nat.Prime 29389) := ⟨Elkies28.K28R015.datum137.prime⟩
noncomputable def split : SplitData 29389 where
  t0 := Elkies28.K28R015.datum137.translatedRoot
  t1 := Elkies28.K28R015.datum138.translatedRoot
  t2 := Elkies28.K28R015.datum139.translatedRoot
  exponent := Elkies28.K28R015.datum137.exponent
  root0 := Elkies28.K28R015.datum137.root
  root1 := Elkies28.K28R015.datum138.root
  root2 := Elkies28.K28R015.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3152, by decide⟩ ⟨3153, by decide⟩ ⟨3154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134157) = [(3152, 2), (3153, 2), (3154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum137 (mem015 Elkies28.K28R015.datum137 hm0) ⟨3152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum138 (mem015 Elkies28.K28R015.datum138 hm1) ⟨3153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum139 (mem015 Elkies28.K28R015.datum139 hm2) ⟨3154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134157

namespace Row134158
local instance : Fact (Nat.Prime 29399) := ⟨Elkies28.K28R015.datum140.prime⟩
noncomputable def split : SplitData 29399 where
  t0 := Elkies28.K28R015.datum140.translatedRoot
  t1 := Elkies28.K28R015.datum141.translatedRoot
  t2 := Elkies28.K28R015.datum142.translatedRoot
  exponent := Elkies28.K28R015.datum140.exponent
  root0 := Elkies28.K28R015.datum140.root
  root1 := Elkies28.K28R015.datum141.root
  root2 := Elkies28.K28R015.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3155, by decide⟩ ⟨3156, by decide⟩ ⟨3157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134158) = [(3155, 2), (3156, 2), (3157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum140 (mem015 Elkies28.K28R015.datum140 hm0) ⟨3155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum141 (mem015 Elkies28.K28R015.datum141 hm1) ⟨3156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum142 (mem015 Elkies28.K28R015.datum142 hm2) ⟨3157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134158

namespace Row134159
local instance : Fact (Nat.Prime 29527) := ⟨Elkies28.K28R015.datum147.prime⟩
noncomputable def split : SplitData 29527 where
  t0 := Elkies28.K28R015.datum147.translatedRoot
  t1 := Elkies28.K28R015.datum148.translatedRoot
  t2 := Elkies28.K28R015.datum149.translatedRoot
  exponent := Elkies28.K28R015.datum147.exponent
  root0 := Elkies28.K28R015.datum147.root
  root1 := Elkies28.K28R015.datum148.root
  root2 := Elkies28.K28R015.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3162, by decide⟩ ⟨3163, by decide⟩ ⟨3164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134159) = [(3162, 2), (3163, 2), (3164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum147 (mem015 Elkies28.K28R015.datum147 hm0) ⟨3162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum148 (mem015 Elkies28.K28R015.datum148 hm1) ⟨3163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum149 (mem015 Elkies28.K28R015.datum149 hm2) ⟨3164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134159

namespace Row134160
local instance : Fact (Nat.Prime 29537) := ⟨Elkies28.K28R015.datum150.prime⟩
noncomputable def split : SplitData 29537 where
  t0 := Elkies28.K28R015.datum150.translatedRoot
  t1 := Elkies28.K28R015.datum151.translatedRoot
  t2 := Elkies28.K28R015.datum152.translatedRoot
  exponent := Elkies28.K28R015.datum150.exponent
  root0 := Elkies28.K28R015.datum150.root
  root1 := Elkies28.K28R015.datum151.root
  root2 := Elkies28.K28R015.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3165, by decide⟩ ⟨3166, by decide⟩ ⟨3167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134160) = [(3165, 2), (3166, 2), (3167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum150 (mem015 Elkies28.K28R015.datum150 hm0) ⟨3165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum151 (mem015 Elkies28.K28R015.datum151 hm1) ⟨3166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum152 (mem015 Elkies28.K28R015.datum152 hm2) ⟨3167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134160

namespace Row134161
local instance : Fact (Nat.Prime 29581) := ⟨Elkies28.K28R015.datum155.prime⟩
noncomputable def split : SplitData 29581 where
  t0 := Elkies28.K28R015.datum155.translatedRoot
  t1 := Elkies28.K28R015.datum156.translatedRoot
  t2 := Elkies28.K28R015.datum157.translatedRoot
  exponent := Elkies28.K28R015.datum155.exponent
  root0 := Elkies28.K28R015.datum155.root
  root1 := Elkies28.K28R015.datum156.root
  root2 := Elkies28.K28R015.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3170, by decide⟩ ⟨3171, by decide⟩ ⟨3172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134161) = [(3170, 2), (3171, 2), (3172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum155 (mem015 Elkies28.K28R015.datum155 hm0) ⟨3170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum156 (mem015 Elkies28.K28R015.datum156 hm1) ⟨3171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum157 (mem015 Elkies28.K28R015.datum157 hm2) ⟨3172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134161

namespace Row134162
local instance : Fact (Nat.Prime 29599) := ⟨Elkies28.K28R015.datum159.prime⟩
noncomputable def split : SplitData 29599 where
  t0 := Elkies28.K28R015.datum159.translatedRoot
  t1 := Elkies28.K28R015.datum160.translatedRoot
  t2 := Elkies28.K28R015.datum161.translatedRoot
  exponent := Elkies28.K28R015.datum159.exponent
  root0 := Elkies28.K28R015.datum159.root
  root1 := Elkies28.K28R015.datum160.root
  root2 := Elkies28.K28R015.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3174, by decide⟩ ⟨3175, by decide⟩ ⟨3176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134162) = [(3174, 2), (3175, 2), (3176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum159 (mem015 Elkies28.K28R015.datum159 hm0) ⟨3174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum160 (mem015 Elkies28.K28R015.datum160 hm1) ⟨3175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum161 (mem015 Elkies28.K28R015.datum161 hm2) ⟨3176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134162

namespace Row134163
local instance : Fact (Nat.Prime 29663) := ⟨Elkies28.K28R015.datum164.prime⟩
noncomputable def split : SplitData 29663 where
  t0 := Elkies28.K28R015.datum164.translatedRoot
  t1 := Elkies28.K28R015.datum165.translatedRoot
  t2 := Elkies28.K28R015.datum166.translatedRoot
  exponent := Elkies28.K28R015.datum164.exponent
  root0 := Elkies28.K28R015.datum164.root
  root1 := Elkies28.K28R015.datum165.root
  root2 := Elkies28.K28R015.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3179, by decide⟩ ⟨3180, by decide⟩ ⟨3181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134163) = [(3179, 2), (3180, 2), (3181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum164 (mem015 Elkies28.K28R015.datum164 hm0) ⟨3179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum165 (mem015 Elkies28.K28R015.datum165 hm1) ⟨3180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum166 (mem015 Elkies28.K28R015.datum166 hm2) ⟨3181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134163

namespace Row134164
local instance : Fact (Nat.Prime 29761) := ⟨Elkies28.K28R015.datum172.prime⟩
noncomputable def split : SplitData 29761 where
  t0 := Elkies28.K28R015.datum172.translatedRoot
  t1 := Elkies28.K28R015.datum173.translatedRoot
  t2 := Elkies28.K28R015.datum174.translatedRoot
  exponent := Elkies28.K28R015.datum172.exponent
  root0 := Elkies28.K28R015.datum172.root
  root1 := Elkies28.K28R015.datum173.root
  root2 := Elkies28.K28R015.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3187, by decide⟩ ⟨3188, by decide⟩ ⟨3189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134164) = [(3187, 2), (3188, 2), (3189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum172 (mem015 Elkies28.K28R015.datum172 hm0) ⟨3187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum173 (mem015 Elkies28.K28R015.datum173 hm1) ⟨3188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum174 (mem015 Elkies28.K28R015.datum174 hm2) ⟨3189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134164

namespace Row134165
local instance : Fact (Nat.Prime 29803) := ⟨Elkies28.K28R015.datum176.prime⟩
noncomputable def split : SplitData 29803 where
  t0 := Elkies28.K28R015.datum176.translatedRoot
  t1 := Elkies28.K28R015.datum177.translatedRoot
  t2 := Elkies28.K28R015.datum178.translatedRoot
  exponent := Elkies28.K28R015.datum176.exponent
  root0 := Elkies28.K28R015.datum176.root
  root1 := Elkies28.K28R015.datum177.root
  root2 := Elkies28.K28R015.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3191, by decide⟩ ⟨3192, by decide⟩ ⟨3193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134165) = [(3191, 2), (3192, 2), (3193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum176 (mem015 Elkies28.K28R015.datum176 hm0) ⟨3191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum177 (mem015 Elkies28.K28R015.datum177 hm1) ⟨3192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum178 (mem015 Elkies28.K28R015.datum178 hm2) ⟨3193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134165

namespace Row134166
local instance : Fact (Nat.Prime 29921) := ⟨Elkies28.K28R015.datum185.prime⟩
noncomputable def split : SplitData 29921 where
  t0 := Elkies28.K28R015.datum185.translatedRoot
  t1 := Elkies28.K28R015.datum186.translatedRoot
  t2 := Elkies28.K28R015.datum187.translatedRoot
  exponent := Elkies28.K28R015.datum185.exponent
  root0 := Elkies28.K28R015.datum185.root
  root1 := Elkies28.K28R015.datum186.root
  root2 := Elkies28.K28R015.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3200, by decide⟩ ⟨3201, by decide⟩ ⟨3202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134166) = [(3200, 2), (3201, 2), (3202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum185 (mem016 Elkies28.K28R015.datum185 hm0) ⟨3200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum186 (mem016 Elkies28.K28R015.datum186 hm1) ⟨3201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum187 (mem016 Elkies28.K28R015.datum187 hm2) ⟨3202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134166

namespace Row134167
local instance : Fact (Nat.Prime 29927) := ⟨Elkies28.K28R015.datum188.prime⟩
noncomputable def split : SplitData 29927 where
  t0 := Elkies28.K28R015.datum188.translatedRoot
  t1 := Elkies28.K28R015.datum189.translatedRoot
  t2 := Elkies28.K28R015.datum190.translatedRoot
  exponent := Elkies28.K28R015.datum188.exponent
  root0 := Elkies28.K28R015.datum188.root
  root1 := Elkies28.K28R015.datum189.root
  root2 := Elkies28.K28R015.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3203, by decide⟩ ⟨3204, by decide⟩ ⟨3205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134167) = [(3203, 2), (3204, 2), (3205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum188 (mem016 Elkies28.K28R015.datum188 hm0) ⟨3203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum189 (mem016 Elkies28.K28R015.datum189 hm1) ⟨3204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum190 (mem016 Elkies28.K28R015.datum190 hm2) ⟨3205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134167

namespace Row134168
local instance : Fact (Nat.Prime 29983) := ⟨Elkies28.K28R015.datum193.prime⟩
noncomputable def split : SplitData 29983 where
  t0 := Elkies28.K28R015.datum193.translatedRoot
  t1 := Elkies28.K28R015.datum194.translatedRoot
  t2 := Elkies28.K28R015.datum195.translatedRoot
  exponent := Elkies28.K28R015.datum193.exponent
  root0 := Elkies28.K28R015.datum193.root
  root1 := Elkies28.K28R015.datum194.root
  root2 := Elkies28.K28R015.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3208, by decide⟩ ⟨3209, by decide⟩ ⟨3210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134168) = [(3208, 2), (3209, 2), (3210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum193 (mem016 Elkies28.K28R015.datum193 hm0) ⟨3208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum194 (mem016 Elkies28.K28R015.datum194 hm1) ⟨3209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum195 (mem016 Elkies28.K28R015.datum195 hm2) ⟨3210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134168

namespace Row134169
local instance : Fact (Nat.Prime 29989) := ⟨Elkies28.K28R015.datum196.prime⟩
noncomputable def split : SplitData 29989 where
  t0 := Elkies28.K28R015.datum196.translatedRoot
  t1 := Elkies28.K28R015.datum197.translatedRoot
  t2 := Elkies28.K28R015.datum198.translatedRoot
  exponent := Elkies28.K28R015.datum196.exponent
  root0 := Elkies28.K28R015.datum196.root
  root1 := Elkies28.K28R015.datum197.root
  root2 := Elkies28.K28R015.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3211, by decide⟩ ⟨3212, by decide⟩ ⟨3213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134169) = [(3211, 2), (3212, 2), (3213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum196 (mem016 Elkies28.K28R015.datum196 hm0) ⟨3211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum197 (mem016 Elkies28.K28R015.datum197 hm1) ⟨3212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum198 (mem016 Elkies28.K28R015.datum198 hm2) ⟨3213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134169

namespace Row134170
local instance : Fact (Nat.Prime 30071) := ⟨Elkies28.K28R016.datum001.prime⟩
noncomputable def split : SplitData 30071 where
  t0 := Elkies28.K28R016.datum001.translatedRoot
  t1 := Elkies28.K28R016.datum002.translatedRoot
  t2 := Elkies28.K28R016.datum003.translatedRoot
  exponent := Elkies28.K28R016.datum001.exponent
  root0 := Elkies28.K28R016.datum001.root
  root1 := Elkies28.K28R016.datum002.root
  root2 := Elkies28.K28R016.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3216, by decide⟩ ⟨3217, by decide⟩ ⟨3218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134170) = [(3216, 2), (3217, 2), (3218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum001 (mem016 Elkies28.K28R016.datum001 hm0) ⟨3216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum002 (mem016 Elkies28.K28R016.datum002 hm1) ⟨3217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum003 (mem016 Elkies28.K28R016.datum003 hm2) ⟨3218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134170

namespace Row134171
local instance : Fact (Nat.Prime 30097) := ⟨Elkies28.K28R016.datum006.prime⟩
noncomputable def split : SplitData 30097 where
  t0 := Elkies28.K28R016.datum006.translatedRoot
  t1 := Elkies28.K28R016.datum007.translatedRoot
  t2 := Elkies28.K28R016.datum008.translatedRoot
  exponent := Elkies28.K28R016.datum006.exponent
  root0 := Elkies28.K28R016.datum006.root
  root1 := Elkies28.K28R016.datum007.root
  root2 := Elkies28.K28R016.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3221, by decide⟩ ⟨3222, by decide⟩ ⟨3223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134171) = [(3221, 2), (3222, 2), (3223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum006 (mem016 Elkies28.K28R016.datum006 hm0) ⟨3221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum007 (mem016 Elkies28.K28R016.datum007 hm1) ⟨3222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum008 (mem016 Elkies28.K28R016.datum008 hm2) ⟨3223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134171

namespace Row134172
local instance : Fact (Nat.Prime 30119) := ⟨Elkies28.K28R016.datum011.prime⟩
noncomputable def split : SplitData 30119 where
  t0 := Elkies28.K28R016.datum011.translatedRoot
  t1 := Elkies28.K28R016.datum012.translatedRoot
  t2 := Elkies28.K28R016.datum013.translatedRoot
  exponent := Elkies28.K28R016.datum011.exponent
  root0 := Elkies28.K28R016.datum011.root
  root1 := Elkies28.K28R016.datum012.root
  root2 := Elkies28.K28R016.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3226, by decide⟩ ⟨3227, by decide⟩ ⟨3228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134172) = [(3226, 2), (3227, 2), (3228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum011 (mem016 Elkies28.K28R016.datum011 hm0) ⟨3226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum012 (mem016 Elkies28.K28R016.datum012 hm1) ⟨3227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum013 (mem016 Elkies28.K28R016.datum013 hm2) ⟨3228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134172

namespace Row134173
local instance : Fact (Nat.Prime 30133) := ⟨Elkies28.K28R016.datum014.prime⟩
noncomputable def split : SplitData 30133 where
  t0 := Elkies28.K28R016.datum014.translatedRoot
  t1 := Elkies28.K28R016.datum015.translatedRoot
  t2 := Elkies28.K28R016.datum016.translatedRoot
  exponent := Elkies28.K28R016.datum014.exponent
  root0 := Elkies28.K28R016.datum014.root
  root1 := Elkies28.K28R016.datum015.root
  root2 := Elkies28.K28R016.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3229, by decide⟩ ⟨3230, by decide⟩ ⟨3231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134173) = [(3229, 2), (3230, 2), (3231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum014 (mem016 Elkies28.K28R016.datum014 hm0) ⟨3229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum015 (mem016 Elkies28.K28R016.datum015 hm1) ⟨3230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum016 (mem016 Elkies28.K28R016.datum016 hm2) ⟨3231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134173

namespace Row134174
local instance : Fact (Nat.Prime 30187) := ⟨Elkies28.K28R016.datum020.prime⟩
noncomputable def split : SplitData 30187 where
  t0 := Elkies28.K28R016.datum020.translatedRoot
  t1 := Elkies28.K28R016.datum021.translatedRoot
  t2 := Elkies28.K28R016.datum022.translatedRoot
  exponent := Elkies28.K28R016.datum020.exponent
  root0 := Elkies28.K28R016.datum020.root
  root1 := Elkies28.K28R016.datum021.root
  root2 := Elkies28.K28R016.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3235, by decide⟩ ⟨3236, by decide⟩ ⟨3237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134174) = [(3235, 2), (3236, 2), (3237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum020 (mem016 Elkies28.K28R016.datum020 hm0) ⟨3235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum021 (mem016 Elkies28.K28R016.datum021 hm1) ⟨3236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum022 (mem016 Elkies28.K28R016.datum022 hm2) ⟨3237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134174

namespace Row134175
local instance : Fact (Nat.Prime 30259) := ⟨Elkies28.K28R016.datum026.prime⟩
noncomputable def split : SplitData 30259 where
  t0 := Elkies28.K28R016.datum026.translatedRoot
  t1 := Elkies28.K28R016.datum027.translatedRoot
  t2 := Elkies28.K28R016.datum028.translatedRoot
  exponent := Elkies28.K28R016.datum026.exponent
  root0 := Elkies28.K28R016.datum026.root
  root1 := Elkies28.K28R016.datum027.root
  root2 := Elkies28.K28R016.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3241, by decide⟩ ⟨3242, by decide⟩ ⟨3243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134175) = [(3241, 2), (3242, 2), (3243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum026 (mem016 Elkies28.K28R016.datum026 hm0) ⟨3241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum027 (mem016 Elkies28.K28R016.datum027 hm1) ⟨3242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum028 (mem016 Elkies28.K28R016.datum028 hm2) ⟨3243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134175

namespace Row134176
local instance : Fact (Nat.Prime 30269) := ⟨Elkies28.K28R016.datum029.prime⟩
noncomputable def split : SplitData 30269 where
  t0 := Elkies28.K28R016.datum029.translatedRoot
  t1 := Elkies28.K28R016.datum030.translatedRoot
  t2 := Elkies28.K28R016.datum031.translatedRoot
  exponent := Elkies28.K28R016.datum029.exponent
  root0 := Elkies28.K28R016.datum029.root
  root1 := Elkies28.K28R016.datum030.root
  root2 := Elkies28.K28R016.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3244, by decide⟩ ⟨3245, by decide⟩ ⟨3246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134176) = [(3244, 2), (3245, 2), (3246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum029 (mem016 Elkies28.K28R016.datum029 hm0) ⟨3244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum030 (mem016 Elkies28.K28R016.datum030 hm1) ⟨3245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum031 (mem016 Elkies28.K28R016.datum031 hm2) ⟨3246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134176

namespace Row134177
local instance : Fact (Nat.Prime 30307) := ⟨Elkies28.K28R016.datum033.prime⟩
noncomputable def split : SplitData 30307 where
  t0 := Elkies28.K28R016.datum033.translatedRoot
  t1 := Elkies28.K28R016.datum034.translatedRoot
  t2 := Elkies28.K28R016.datum035.translatedRoot
  exponent := Elkies28.K28R016.datum033.exponent
  root0 := Elkies28.K28R016.datum033.root
  root1 := Elkies28.K28R016.datum034.root
  root2 := Elkies28.K28R016.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3248, by decide⟩ ⟨3249, by decide⟩ ⟨3250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134177) = [(3248, 2), (3249, 2), (3250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum033 (mem016 Elkies28.K28R016.datum033 hm0) ⟨3248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum034 (mem016 Elkies28.K28R016.datum034 hm1) ⟨3249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum035 (mem016 Elkies28.K28R016.datum035 hm2) ⟨3250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134177

namespace Row134178
local instance : Fact (Nat.Prime 30313) := ⟨Elkies28.K28R016.datum036.prime⟩
noncomputable def split : SplitData 30313 where
  t0 := Elkies28.K28R016.datum036.translatedRoot
  t1 := Elkies28.K28R016.datum037.translatedRoot
  t2 := Elkies28.K28R016.datum038.translatedRoot
  exponent := Elkies28.K28R016.datum036.exponent
  root0 := Elkies28.K28R016.datum036.root
  root1 := Elkies28.K28R016.datum037.root
  root2 := Elkies28.K28R016.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3251, by decide⟩ ⟨3252, by decide⟩ ⟨3253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134178) = [(3251, 2), (3252, 2), (3253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum036 (mem016 Elkies28.K28R016.datum036 hm0) ⟨3251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum037 (mem016 Elkies28.K28R016.datum037 hm1) ⟨3252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum038 (mem016 Elkies28.K28R016.datum038 hm2) ⟨3253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134178

namespace Row134179
local instance : Fact (Nat.Prime 30341) := ⟨Elkies28.K28R016.datum041.prime⟩
noncomputable def split : SplitData 30341 where
  t0 := Elkies28.K28R016.datum041.translatedRoot
  t1 := Elkies28.K28R016.datum042.translatedRoot
  t2 := Elkies28.K28R016.datum043.translatedRoot
  exponent := Elkies28.K28R016.datum041.exponent
  root0 := Elkies28.K28R016.datum041.root
  root1 := Elkies28.K28R016.datum042.root
  root2 := Elkies28.K28R016.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3256, by decide⟩ ⟨3257, by decide⟩ ⟨3258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134179) = [(3256, 2), (3257, 2), (3258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum041 (mem016 Elkies28.K28R016.datum041 hm0) ⟨3256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum042 (mem016 Elkies28.K28R016.datum042 hm1) ⟨3257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum043 (mem016 Elkies28.K28R016.datum043 hm2) ⟨3258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134179

namespace Row134180
local instance : Fact (Nat.Prime 30431) := ⟨Elkies28.K28R016.datum049.prime⟩
noncomputable def split : SplitData 30431 where
  t0 := Elkies28.K28R016.datum049.translatedRoot
  t1 := Elkies28.K28R016.datum050.translatedRoot
  t2 := Elkies28.K28R016.datum051.translatedRoot
  exponent := Elkies28.K28R016.datum049.exponent
  root0 := Elkies28.K28R016.datum049.root
  root1 := Elkies28.K28R016.datum050.root
  root2 := Elkies28.K28R016.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3264, by decide⟩ ⟨3265, by decide⟩ ⟨3266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134180) = [(3264, 2), (3265, 2), (3266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum049 (mem016 Elkies28.K28R016.datum049 hm0) ⟨3264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum050 (mem016 Elkies28.K28R016.datum050 hm1) ⟨3265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum051 (mem016 Elkies28.K28R016.datum051 hm2) ⟨3266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134180

namespace Row134181
local instance : Fact (Nat.Prime 30553) := ⟨Elkies28.K28R016.datum058.prime⟩
noncomputable def split : SplitData 30553 where
  t0 := Elkies28.K28R016.datum058.translatedRoot
  t1 := Elkies28.K28R016.datum059.translatedRoot
  t2 := Elkies28.K28R016.datum060.translatedRoot
  exponent := Elkies28.K28R016.datum058.exponent
  root0 := Elkies28.K28R016.datum058.root
  root1 := Elkies28.K28R016.datum059.root
  root2 := Elkies28.K28R016.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3273, by decide⟩ ⟨3274, by decide⟩ ⟨3275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134181) = [(3273, 2), (3274, 2), (3275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum058 (mem016 Elkies28.K28R016.datum058 hm0) ⟨3273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum059 (mem016 Elkies28.K28R016.datum059 hm1) ⟨3274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum060 (mem016 Elkies28.K28R016.datum060 hm2) ⟨3275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134181

namespace Row134182
local instance : Fact (Nat.Prime 31019) := ⟨Elkies28.K28R016.datum084.prime⟩
noncomputable def split : SplitData 31019 where
  t0 := Elkies28.K28R016.datum084.translatedRoot
  t1 := Elkies28.K28R016.datum085.translatedRoot
  t2 := Elkies28.K28R016.datum086.translatedRoot
  exponent := Elkies28.K28R016.datum084.exponent
  root0 := Elkies28.K28R016.datum084.root
  root1 := Elkies28.K28R016.datum085.root
  root2 := Elkies28.K28R016.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3299, by decide⟩ ⟨3300, by decide⟩ ⟨3301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134182) = [(3299, 2), (3300, 2), (3301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum084 (mem016 Elkies28.K28R016.datum084 hm0) ⟨3299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum085 (mem016 Elkies28.K28R016.datum085 hm1) ⟨3300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum086 (mem016 Elkies28.K28R016.datum086 hm2) ⟨3301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134182

namespace Row134183
local instance : Fact (Nat.Prime 31081) := ⟨Elkies28.K28R016.datum091.prime⟩
noncomputable def split : SplitData 31081 where
  t0 := Elkies28.K28R016.datum091.translatedRoot
  t1 := Elkies28.K28R016.datum092.translatedRoot
  t2 := Elkies28.K28R016.datum093.translatedRoot
  exponent := Elkies28.K28R016.datum091.exponent
  root0 := Elkies28.K28R016.datum091.root
  root1 := Elkies28.K28R016.datum092.root
  root2 := Elkies28.K28R016.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3306, by decide⟩ ⟨3307, by decide⟩ ⟨3308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134183) = [(3306, 2), (3307, 2), (3308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum091 (mem016 Elkies28.K28R016.datum091 hm0) ⟨3306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum092 (mem016 Elkies28.K28R016.datum092 hm1) ⟨3307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum093 (mem016 Elkies28.K28R016.datum093 hm2) ⟨3308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134183

namespace Row134184
local instance : Fact (Nat.Prime 31121) := ⟨Elkies28.K28R016.datum095.prime⟩
noncomputable def split : SplitData 31121 where
  t0 := Elkies28.K28R016.datum095.translatedRoot
  t1 := Elkies28.K28R016.datum096.translatedRoot
  t2 := Elkies28.K28R016.datum097.translatedRoot
  exponent := Elkies28.K28R016.datum095.exponent
  root0 := Elkies28.K28R016.datum095.root
  root1 := Elkies28.K28R016.datum096.root
  root2 := Elkies28.K28R016.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3310, by decide⟩ ⟨3311, by decide⟩ ⟨3312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134184) = [(3310, 2), (3311, 2), (3312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum095 (mem016 Elkies28.K28R016.datum095 hm0) ⟨3310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum096 (mem016 Elkies28.K28R016.datum096 hm1) ⟨3311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum097 (mem016 Elkies28.K28R016.datum097 hm2) ⟨3312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134184

namespace Row134185
local instance : Fact (Nat.Prime 31379) := ⟨Elkies28.K28R016.datum118.prime⟩
noncomputable def split : SplitData 31379 where
  t0 := Elkies28.K28R016.datum118.translatedRoot
  t1 := Elkies28.K28R016.datum119.translatedRoot
  t2 := Elkies28.K28R016.datum120.translatedRoot
  exponent := Elkies28.K28R016.datum118.exponent
  root0 := Elkies28.K28R016.datum118.root
  root1 := Elkies28.K28R016.datum119.root
  root2 := Elkies28.K28R016.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3333, by decide⟩ ⟨3334, by decide⟩ ⟨3335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134185) = [(3333, 2), (3334, 2), (3335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum118 (mem016 Elkies28.K28R016.datum118 hm0) ⟨3333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum119 (mem016 Elkies28.K28R016.datum119 hm1) ⟨3334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum120 (mem016 Elkies28.K28R016.datum120 hm2) ⟨3335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134185

namespace Row134186
local instance : Fact (Nat.Prime 31481) := ⟨Elkies28.K28R016.datum126.prime⟩
noncomputable def split : SplitData 31481 where
  t0 := Elkies28.K28R016.datum126.translatedRoot
  t1 := Elkies28.K28R016.datum127.translatedRoot
  t2 := Elkies28.K28R016.datum128.translatedRoot
  exponent := Elkies28.K28R016.datum126.exponent
  root0 := Elkies28.K28R016.datum126.root
  root1 := Elkies28.K28R016.datum127.root
  root2 := Elkies28.K28R016.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3341, by decide⟩ ⟨3342, by decide⟩ ⟨3343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134186) = [(3341, 2), (3342, 2), (3343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum126 (mem016 Elkies28.K28R016.datum126 hm0) ⟨3341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum127 (mem016 Elkies28.K28R016.datum127 hm1) ⟨3342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum128 (mem016 Elkies28.K28R016.datum128 hm2) ⟨3343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134186

namespace Row134187
local instance : Fact (Nat.Prime 31511) := ⟨Elkies28.K28R016.datum130.prime⟩
noncomputable def split : SplitData 31511 where
  t0 := Elkies28.K28R016.datum130.translatedRoot
  t1 := Elkies28.K28R016.datum131.translatedRoot
  t2 := Elkies28.K28R016.datum132.translatedRoot
  exponent := Elkies28.K28R016.datum130.exponent
  root0 := Elkies28.K28R016.datum130.root
  root1 := Elkies28.K28R016.datum131.root
  root2 := Elkies28.K28R016.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3345, by decide⟩ ⟨3346, by decide⟩ ⟨3347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134187) = [(3345, 2), (3346, 2), (3347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum130 (mem016 Elkies28.K28R016.datum130 hm0) ⟨3345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum131 (mem016 Elkies28.K28R016.datum131 hm1) ⟨3346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum132 (mem016 Elkies28.K28R016.datum132 hm2) ⟨3347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134187

namespace Row134188
local instance : Fact (Nat.Prime 31517) := ⟨Elkies28.K28R016.datum134.prime⟩
noncomputable def split : SplitData 31517 where
  t0 := Elkies28.K28R016.datum134.translatedRoot
  t1 := Elkies28.K28R016.datum135.translatedRoot
  t2 := Elkies28.K28R016.datum136.translatedRoot
  exponent := Elkies28.K28R016.datum134.exponent
  root0 := Elkies28.K28R016.datum134.root
  root1 := Elkies28.K28R016.datum135.root
  root2 := Elkies28.K28R016.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3349, by decide⟩ ⟨3350, by decide⟩ ⟨3351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134188) = [(3349, 2), (3350, 2), (3351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum134 (mem016 Elkies28.K28R016.datum134 hm0) ⟨3349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum135 (mem016 Elkies28.K28R016.datum135 hm1) ⟨3350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum136 (mem016 Elkies28.K28R016.datum136 hm2) ⟨3351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134188

namespace Row134189
local instance : Fact (Nat.Prime 31649) := ⟨Elkies28.K28R016.datum145.prime⟩
noncomputable def split : SplitData 31649 where
  t0 := Elkies28.K28R016.datum145.translatedRoot
  t1 := Elkies28.K28R016.datum146.translatedRoot
  t2 := Elkies28.K28R016.datum147.translatedRoot
  exponent := Elkies28.K28R016.datum145.exponent
  root0 := Elkies28.K28R016.datum145.root
  root1 := Elkies28.K28R016.datum146.root
  root2 := Elkies28.K28R016.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3360, by decide⟩ ⟨3361, by decide⟩ ⟨3362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134189) = [(3360, 2), (3361, 2), (3362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum145 (mem016 Elkies28.K28R016.datum145 hm0) ⟨3360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum146 (mem016 Elkies28.K28R016.datum146 hm1) ⟨3361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum147 (mem016 Elkies28.K28R016.datum147 hm2) ⟨3362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134189

namespace Row134190
local instance : Fact (Nat.Prime 31817) := ⟨Elkies28.K28R016.datum157.prime⟩
noncomputable def split : SplitData 31817 where
  t0 := Elkies28.K28R016.datum157.translatedRoot
  t1 := Elkies28.K28R016.datum158.translatedRoot
  t2 := Elkies28.K28R016.datum159.translatedRoot
  exponent := Elkies28.K28R016.datum157.exponent
  root0 := Elkies28.K28R016.datum157.root
  root1 := Elkies28.K28R016.datum158.root
  root2 := Elkies28.K28R016.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3372, by decide⟩ ⟨3373, by decide⟩ ⟨3374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134190) = [(3372, 2), (3373, 2), (3374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum157 (mem016 Elkies28.K28R016.datum157 hm0) ⟨3372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum158 (mem016 Elkies28.K28R016.datum158 hm1) ⟨3373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum159 (mem016 Elkies28.K28R016.datum159 hm2) ⟨3374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134190

namespace Row134191
local instance : Fact (Nat.Prime 31849) := ⟨Elkies28.K28R016.datum160.prime⟩
noncomputable def split : SplitData 31849 where
  t0 := Elkies28.K28R016.datum160.translatedRoot
  t1 := Elkies28.K28R016.datum161.translatedRoot
  t2 := Elkies28.K28R016.datum162.translatedRoot
  exponent := Elkies28.K28R016.datum160.exponent
  root0 := Elkies28.K28R016.datum160.root
  root1 := Elkies28.K28R016.datum161.root
  root2 := Elkies28.K28R016.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3375, by decide⟩ ⟨3376, by decide⟩ ⟨3377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134191) = [(3375, 2), (3376, 2), (3377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum160 (mem016 Elkies28.K28R016.datum160 hm0) ⟨3375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum161 (mem016 Elkies28.K28R016.datum161 hm1) ⟨3376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum162 (mem016 Elkies28.K28R016.datum162 hm2) ⟨3377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134191

namespace Row134192
local instance : Fact (Nat.Prime 31859) := ⟨Elkies28.K28R016.datum163.prime⟩
noncomputable def split : SplitData 31859 where
  t0 := Elkies28.K28R016.datum163.translatedRoot
  t1 := Elkies28.K28R016.datum164.translatedRoot
  t2 := Elkies28.K28R016.datum165.translatedRoot
  exponent := Elkies28.K28R016.datum163.exponent
  root0 := Elkies28.K28R016.datum163.root
  root1 := Elkies28.K28R016.datum164.root
  root2 := Elkies28.K28R016.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3378, by decide⟩ ⟨3379, by decide⟩ ⟨3380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134192) = [(3378, 2), (3379, 2), (3380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum163 (mem016 Elkies28.K28R016.datum163 hm0) ⟨3378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum164 (mem016 Elkies28.K28R016.datum164 hm1) ⟨3379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum165 (mem016 Elkies28.K28R016.datum165 hm2) ⟨3380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134192

namespace Row134193
local instance : Fact (Nat.Prime 31891) := ⟨Elkies28.K28R016.datum166.prime⟩
noncomputable def split : SplitData 31891 where
  t0 := Elkies28.K28R016.datum166.translatedRoot
  t1 := Elkies28.K28R016.datum167.translatedRoot
  t2 := Elkies28.K28R016.datum168.translatedRoot
  exponent := Elkies28.K28R016.datum166.exponent
  root0 := Elkies28.K28R016.datum166.root
  root1 := Elkies28.K28R016.datum167.root
  root2 := Elkies28.K28R016.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3381, by decide⟩ ⟨3382, by decide⟩ ⟨3383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134193) = [(3381, 2), (3382, 2), (3383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum166 (mem016 Elkies28.K28R016.datum166 hm0) ⟨3381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum167 (mem016 Elkies28.K28R016.datum167 hm1) ⟨3382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum168 (mem016 Elkies28.K28R016.datum168 hm2) ⟨3383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134193

namespace Row134194
local instance : Fact (Nat.Prime 31957) := ⟨Elkies28.K28R016.datum170.prime⟩
noncomputable def split : SplitData 31957 where
  t0 := Elkies28.K28R016.datum170.translatedRoot
  t1 := Elkies28.K28R016.datum171.translatedRoot
  t2 := Elkies28.K28R016.datum172.translatedRoot
  exponent := Elkies28.K28R016.datum170.exponent
  root0 := Elkies28.K28R016.datum170.root
  root1 := Elkies28.K28R016.datum171.root
  root2 := Elkies28.K28R016.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3385, by decide⟩ ⟨3386, by decide⟩ ⟨3387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134194) = [(3385, 2), (3386, 2), (3387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum170 (mem016 Elkies28.K28R016.datum170 hm0) ⟨3385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum171 (mem016 Elkies28.K28R016.datum171 hm1) ⟨3386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum172 (mem016 Elkies28.K28R016.datum172 hm2) ⟨3387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134194

namespace Row134195
local instance : Fact (Nat.Prime 31981) := ⟨Elkies28.K28R016.datum175.prime⟩
noncomputable def split : SplitData 31981 where
  t0 := Elkies28.K28R016.datum175.translatedRoot
  t1 := Elkies28.K28R016.datum176.translatedRoot
  t2 := Elkies28.K28R016.datum177.translatedRoot
  exponent := Elkies28.K28R016.datum175.exponent
  root0 := Elkies28.K28R016.datum175.root
  root1 := Elkies28.K28R016.datum176.root
  root2 := Elkies28.K28R016.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3390, by decide⟩ ⟨3391, by decide⟩ ⟨3392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134195) = [(3390, 2), (3391, 2), (3392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum175 (mem016 Elkies28.K28R016.datum175 hm0) ⟨3390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum176 (mem016 Elkies28.K28R016.datum176 hm1) ⟨3391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum177 (mem016 Elkies28.K28R016.datum177 hm2) ⟨3392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134195

namespace Row134196
local instance : Fact (Nat.Prime 32051) := ⟨Elkies28.K28R016.datum181.prime⟩
noncomputable def split : SplitData 32051 where
  t0 := Elkies28.K28R016.datum181.translatedRoot
  t1 := Elkies28.K28R016.datum182.translatedRoot
  t2 := Elkies28.K28R016.datum183.translatedRoot
  exponent := Elkies28.K28R016.datum181.exponent
  root0 := Elkies28.K28R016.datum181.root
  root1 := Elkies28.K28R016.datum182.root
  root2 := Elkies28.K28R016.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3396, by decide⟩ ⟨3397, by decide⟩ ⟨3398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134196) = [(3396, 2), (3397, 2), (3398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum181 (mem016 Elkies28.K28R016.datum181 hm0) ⟨3396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum182 (mem016 Elkies28.K28R016.datum182 hm1) ⟨3397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum183 (mem016 Elkies28.K28R016.datum183 hm2) ⟨3398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134196

namespace Row134197
local instance : Fact (Nat.Prime 32063) := ⟨Elkies28.K28R016.datum184.prime⟩
noncomputable def split : SplitData 32063 where
  t0 := Elkies28.K28R016.datum184.translatedRoot
  t1 := Elkies28.K28R016.datum185.translatedRoot
  t2 := Elkies28.K28R016.datum186.translatedRoot
  exponent := Elkies28.K28R016.datum184.exponent
  root0 := Elkies28.K28R016.datum184.root
  root1 := Elkies28.K28R016.datum185.root
  root2 := Elkies28.K28R016.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3399, by decide⟩ ⟨3400, by decide⟩ ⟨3401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134197) = [(3399, 2), (3400, 2), (3401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ Elkies28.K28C016.rawData := by simp [Elkies28.K28C016.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum184 (mem016 Elkies28.K28R016.datum184 hm0) ⟨3399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum185 (mem017 Elkies28.K28R016.datum185 hm1) ⟨3400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum186 (mem017 Elkies28.K28R016.datum186 hm2) ⟨3401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134197

namespace Row134198
local instance : Fact (Nat.Prime 32117) := ⟨Elkies28.K28R016.datum189.prime⟩
noncomputable def split : SplitData 32117 where
  t0 := Elkies28.K28R016.datum189.translatedRoot
  t1 := Elkies28.K28R016.datum190.translatedRoot
  t2 := Elkies28.K28R016.datum191.translatedRoot
  exponent := Elkies28.K28R016.datum189.exponent
  root0 := Elkies28.K28R016.datum189.root
  root1 := Elkies28.K28R016.datum190.root
  root2 := Elkies28.K28R016.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3404, by decide⟩ ⟨3405, by decide⟩ ⟨3406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134198) = [(3404, 2), (3405, 2), (3406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum189 (mem017 Elkies28.K28R016.datum189 hm0) ⟨3404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum190 (mem017 Elkies28.K28R016.datum190 hm1) ⟨3405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum191 (mem017 Elkies28.K28R016.datum191 hm2) ⟨3406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134198

namespace Row134199
local instance : Fact (Nat.Prime 32251) := ⟨Elkies28.K28R016.datum197.prime⟩
noncomputable def split : SplitData 32251 where
  t0 := Elkies28.K28R016.datum197.translatedRoot
  t1 := Elkies28.K28R016.datum198.translatedRoot
  t2 := Elkies28.K28R016.datum199.translatedRoot
  exponent := Elkies28.K28R016.datum197.exponent
  root0 := Elkies28.K28R016.datum197.root
  root1 := Elkies28.K28R016.datum198.root
  root2 := Elkies28.K28R016.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3412, by decide⟩ ⟨3413, by decide⟩ ⟨3414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134199) = [(3412, 2), (3413, 2), (3414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R016.datum197 (mem017 Elkies28.K28R016.datum197 hm0) ⟨3412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum198 (mem017 Elkies28.K28R016.datum198 hm1) ⟨3413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R016.datum199 (mem017 Elkies28.K28R016.datum199 hm2) ⟨3414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134199

namespace Row134200
local instance : Fact (Nat.Prime 32303) := ⟨Elkies28.K28R017.datum003.prime⟩
noncomputable def split : SplitData 32303 where
  t0 := Elkies28.K28R017.datum003.translatedRoot
  t1 := Elkies28.K28R017.datum004.translatedRoot
  t2 := Elkies28.K28R017.datum005.translatedRoot
  exponent := Elkies28.K28R017.datum003.exponent
  root0 := Elkies28.K28R017.datum003.root
  root1 := Elkies28.K28R017.datum004.root
  root2 := Elkies28.K28R017.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3418, by decide⟩ ⟨3419, by decide⟩ ⟨3420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134200) = [(3418, 2), (3419, 2), (3420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum003 (mem017 Elkies28.K28R017.datum003 hm0) ⟨3418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum004 (mem017 Elkies28.K28R017.datum004 hm1) ⟨3419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum005 (mem017 Elkies28.K28R017.datum005 hm2) ⟨3420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134200

namespace Row134201
local instance : Fact (Nat.Prime 32497) := ⟨Elkies28.K28R017.datum021.prime⟩
noncomputable def split : SplitData 32497 where
  t0 := Elkies28.K28R017.datum021.translatedRoot
  t1 := Elkies28.K28R017.datum022.translatedRoot
  t2 := Elkies28.K28R017.datum023.translatedRoot
  exponent := Elkies28.K28R017.datum021.exponent
  root0 := Elkies28.K28R017.datum021.root
  root1 := Elkies28.K28R017.datum022.root
  root2 := Elkies28.K28R017.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3436, by decide⟩ ⟨3437, by decide⟩ ⟨3438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134201) = [(3436, 2), (3437, 2), (3438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum021 (mem017 Elkies28.K28R017.datum021 hm0) ⟨3436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum022 (mem017 Elkies28.K28R017.datum022 hm1) ⟨3437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum023 (mem017 Elkies28.K28R017.datum023 hm2) ⟨3438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134201

namespace Row134202
local instance : Fact (Nat.Prime 32707) := ⟨Elkies28.K28R017.datum031.prime⟩
noncomputable def split : SplitData 32707 where
  t0 := Elkies28.K28R017.datum031.translatedRoot
  t1 := Elkies28.K28R017.datum032.translatedRoot
  t2 := Elkies28.K28R017.datum033.translatedRoot
  exponent := Elkies28.K28R017.datum031.exponent
  root0 := Elkies28.K28R017.datum031.root
  root1 := Elkies28.K28R017.datum032.root
  root2 := Elkies28.K28R017.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3446, by decide⟩ ⟨3447, by decide⟩ ⟨3448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134202) = [(3446, 2), (3447, 2), (3448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum031 (mem017 Elkies28.K28R017.datum031 hm0) ⟨3446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum032 (mem017 Elkies28.K28R017.datum032 hm1) ⟨3447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum033 (mem017 Elkies28.K28R017.datum033 hm2) ⟨3448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134202

namespace Row134203
local instance : Fact (Nat.Prime 32887) := ⟨Elkies28.K28R017.datum043.prime⟩
noncomputable def split : SplitData 32887 where
  t0 := Elkies28.K28R017.datum043.translatedRoot
  t1 := Elkies28.K28R017.datum044.translatedRoot
  t2 := Elkies28.K28R017.datum045.translatedRoot
  exponent := Elkies28.K28R017.datum043.exponent
  root0 := Elkies28.K28R017.datum043.root
  root1 := Elkies28.K28R017.datum044.root
  root2 := Elkies28.K28R017.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3458, by decide⟩ ⟨3459, by decide⟩ ⟨3460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134203) = [(3458, 2), (3459, 2), (3460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum043 (mem017 Elkies28.K28R017.datum043 hm0) ⟨3458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum044 (mem017 Elkies28.K28R017.datum044 hm1) ⟨3459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum045 (mem017 Elkies28.K28R017.datum045 hm2) ⟨3460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134203

namespace Row134204
local instance : Fact (Nat.Prime 32909) := ⟨Elkies28.K28R017.datum046.prime⟩
noncomputable def split : SplitData 32909 where
  t0 := Elkies28.K28R017.datum046.translatedRoot
  t1 := Elkies28.K28R017.datum047.translatedRoot
  t2 := Elkies28.K28R017.datum048.translatedRoot
  exponent := Elkies28.K28R017.datum046.exponent
  root0 := Elkies28.K28R017.datum046.root
  root1 := Elkies28.K28R017.datum047.root
  root2 := Elkies28.K28R017.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3461, by decide⟩ ⟨3462, by decide⟩ ⟨3463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134204) = [(3461, 2), (3462, 2), (3463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum046 (mem017 Elkies28.K28R017.datum046 hm0) ⟨3461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum047 (mem017 Elkies28.K28R017.datum047 hm1) ⟨3462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum048 (mem017 Elkies28.K28R017.datum048 hm2) ⟨3463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134204

namespace Row134205
local instance : Fact (Nat.Prime 32911) := ⟨Elkies28.K28R017.datum049.prime⟩
noncomputable def split : SplitData 32911 where
  t0 := Elkies28.K28R017.datum049.translatedRoot
  t1 := Elkies28.K28R017.datum050.translatedRoot
  t2 := Elkies28.K28R017.datum051.translatedRoot
  exponent := Elkies28.K28R017.datum049.exponent
  root0 := Elkies28.K28R017.datum049.root
  root1 := Elkies28.K28R017.datum050.root
  root2 := Elkies28.K28R017.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3464, by decide⟩ ⟨3465, by decide⟩ ⟨3466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134205) = [(3464, 2), (3465, 2), (3466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum049 (mem017 Elkies28.K28R017.datum049 hm0) ⟨3464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum050 (mem017 Elkies28.K28R017.datum050 hm1) ⟨3465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum051 (mem017 Elkies28.K28R017.datum051 hm2) ⟨3466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134205

namespace Row134206
local instance : Fact (Nat.Prime 32941) := ⟨Elkies28.K28R017.datum053.prime⟩
noncomputable def split : SplitData 32941 where
  t0 := Elkies28.K28R017.datum053.translatedRoot
  t1 := Elkies28.K28R017.datum054.translatedRoot
  t2 := Elkies28.K28R017.datum055.translatedRoot
  exponent := Elkies28.K28R017.datum053.exponent
  root0 := Elkies28.K28R017.datum053.root
  root1 := Elkies28.K28R017.datum054.root
  root2 := Elkies28.K28R017.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3468, by decide⟩ ⟨3469, by decide⟩ ⟨3470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134206) = [(3468, 2), (3469, 2), (3470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum053 (mem017 Elkies28.K28R017.datum053 hm0) ⟨3468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum054 (mem017 Elkies28.K28R017.datum054 hm1) ⟨3469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum055 (mem017 Elkies28.K28R017.datum055 hm2) ⟨3470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134206

namespace Row134207
local instance : Fact (Nat.Prime 32957) := ⟨Elkies28.K28R017.datum056.prime⟩
noncomputable def split : SplitData 32957 where
  t0 := Elkies28.K28R017.datum056.translatedRoot
  t1 := Elkies28.K28R017.datum057.translatedRoot
  t2 := Elkies28.K28R017.datum058.translatedRoot
  exponent := Elkies28.K28R017.datum056.exponent
  root0 := Elkies28.K28R017.datum056.root
  root1 := Elkies28.K28R017.datum057.root
  root2 := Elkies28.K28R017.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3471, by decide⟩ ⟨3472, by decide⟩ ⟨3473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134207) = [(3471, 2), (3472, 2), (3473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum056 (mem017 Elkies28.K28R017.datum056 hm0) ⟨3471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum057 (mem017 Elkies28.K28R017.datum057 hm1) ⟨3472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum058 (mem017 Elkies28.K28R017.datum058 hm2) ⟨3473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134207

namespace Row134208
local instance : Fact (Nat.Prime 33071) := ⟨Elkies28.K28R017.datum067.prime⟩
noncomputable def split : SplitData 33071 where
  t0 := Elkies28.K28R017.datum067.translatedRoot
  t1 := Elkies28.K28R017.datum068.translatedRoot
  t2 := Elkies28.K28R017.datum069.translatedRoot
  exponent := Elkies28.K28R017.datum067.exponent
  root0 := Elkies28.K28R017.datum067.root
  root1 := Elkies28.K28R017.datum068.root
  root2 := Elkies28.K28R017.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3482, by decide⟩ ⟨3483, by decide⟩ ⟨3484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134208) = [(3482, 2), (3483, 2), (3484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum067 (mem017 Elkies28.K28R017.datum067 hm0) ⟨3482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum068 (mem017 Elkies28.K28R017.datum068 hm1) ⟨3483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum069 (mem017 Elkies28.K28R017.datum069 hm2) ⟨3484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134208

namespace Row134209
local instance : Fact (Nat.Prime 33091) := ⟨Elkies28.K28R017.datum070.prime⟩
noncomputable def split : SplitData 33091 where
  t0 := Elkies28.K28R017.datum070.translatedRoot
  t1 := Elkies28.K28R017.datum071.translatedRoot
  t2 := Elkies28.K28R017.datum072.translatedRoot
  exponent := Elkies28.K28R017.datum070.exponent
  root0 := Elkies28.K28R017.datum070.root
  root1 := Elkies28.K28R017.datum071.root
  root2 := Elkies28.K28R017.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3485, by decide⟩ ⟨3486, by decide⟩ ⟨3487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134209) = [(3485, 2), (3486, 2), (3487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum070 (mem017 Elkies28.K28R017.datum070 hm0) ⟨3485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum071 (mem017 Elkies28.K28R017.datum071 hm1) ⟨3486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum072 (mem017 Elkies28.K28R017.datum072 hm2) ⟨3487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134209

namespace Row134210
local instance : Fact (Nat.Prime 33107) := ⟨Elkies28.K28R017.datum073.prime⟩
noncomputable def split : SplitData 33107 where
  t0 := Elkies28.K28R017.datum073.translatedRoot
  t1 := Elkies28.K28R017.datum074.translatedRoot
  t2 := Elkies28.K28R017.datum075.translatedRoot
  exponent := Elkies28.K28R017.datum073.exponent
  root0 := Elkies28.K28R017.datum073.root
  root1 := Elkies28.K28R017.datum074.root
  root2 := Elkies28.K28R017.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3488, by decide⟩ ⟨3489, by decide⟩ ⟨3490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134210) = [(3488, 2), (3489, 2), (3490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum073 (mem017 Elkies28.K28R017.datum073 hm0) ⟨3488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum074 (mem017 Elkies28.K28R017.datum074 hm1) ⟨3489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum075 (mem017 Elkies28.K28R017.datum075 hm2) ⟨3490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134210

namespace Row134211
local instance : Fact (Nat.Prime 33287) := ⟨Elkies28.K28R017.datum082.prime⟩
noncomputable def split : SplitData 33287 where
  t0 := Elkies28.K28R017.datum082.translatedRoot
  t1 := Elkies28.K28R017.datum083.translatedRoot
  t2 := Elkies28.K28R017.datum084.translatedRoot
  exponent := Elkies28.K28R017.datum082.exponent
  root0 := Elkies28.K28R017.datum082.root
  root1 := Elkies28.K28R017.datum083.root
  root2 := Elkies28.K28R017.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3497, by decide⟩ ⟨3498, by decide⟩ ⟨3499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134211) = [(3497, 2), (3498, 2), (3499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum082 (mem017 Elkies28.K28R017.datum082 hm0) ⟨3497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum083 (mem017 Elkies28.K28R017.datum083 hm1) ⟨3498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum084 (mem017 Elkies28.K28R017.datum084 hm2) ⟨3499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134211

namespace Row134212
local instance : Fact (Nat.Prime 33289) := ⟨Elkies28.K28R017.datum085.prime⟩
noncomputable def split : SplitData 33289 where
  t0 := Elkies28.K28R017.datum085.translatedRoot
  t1 := Elkies28.K28R017.datum086.translatedRoot
  t2 := Elkies28.K28R017.datum087.translatedRoot
  exponent := Elkies28.K28R017.datum085.exponent
  root0 := Elkies28.K28R017.datum085.root
  root1 := Elkies28.K28R017.datum086.root
  root2 := Elkies28.K28R017.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3500, by decide⟩ ⟨3501, by decide⟩ ⟨3502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134212) = [(3500, 2), (3501, 2), (3502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum085 (mem017 Elkies28.K28R017.datum085 hm0) ⟨3500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum086 (mem017 Elkies28.K28R017.datum086 hm1) ⟨3501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum087 (mem017 Elkies28.K28R017.datum087 hm2) ⟨3502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134212

namespace Row134213
local instance : Fact (Nat.Prime 33377) := ⟨Elkies28.K28R017.datum095.prime⟩
noncomputable def split : SplitData 33377 where
  t0 := Elkies28.K28R017.datum095.translatedRoot
  t1 := Elkies28.K28R017.datum096.translatedRoot
  t2 := Elkies28.K28R017.datum097.translatedRoot
  exponent := Elkies28.K28R017.datum095.exponent
  root0 := Elkies28.K28R017.datum095.root
  root1 := Elkies28.K28R017.datum096.root
  root2 := Elkies28.K28R017.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3510, by decide⟩ ⟨3511, by decide⟩ ⟨3512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134213) = [(3510, 2), (3511, 2), (3512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum095 (mem017 Elkies28.K28R017.datum095 hm0) ⟨3510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum096 (mem017 Elkies28.K28R017.datum096 hm1) ⟨3511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum097 (mem017 Elkies28.K28R017.datum097 hm2) ⟨3512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134213

namespace Row134214
local instance : Fact (Nat.Prime 33391) := ⟨Elkies28.K28R017.datum098.prime⟩
noncomputable def split : SplitData 33391 where
  t0 := Elkies28.K28R017.datum098.translatedRoot
  t1 := Elkies28.K28R017.datum099.translatedRoot
  t2 := Elkies28.K28R017.datum100.translatedRoot
  exponent := Elkies28.K28R017.datum098.exponent
  root0 := Elkies28.K28R017.datum098.root
  root1 := Elkies28.K28R017.datum099.root
  root2 := Elkies28.K28R017.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3513, by decide⟩ ⟨3514, by decide⟩ ⟨3515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134214) = [(3513, 2), (3514, 2), (3515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum098 (mem017 Elkies28.K28R017.datum098 hm0) ⟨3513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum099 (mem017 Elkies28.K28R017.datum099 hm1) ⟨3514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum100 (mem017 Elkies28.K28R017.datum100 hm2) ⟨3515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134214

namespace Row134215
local instance : Fact (Nat.Prime 33581) := ⟨Elkies28.K28R017.datum112.prime⟩
noncomputable def split : SplitData 33581 where
  t0 := Elkies28.K28R017.datum112.translatedRoot
  t1 := Elkies28.K28R017.datum113.translatedRoot
  t2 := Elkies28.K28R017.datum114.translatedRoot
  exponent := Elkies28.K28R017.datum112.exponent
  root0 := Elkies28.K28R017.datum112.root
  root1 := Elkies28.K28R017.datum113.root
  root2 := Elkies28.K28R017.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3527, by decide⟩ ⟨3528, by decide⟩ ⟨3529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134215) = [(3527, 2), (3528, 2), (3529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum112 (mem017 Elkies28.K28R017.datum112 hm0) ⟨3527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum113 (mem017 Elkies28.K28R017.datum113 hm1) ⟨3528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum114 (mem017 Elkies28.K28R017.datum114 hm2) ⟨3529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134215

namespace Row134216
local instance : Fact (Nat.Prime 33589) := ⟨Elkies28.K28R017.datum115.prime⟩
noncomputable def split : SplitData 33589 where
  t0 := Elkies28.K28R017.datum115.translatedRoot
  t1 := Elkies28.K28R017.datum116.translatedRoot
  t2 := Elkies28.K28R017.datum117.translatedRoot
  exponent := Elkies28.K28R017.datum115.exponent
  root0 := Elkies28.K28R017.datum115.root
  root1 := Elkies28.K28R017.datum116.root
  root2 := Elkies28.K28R017.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3530, by decide⟩ ⟨3531, by decide⟩ ⟨3532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134216) = [(3530, 2), (3531, 2), (3532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum115 (mem017 Elkies28.K28R017.datum115 hm0) ⟨3530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum116 (mem017 Elkies28.K28R017.datum116 hm1) ⟨3531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum117 (mem017 Elkies28.K28R017.datum117 hm2) ⟨3532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134216

namespace Row134217
local instance : Fact (Nat.Prime 33599) := ⟨Elkies28.K28R017.datum118.prime⟩
noncomputable def split : SplitData 33599 where
  t0 := Elkies28.K28R017.datum118.translatedRoot
  t1 := Elkies28.K28R017.datum119.translatedRoot
  t2 := Elkies28.K28R017.datum120.translatedRoot
  exponent := Elkies28.K28R017.datum118.exponent
  root0 := Elkies28.K28R017.datum118.root
  root1 := Elkies28.K28R017.datum119.root
  root2 := Elkies28.K28R017.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3533, by decide⟩ ⟨3534, by decide⟩ ⟨3535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134217) = [(3533, 2), (3534, 2), (3535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum118 (mem017 Elkies28.K28R017.datum118 hm0) ⟨3533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum119 (mem017 Elkies28.K28R017.datum119 hm1) ⟨3534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum120 (mem017 Elkies28.K28R017.datum120 hm2) ⟨3535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134217

namespace Row134218
local instance : Fact (Nat.Prime 33613) := ⟨Elkies28.K28R017.datum122.prime⟩
noncomputable def split : SplitData 33613 where
  t0 := Elkies28.K28R017.datum122.translatedRoot
  t1 := Elkies28.K28R017.datum123.translatedRoot
  t2 := Elkies28.K28R017.datum124.translatedRoot
  exponent := Elkies28.K28R017.datum122.exponent
  root0 := Elkies28.K28R017.datum122.root
  root1 := Elkies28.K28R017.datum123.root
  root2 := Elkies28.K28R017.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3537, by decide⟩ ⟨3538, by decide⟩ ⟨3539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134218) = [(3537, 2), (3538, 2), (3539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum122 (mem017 Elkies28.K28R017.datum122 hm0) ⟨3537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum123 (mem017 Elkies28.K28R017.datum123 hm1) ⟨3538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum124 (mem017 Elkies28.K28R017.datum124 hm2) ⟨3539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134218

namespace Row134219
local instance : Fact (Nat.Prime 33617) := ⟨Elkies28.K28R017.datum125.prime⟩
noncomputable def split : SplitData 33617 where
  t0 := Elkies28.K28R017.datum125.translatedRoot
  t1 := Elkies28.K28R017.datum126.translatedRoot
  t2 := Elkies28.K28R017.datum127.translatedRoot
  exponent := Elkies28.K28R017.datum125.exponent
  root0 := Elkies28.K28R017.datum125.root
  root1 := Elkies28.K28R017.datum126.root
  root2 := Elkies28.K28R017.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3540, by decide⟩ ⟨3541, by decide⟩ ⟨3542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134219) = [(3540, 2), (3541, 2), (3542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum125 (mem017 Elkies28.K28R017.datum125 hm0) ⟨3540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum126 (mem017 Elkies28.K28R017.datum126 hm1) ⟨3541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum127 (mem017 Elkies28.K28R017.datum127 hm2) ⟨3542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134219

namespace Row134220
local instance : Fact (Nat.Prime 33629) := ⟨Elkies28.K28R017.datum130.prime⟩
noncomputable def split : SplitData 33629 where
  t0 := Elkies28.K28R017.datum130.translatedRoot
  t1 := Elkies28.K28R017.datum131.translatedRoot
  t2 := Elkies28.K28R017.datum132.translatedRoot
  exponent := Elkies28.K28R017.datum130.exponent
  root0 := Elkies28.K28R017.datum130.root
  root1 := Elkies28.K28R017.datum131.root
  root2 := Elkies28.K28R017.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3545, by decide⟩ ⟨3546, by decide⟩ ⟨3547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134220) = [(3545, 2), (3546, 2), (3547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum130 (mem017 Elkies28.K28R017.datum130 hm0) ⟨3545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum131 (mem017 Elkies28.K28R017.datum131 hm1) ⟨3546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum132 (mem017 Elkies28.K28R017.datum132 hm2) ⟨3547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134220

namespace Row134221
local instance : Fact (Nat.Prime 33767) := ⟨Elkies28.K28R017.datum143.prime⟩
noncomputable def split : SplitData 33767 where
  t0 := Elkies28.K28R017.datum143.translatedRoot
  t1 := Elkies28.K28R017.datum144.translatedRoot
  t2 := Elkies28.K28R017.datum145.translatedRoot
  exponent := Elkies28.K28R017.datum143.exponent
  root0 := Elkies28.K28R017.datum143.root
  root1 := Elkies28.K28R017.datum144.root
  root2 := Elkies28.K28R017.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3558, by decide⟩ ⟨3559, by decide⟩ ⟨3560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134221) = [(3558, 2), (3559, 2), (3560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum143 (mem017 Elkies28.K28R017.datum143 hm0) ⟨3558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum144 (mem017 Elkies28.K28R017.datum144 hm1) ⟨3559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum145 (mem017 Elkies28.K28R017.datum145 hm2) ⟨3560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134221

namespace Row134222
local instance : Fact (Nat.Prime 33809) := ⟨Elkies28.K28R017.datum148.prime⟩
noncomputable def split : SplitData 33809 where
  t0 := Elkies28.K28R017.datum148.translatedRoot
  t1 := Elkies28.K28R017.datum149.translatedRoot
  t2 := Elkies28.K28R017.datum150.translatedRoot
  exponent := Elkies28.K28R017.datum148.exponent
  root0 := Elkies28.K28R017.datum148.root
  root1 := Elkies28.K28R017.datum149.root
  root2 := Elkies28.K28R017.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3563, by decide⟩ ⟨3564, by decide⟩ ⟨3565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134222) = [(3563, 2), (3564, 2), (3565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum148 (mem017 Elkies28.K28R017.datum148 hm0) ⟨3563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum149 (mem017 Elkies28.K28R017.datum149 hm1) ⟨3564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum150 (mem017 Elkies28.K28R017.datum150 hm2) ⟨3565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134222

namespace Row134223
local instance : Fact (Nat.Prime 33871) := ⟨Elkies28.K28R017.datum155.prime⟩
noncomputable def split : SplitData 33871 where
  t0 := Elkies28.K28R017.datum155.translatedRoot
  t1 := Elkies28.K28R017.datum156.translatedRoot
  t2 := Elkies28.K28R017.datum157.translatedRoot
  exponent := Elkies28.K28R017.datum155.exponent
  root0 := Elkies28.K28R017.datum155.root
  root1 := Elkies28.K28R017.datum156.root
  root2 := Elkies28.K28R017.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3570, by decide⟩ ⟨3571, by decide⟩ ⟨3572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134223) = [(3570, 2), (3571, 2), (3572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum155 (mem017 Elkies28.K28R017.datum155 hm0) ⟨3570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum156 (mem017 Elkies28.K28R017.datum156 hm1) ⟨3571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum157 (mem017 Elkies28.K28R017.datum157 hm2) ⟨3572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134223

namespace Row134224
local instance : Fact (Nat.Prime 33937) := ⟨Elkies28.K28R017.datum162.prime⟩
noncomputable def split : SplitData 33937 where
  t0 := Elkies28.K28R017.datum162.translatedRoot
  t1 := Elkies28.K28R017.datum163.translatedRoot
  t2 := Elkies28.K28R017.datum164.translatedRoot
  exponent := Elkies28.K28R017.datum162.exponent
  root0 := Elkies28.K28R017.datum162.root
  root1 := Elkies28.K28R017.datum163.root
  root2 := Elkies28.K28R017.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3577, by decide⟩ ⟨3578, by decide⟩ ⟨3579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134224) = [(3577, 2), (3578, 2), (3579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum162 (mem017 Elkies28.K28R017.datum162 hm0) ⟨3577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum163 (mem017 Elkies28.K28R017.datum163 hm1) ⟨3578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum164 (mem017 Elkies28.K28R017.datum164 hm2) ⟨3579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134224

namespace Row134225
local instance : Fact (Nat.Prime 33967) := ⟨Elkies28.K28R017.datum167.prime⟩
noncomputable def split : SplitData 33967 where
  t0 := Elkies28.K28R017.datum167.translatedRoot
  t1 := Elkies28.K28R017.datum168.translatedRoot
  t2 := Elkies28.K28R017.datum169.translatedRoot
  exponent := Elkies28.K28R017.datum167.exponent
  root0 := Elkies28.K28R017.datum167.root
  root1 := Elkies28.K28R017.datum168.root
  root2 := Elkies28.K28R017.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3582, by decide⟩ ⟨3583, by decide⟩ ⟨3584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134225) = [(3582, 2), (3583, 2), (3584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum167 (mem017 Elkies28.K28R017.datum167 hm0) ⟨3582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum168 (mem017 Elkies28.K28R017.datum168 hm1) ⟨3583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum169 (mem017 Elkies28.K28R017.datum169 hm2) ⟨3584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134225

namespace Row134226
local instance : Fact (Nat.Prime 33997) := ⟨Elkies28.K28R017.datum170.prime⟩
noncomputable def split : SplitData 33997 where
  t0 := Elkies28.K28R017.datum170.translatedRoot
  t1 := Elkies28.K28R017.datum171.translatedRoot
  t2 := Elkies28.K28R017.datum172.translatedRoot
  exponent := Elkies28.K28R017.datum170.exponent
  root0 := Elkies28.K28R017.datum170.root
  root1 := Elkies28.K28R017.datum171.root
  root2 := Elkies28.K28R017.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3585, by decide⟩ ⟨3586, by decide⟩ ⟨3587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134226) = [(3585, 2), (3586, 2), (3587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum170 (mem017 Elkies28.K28R017.datum170 hm0) ⟨3585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum171 (mem017 Elkies28.K28R017.datum171 hm1) ⟨3586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum172 (mem017 Elkies28.K28R017.datum172 hm2) ⟨3587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134226

namespace Row134227
local instance : Fact (Nat.Prime 34171) := ⟨Elkies28.K28R017.datum179.prime⟩
noncomputable def split : SplitData 34171 where
  t0 := Elkies28.K28R017.datum179.translatedRoot
  t1 := Elkies28.K28R017.datum180.translatedRoot
  t2 := Elkies28.K28R017.datum181.translatedRoot
  exponent := Elkies28.K28R017.datum179.exponent
  root0 := Elkies28.K28R017.datum179.root
  root1 := Elkies28.K28R017.datum180.root
  root2 := Elkies28.K28R017.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3594, by decide⟩ ⟨3595, by decide⟩ ⟨3596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134227) = [(3594, 2), (3595, 2), (3596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum179 (mem017 Elkies28.K28R017.datum179 hm0) ⟨3594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum180 (mem017 Elkies28.K28R017.datum180 hm1) ⟨3595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum181 (mem017 Elkies28.K28R017.datum181 hm2) ⟨3596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134227

namespace Row134228
local instance : Fact (Nat.Prime 34217) := ⟨Elkies28.K28R017.datum184.prime⟩
noncomputable def split : SplitData 34217 where
  t0 := Elkies28.K28R017.datum184.translatedRoot
  t1 := Elkies28.K28R017.datum185.translatedRoot
  t2 := Elkies28.K28R017.datum186.translatedRoot
  exponent := Elkies28.K28R017.datum184.exponent
  root0 := Elkies28.K28R017.datum184.root
  root1 := Elkies28.K28R017.datum185.root
  root2 := Elkies28.K28R017.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3599, by decide⟩ ⟨3600, by decide⟩ ⟨3601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134228) = [(3599, 2), (3600, 2), (3601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ Elkies28.K28C017.rawData := by simp [Elkies28.K28C017.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum184 (mem017 Elkies28.K28R017.datum184 hm0) ⟨3599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum185 (mem018 Elkies28.K28R017.datum185 hm1) ⟨3600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum186 (mem018 Elkies28.K28R017.datum186 hm2) ⟨3601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134228

namespace Row134229
local instance : Fact (Nat.Prime 34231) := ⟨Elkies28.K28R017.datum187.prime⟩
noncomputable def split : SplitData 34231 where
  t0 := Elkies28.K28R017.datum187.translatedRoot
  t1 := Elkies28.K28R017.datum188.translatedRoot
  t2 := Elkies28.K28R017.datum189.translatedRoot
  exponent := Elkies28.K28R017.datum187.exponent
  root0 := Elkies28.K28R017.datum187.root
  root1 := Elkies28.K28R017.datum188.root
  root2 := Elkies28.K28R017.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3602, by decide⟩ ⟨3603, by decide⟩ ⟨3604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134229) = [(3602, 2), (3603, 2), (3604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum187 (mem018 Elkies28.K28R017.datum187 hm0) ⟨3602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum188 (mem018 Elkies28.K28R017.datum188 hm1) ⟨3603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum189 (mem018 Elkies28.K28R017.datum189 hm2) ⟨3604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134229

namespace Row134230
local instance : Fact (Nat.Prime 34253) := ⟨Elkies28.K28R017.datum190.prime⟩
noncomputable def split : SplitData 34253 where
  t0 := Elkies28.K28R017.datum190.translatedRoot
  t1 := Elkies28.K28R017.datum191.translatedRoot
  t2 := Elkies28.K28R017.datum192.translatedRoot
  exponent := Elkies28.K28R017.datum190.exponent
  root0 := Elkies28.K28R017.datum190.root
  root1 := Elkies28.K28R017.datum191.root
  root2 := Elkies28.K28R017.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3605, by decide⟩ ⟨3606, by decide⟩ ⟨3607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134230) = [(3605, 2), (3606, 2), (3607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum190 (mem018 Elkies28.K28R017.datum190 hm0) ⟨3605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum191 (mem018 Elkies28.K28R017.datum191 hm1) ⟨3606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum192 (mem018 Elkies28.K28R017.datum192 hm2) ⟨3607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134230

namespace Row134231
local instance : Fact (Nat.Prime 34273) := ⟨Elkies28.K28R017.datum195.prime⟩
noncomputable def split : SplitData 34273 where
  t0 := Elkies28.K28R017.datum195.translatedRoot
  t1 := Elkies28.K28R017.datum196.translatedRoot
  t2 := Elkies28.K28R017.datum197.translatedRoot
  exponent := Elkies28.K28R017.datum195.exponent
  root0 := Elkies28.K28R017.datum195.root
  root1 := Elkies28.K28R017.datum196.root
  root2 := Elkies28.K28R017.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3610, by decide⟩ ⟨3611, by decide⟩ ⟨3612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134231) = [(3610, 2), (3611, 2), (3612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum195 (mem018 Elkies28.K28R017.datum195 hm0) ⟨3610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum196 (mem018 Elkies28.K28R017.datum196 hm1) ⟨3611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum197 (mem018 Elkies28.K28R017.datum197 hm2) ⟨3612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134231

namespace Row134232
local instance : Fact (Nat.Prime 34283) := ⟨Elkies28.K28R017.datum198.prime⟩
noncomputable def split : SplitData 34283 where
  t0 := Elkies28.K28R017.datum198.translatedRoot
  t1 := Elkies28.K28R017.datum199.translatedRoot
  t2 := Elkies28.K28R018.datum000.translatedRoot
  exponent := Elkies28.K28R017.datum198.exponent
  root0 := Elkies28.K28R017.datum198.root
  root1 := Elkies28.K28R017.datum199.root
  root2 := Elkies28.K28R018.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3613, by decide⟩ ⟨3614, by decide⟩ ⟨3615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134232) = [(3613, 2), (3614, 2), (3615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R017.datum198 (mem018 Elkies28.K28R017.datum198 hm0) ⟨3613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R017.datum199 (mem018 Elkies28.K28R017.datum199 hm1) ⟨3614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum000 (mem018 Elkies28.K28R018.datum000 hm2) ⟨3615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134232

namespace Row134233
local instance : Fact (Nat.Prime 34313) := ⟨Elkies28.K28R018.datum002.prime⟩
noncomputable def split : SplitData 34313 where
  t0 := Elkies28.K28R018.datum002.translatedRoot
  t1 := Elkies28.K28R018.datum003.translatedRoot
  t2 := Elkies28.K28R018.datum004.translatedRoot
  exponent := Elkies28.K28R018.datum002.exponent
  root0 := Elkies28.K28R018.datum002.root
  root1 := Elkies28.K28R018.datum003.root
  root2 := Elkies28.K28R018.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3617, by decide⟩ ⟨3618, by decide⟩ ⟨3619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134233) = [(3617, 2), (3618, 2), (3619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum002 (mem018 Elkies28.K28R018.datum002 hm0) ⟨3617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum003 (mem018 Elkies28.K28R018.datum003 hm1) ⟨3618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum004 (mem018 Elkies28.K28R018.datum004 hm2) ⟨3619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134233

namespace Row134234
local instance : Fact (Nat.Prime 34319) := ⟨Elkies28.K28R018.datum005.prime⟩
noncomputable def split : SplitData 34319 where
  t0 := Elkies28.K28R018.datum005.translatedRoot
  t1 := Elkies28.K28R018.datum006.translatedRoot
  t2 := Elkies28.K28R018.datum007.translatedRoot
  exponent := Elkies28.K28R018.datum005.exponent
  root0 := Elkies28.K28R018.datum005.root
  root1 := Elkies28.K28R018.datum006.root
  root2 := Elkies28.K28R018.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3620, by decide⟩ ⟨3621, by decide⟩ ⟨3622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134234) = [(3620, 2), (3621, 2), (3622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum005 (mem018 Elkies28.K28R018.datum005 hm0) ⟨3620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum006 (mem018 Elkies28.K28R018.datum006 hm1) ⟨3621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum007 (mem018 Elkies28.K28R018.datum007 hm2) ⟨3622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134234

namespace Row134235
local instance : Fact (Nat.Prime 34351) := ⟨Elkies28.K28R018.datum008.prime⟩
noncomputable def split : SplitData 34351 where
  t0 := Elkies28.K28R018.datum008.translatedRoot
  t1 := Elkies28.K28R018.datum009.translatedRoot
  t2 := Elkies28.K28R018.datum010.translatedRoot
  exponent := Elkies28.K28R018.datum008.exponent
  root0 := Elkies28.K28R018.datum008.root
  root1 := Elkies28.K28R018.datum009.root
  root2 := Elkies28.K28R018.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3623, by decide⟩ ⟨3624, by decide⟩ ⟨3625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134235) = [(3623, 2), (3624, 2), (3625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum008 (mem018 Elkies28.K28R018.datum008 hm0) ⟨3623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum009 (mem018 Elkies28.K28R018.datum009 hm1) ⟨3624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum010 (mem018 Elkies28.K28R018.datum010 hm2) ⟨3625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134235

namespace Row134236
local instance : Fact (Nat.Prime 34367) := ⟨Elkies28.K28R018.datum012.prime⟩
noncomputable def split : SplitData 34367 where
  t0 := Elkies28.K28R018.datum012.translatedRoot
  t1 := Elkies28.K28R018.datum013.translatedRoot
  t2 := Elkies28.K28R018.datum014.translatedRoot
  exponent := Elkies28.K28R018.datum012.exponent
  root0 := Elkies28.K28R018.datum012.root
  root1 := Elkies28.K28R018.datum013.root
  root2 := Elkies28.K28R018.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3627, by decide⟩ ⟨3628, by decide⟩ ⟨3629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134236) = [(3627, 2), (3628, 2), (3629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum012 (mem018 Elkies28.K28R018.datum012 hm0) ⟨3627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum013 (mem018 Elkies28.K28R018.datum013 hm1) ⟨3628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum014 (mem018 Elkies28.K28R018.datum014 hm2) ⟨3629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134236

namespace Row134237
local instance : Fact (Nat.Prime 34457) := ⟨Elkies28.K28R018.datum017.prime⟩
noncomputable def split : SplitData 34457 where
  t0 := Elkies28.K28R018.datum017.translatedRoot
  t1 := Elkies28.K28R018.datum018.translatedRoot
  t2 := Elkies28.K28R018.datum019.translatedRoot
  exponent := Elkies28.K28R018.datum017.exponent
  root0 := Elkies28.K28R018.datum017.root
  root1 := Elkies28.K28R018.datum018.root
  root2 := Elkies28.K28R018.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3632, by decide⟩ ⟨3633, by decide⟩ ⟨3634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134237) = [(3632, 2), (3633, 2), (3634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum017 (mem018 Elkies28.K28R018.datum017 hm0) ⟨3632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum018 (mem018 Elkies28.K28R018.datum018 hm1) ⟨3633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum019 (mem018 Elkies28.K28R018.datum019 hm2) ⟨3634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134237

namespace Row134238
local instance : Fact (Nat.Prime 34501) := ⟨Elkies28.K28R018.datum023.prime⟩
noncomputable def split : SplitData 34501 where
  t0 := Elkies28.K28R018.datum023.translatedRoot
  t1 := Elkies28.K28R018.datum024.translatedRoot
  t2 := Elkies28.K28R018.datum025.translatedRoot
  exponent := Elkies28.K28R018.datum023.exponent
  root0 := Elkies28.K28R018.datum023.root
  root1 := Elkies28.K28R018.datum024.root
  root2 := Elkies28.K28R018.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3638, by decide⟩ ⟨3639, by decide⟩ ⟨3640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134238) = [(3638, 2), (3639, 2), (3640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum023 (mem018 Elkies28.K28R018.datum023 hm0) ⟨3638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum024 (mem018 Elkies28.K28R018.datum024 hm1) ⟨3639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum025 (mem018 Elkies28.K28R018.datum025 hm2) ⟨3640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134238

namespace Row134239
local instance : Fact (Nat.Prime 34549) := ⟨Elkies28.K28R018.datum028.prime⟩
noncomputable def split : SplitData 34549 where
  t0 := Elkies28.K28R018.datum028.translatedRoot
  t1 := Elkies28.K28R018.datum029.translatedRoot
  t2 := Elkies28.K28R018.datum030.translatedRoot
  exponent := Elkies28.K28R018.datum028.exponent
  root0 := Elkies28.K28R018.datum028.root
  root1 := Elkies28.K28R018.datum029.root
  root2 := Elkies28.K28R018.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3643, by decide⟩ ⟨3644, by decide⟩ ⟨3645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134239) = [(3643, 2), (3644, 2), (3645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum028 (mem018 Elkies28.K28R018.datum028 hm0) ⟨3643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum029 (mem018 Elkies28.K28R018.datum029 hm1) ⟨3644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum030 (mem018 Elkies28.K28R018.datum030 hm2) ⟨3645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134239

namespace Row134240
local instance : Fact (Nat.Prime 34603) := ⟨Elkies28.K28R018.datum034.prime⟩
noncomputable def split : SplitData 34603 where
  t0 := Elkies28.K28R018.datum034.translatedRoot
  t1 := Elkies28.K28R018.datum035.translatedRoot
  t2 := Elkies28.K28R018.datum036.translatedRoot
  exponent := Elkies28.K28R018.datum034.exponent
  root0 := Elkies28.K28R018.datum034.root
  root1 := Elkies28.K28R018.datum035.root
  root2 := Elkies28.K28R018.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3649, by decide⟩ ⟨3650, by decide⟩ ⟨3651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134240) = [(3649, 2), (3650, 2), (3651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum034 (mem018 Elkies28.K28R018.datum034 hm0) ⟨3649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum035 (mem018 Elkies28.K28R018.datum035 hm1) ⟨3650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum036 (mem018 Elkies28.K28R018.datum036 hm2) ⟨3651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134240

namespace Row134241
local instance : Fact (Nat.Prime 34721) := ⟨Elkies28.K28R018.datum043.prime⟩
noncomputable def split : SplitData 34721 where
  t0 := Elkies28.K28R018.datum043.translatedRoot
  t1 := Elkies28.K28R018.datum044.translatedRoot
  t2 := Elkies28.K28R018.datum045.translatedRoot
  exponent := Elkies28.K28R018.datum043.exponent
  root0 := Elkies28.K28R018.datum043.root
  root1 := Elkies28.K28R018.datum044.root
  root2 := Elkies28.K28R018.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3658, by decide⟩ ⟨3659, by decide⟩ ⟨3660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134241) = [(3658, 2), (3659, 2), (3660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum043 (mem018 Elkies28.K28R018.datum043 hm0) ⟨3658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum044 (mem018 Elkies28.K28R018.datum044 hm1) ⟨3659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum045 (mem018 Elkies28.K28R018.datum045 hm2) ⟨3660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134241

namespace Row134242
local instance : Fact (Nat.Prime 34729) := ⟨Elkies28.K28R018.datum046.prime⟩
noncomputable def split : SplitData 34729 where
  t0 := Elkies28.K28R018.datum046.translatedRoot
  t1 := Elkies28.K28R018.datum047.translatedRoot
  t2 := Elkies28.K28R018.datum048.translatedRoot
  exponent := Elkies28.K28R018.datum046.exponent
  root0 := Elkies28.K28R018.datum046.root
  root1 := Elkies28.K28R018.datum047.root
  root2 := Elkies28.K28R018.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3661, by decide⟩ ⟨3662, by decide⟩ ⟨3663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134242) = [(3661, 2), (3662, 2), (3663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum046 (mem018 Elkies28.K28R018.datum046 hm0) ⟨3661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum047 (mem018 Elkies28.K28R018.datum047 hm1) ⟨3662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum048 (mem018 Elkies28.K28R018.datum048 hm2) ⟨3663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134242

namespace Row134243
local instance : Fact (Nat.Prime 34747) := ⟨Elkies28.K28R018.datum049.prime⟩
noncomputable def split : SplitData 34747 where
  t0 := Elkies28.K28R018.datum049.translatedRoot
  t1 := Elkies28.K28R018.datum050.translatedRoot
  t2 := Elkies28.K28R018.datum051.translatedRoot
  exponent := Elkies28.K28R018.datum049.exponent
  root0 := Elkies28.K28R018.datum049.root
  root1 := Elkies28.K28R018.datum050.root
  root2 := Elkies28.K28R018.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3664, by decide⟩ ⟨3665, by decide⟩ ⟨3666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134243) = [(3664, 2), (3665, 2), (3666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum049 (mem018 Elkies28.K28R018.datum049 hm0) ⟨3664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum050 (mem018 Elkies28.K28R018.datum050 hm1) ⟨3665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum051 (mem018 Elkies28.K28R018.datum051 hm2) ⟨3666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134243

namespace Row134244
local instance : Fact (Nat.Prime 34759) := ⟨Elkies28.K28R018.datum052.prime⟩
noncomputable def split : SplitData 34759 where
  t0 := Elkies28.K28R018.datum052.translatedRoot
  t1 := Elkies28.K28R018.datum053.translatedRoot
  t2 := Elkies28.K28R018.datum054.translatedRoot
  exponent := Elkies28.K28R018.datum052.exponent
  root0 := Elkies28.K28R018.datum052.root
  root1 := Elkies28.K28R018.datum053.root
  root2 := Elkies28.K28R018.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3667, by decide⟩ ⟨3668, by decide⟩ ⟨3669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134244) = [(3667, 2), (3668, 2), (3669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ Elkies28.K28C018.rawData := by simp [Elkies28.K28C018.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R018.datum052 (mem018 Elkies28.K28R018.datum052 hm0) ⟨3667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum053 (mem018 Elkies28.K28R018.datum053 hm1) ⟨3668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R018.datum054 (mem018 Elkies28.K28R018.datum054 hm2) ⟨3669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134244

def part000 : List (Fin 149155) := [rowFin 134145, rowFin 134146, rowFin 134147, rowFin 134148, rowFin 134149, rowFin 134150, rowFin 134151, rowFin 134152, rowFin 134153, rowFin 134154]

def part001 : List (Fin 149155) := [rowFin 134155, rowFin 134156, rowFin 134157, rowFin 134158, rowFin 134159, rowFin 134160, rowFin 134161, rowFin 134162, rowFin 134163, rowFin 134164]

def part002 : List (Fin 149155) := [rowFin 134165, rowFin 134166, rowFin 134167, rowFin 134168, rowFin 134169, rowFin 134170, rowFin 134171, rowFin 134172, rowFin 134173, rowFin 134174]

def part003 : List (Fin 149155) := [rowFin 134175, rowFin 134176, rowFin 134177, rowFin 134178, rowFin 134179, rowFin 134180, rowFin 134181, rowFin 134182, rowFin 134183, rowFin 134184]

def part004 : List (Fin 149155) := [rowFin 134185, rowFin 134186, rowFin 134187, rowFin 134188, rowFin 134189, rowFin 134190, rowFin 134191, rowFin 134192, rowFin 134193, rowFin 134194]

def part005 : List (Fin 149155) := [rowFin 134195, rowFin 134196, rowFin 134197, rowFin 134198, rowFin 134199, rowFin 134200, rowFin 134201, rowFin 134202, rowFin 134203, rowFin 134204]

def part006 : List (Fin 149155) := [rowFin 134205, rowFin 134206, rowFin 134207, rowFin 134208, rowFin 134209, rowFin 134210, rowFin 134211, rowFin 134212, rowFin 134213, rowFin 134214]

def part007 : List (Fin 149155) := [rowFin 134215, rowFin 134216, rowFin 134217, rowFin 134218, rowFin 134219, rowFin 134220, rowFin 134221, rowFin 134222, rowFin 134223, rowFin 134224]

def part008 : List (Fin 149155) := [rowFin 134225, rowFin 134226, rowFin 134227, rowFin 134228, rowFin 134229, rowFin 134230, rowFin 134231, rowFin 134232, rowFin 134233, rowFin 134234]

def part009 : List (Fin 149155) := [rowFin 134235, rowFin 134236, rowFin 134237, rowFin 134238, rowFin 134239, rowFin 134240, rowFin 134241, rowFin 134242, rowFin 134243, rowFin 134244]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134145.done (And.intro Row134146.done (And.intro Row134147.done (And.intro Row134148.done (And.intro Row134149.done (And.intro Row134150.done (And.intro Row134151.done (And.intro Row134152.done (And.intro Row134153.done (Row134154.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134155.done (And.intro Row134156.done (And.intro Row134157.done (And.intro Row134158.done (And.intro Row134159.done (And.intro Row134160.done (And.intro Row134161.done (And.intro Row134162.done (And.intro Row134163.done (Row134164.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134165.done (And.intro Row134166.done (And.intro Row134167.done (And.intro Row134168.done (And.intro Row134169.done (And.intro Row134170.done (And.intro Row134171.done (And.intro Row134172.done (And.intro Row134173.done (Row134174.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134175.done (And.intro Row134176.done (And.intro Row134177.done (And.intro Row134178.done (And.intro Row134179.done (And.intro Row134180.done (And.intro Row134181.done (And.intro Row134182.done (And.intro Row134183.done (Row134184.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134185.done (And.intro Row134186.done (And.intro Row134187.done (And.intro Row134188.done (And.intro Row134189.done (And.intro Row134190.done (And.intro Row134191.done (And.intro Row134192.done (And.intro Row134193.done (Row134194.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134195.done (And.intro Row134196.done (And.intro Row134197.done (And.intro Row134198.done (And.intro Row134199.done (And.intro Row134200.done (And.intro Row134201.done (And.intro Row134202.done (And.intro Row134203.done (Row134204.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134205.done (And.intro Row134206.done (And.intro Row134207.done (And.intro Row134208.done (And.intro Row134209.done (And.intro Row134210.done (And.intro Row134211.done (And.intro Row134212.done (And.intro Row134213.done (Row134214.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134215.done (And.intro Row134216.done (And.intro Row134217.done (And.intro Row134218.done (And.intro Row134219.done (And.intro Row134220.done (And.intro Row134221.done (And.intro Row134222.done (And.intro Row134223.done (Row134224.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134225.done (And.intro Row134226.done (And.intro Row134227.done (And.intro Row134228.done (And.intro Row134229.done (And.intro Row134230.done (And.intro Row134231.done (And.intro Row134232.done (And.intro Row134233.done (Row134234.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134235.done (And.intro Row134236.done (And.intro Row134237.done (And.intro Row134238.done (And.intro Row134239.done (And.intro Row134240.done (And.intro Row134241.done (And.intro Row134242.done (And.intro Row134243.done (Row134244.done)))))))))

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
end Elkies28.ScalarShards.G005
