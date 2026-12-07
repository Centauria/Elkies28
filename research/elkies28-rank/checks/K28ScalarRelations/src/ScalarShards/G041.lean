import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q016
import roots.K28Q017

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G041
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem119 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C119.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem120 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C120.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem121 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C121.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem122 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C122.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row137648
local instance : Fact (Nat.Prime 272563) := ⟨Elkies28.K28Q016.datum056.prime⟩
noncomputable def split : SplitData 272563 where
  t0 := Elkies28.K28Q016.datum056.translatedRoot
  t1 := Elkies28.K28Q016.datum057.translatedRoot
  t2 := Elkies28.K28Q016.datum058.translatedRoot
  exponent := Elkies28.K28Q016.datum056.exponent
  root0 := Elkies28.K28Q016.datum056.root
  root1 := Elkies28.K28Q016.datum057.root
  root2 := Elkies28.K28Q016.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23873, by decide⟩ ⟨23874, by decide⟩ ⟨23875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137648) = [(23873, 2), (23874, 2), (23875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum056 (mem119 Elkies28.K28Q016.datum056 hm0) ⟨23873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum057 (mem119 Elkies28.K28Q016.datum057 hm1) ⟨23874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum058 (mem119 Elkies28.K28Q016.datum058 hm2) ⟨23875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137648

namespace Row137649
local instance : Fact (Nat.Prime 272603) := ⟨Elkies28.K28Q016.datum061.prime⟩
noncomputable def split : SplitData 272603 where
  t0 := Elkies28.K28Q016.datum061.translatedRoot
  t1 := Elkies28.K28Q016.datum062.translatedRoot
  t2 := Elkies28.K28Q016.datum063.translatedRoot
  exponent := Elkies28.K28Q016.datum061.exponent
  root0 := Elkies28.K28Q016.datum061.root
  root1 := Elkies28.K28Q016.datum062.root
  root2 := Elkies28.K28Q016.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23878, by decide⟩ ⟨23879, by decide⟩ ⟨23880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137649) = [(23878, 2), (23879, 2), (23880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum061 (mem119 Elkies28.K28Q016.datum061 hm0) ⟨23878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum062 (mem119 Elkies28.K28Q016.datum062 hm1) ⟨23879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum063 (mem119 Elkies28.K28Q016.datum063 hm2) ⟨23880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137649

namespace Row137650
local instance : Fact (Nat.Prime 272759) := ⟨Elkies28.K28Q016.datum066.prime⟩
noncomputable def split : SplitData 272759 where
  t0 := Elkies28.K28Q016.datum066.translatedRoot
  t1 := Elkies28.K28Q016.datum067.translatedRoot
  t2 := Elkies28.K28Q016.datum068.translatedRoot
  exponent := Elkies28.K28Q016.datum066.exponent
  root0 := Elkies28.K28Q016.datum066.root
  root1 := Elkies28.K28Q016.datum067.root
  root2 := Elkies28.K28Q016.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23883, by decide⟩ ⟨23884, by decide⟩ ⟨23885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137650) = [(23883, 2), (23884, 2), (23885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum066 (mem119 Elkies28.K28Q016.datum066 hm0) ⟨23883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum067 (mem119 Elkies28.K28Q016.datum067 hm1) ⟨23884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum068 (mem119 Elkies28.K28Q016.datum068 hm2) ⟨23885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137650

namespace Row137651
local instance : Fact (Nat.Prime 272771) := ⟨Elkies28.K28Q016.datum070.prime⟩
noncomputable def split : SplitData 272771 where
  t0 := Elkies28.K28Q016.datum070.translatedRoot
  t1 := Elkies28.K28Q016.datum071.translatedRoot
  t2 := Elkies28.K28Q016.datum072.translatedRoot
  exponent := Elkies28.K28Q016.datum070.exponent
  root0 := Elkies28.K28Q016.datum070.root
  root1 := Elkies28.K28Q016.datum071.root
  root2 := Elkies28.K28Q016.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23887, by decide⟩ ⟨23888, by decide⟩ ⟨23889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137651) = [(23887, 2), (23888, 2), (23889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum070 (mem119 Elkies28.K28Q016.datum070 hm0) ⟨23887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum071 (mem119 Elkies28.K28Q016.datum071 hm1) ⟨23888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum072 (mem119 Elkies28.K28Q016.datum072 hm2) ⟨23889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137651

namespace Row137652
local instance : Fact (Nat.Prime 272863) := ⟨Elkies28.K28Q016.datum074.prime⟩
noncomputable def split : SplitData 272863 where
  t0 := Elkies28.K28Q016.datum074.translatedRoot
  t1 := Elkies28.K28Q016.datum075.translatedRoot
  t2 := Elkies28.K28Q016.datum076.translatedRoot
  exponent := Elkies28.K28Q016.datum074.exponent
  root0 := Elkies28.K28Q016.datum074.root
  root1 := Elkies28.K28Q016.datum075.root
  root2 := Elkies28.K28Q016.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23891, by decide⟩ ⟨23892, by decide⟩ ⟨23893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137652) = [(23891, 2), (23892, 2), (23893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum074 (mem119 Elkies28.K28Q016.datum074 hm0) ⟨23891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum075 (mem119 Elkies28.K28Q016.datum075 hm1) ⟨23892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum076 (mem119 Elkies28.K28Q016.datum076 hm2) ⟨23893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137652

namespace Row137653
local instance : Fact (Nat.Prime 272917) := ⟨Elkies28.K28Q016.datum080.prime⟩
noncomputable def split : SplitData 272917 where
  t0 := Elkies28.K28Q016.datum080.translatedRoot
  t1 := Elkies28.K28Q016.datum081.translatedRoot
  t2 := Elkies28.K28Q016.datum082.translatedRoot
  exponent := Elkies28.K28Q016.datum080.exponent
  root0 := Elkies28.K28Q016.datum080.root
  root1 := Elkies28.K28Q016.datum081.root
  root2 := Elkies28.K28Q016.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23897, by decide⟩ ⟨23898, by decide⟩ ⟨23899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137653) = [(23897, 2), (23898, 2), (23899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum080 (mem119 Elkies28.K28Q016.datum080 hm0) ⟨23897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum081 (mem119 Elkies28.K28Q016.datum081 hm1) ⟨23898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum082 (mem119 Elkies28.K28Q016.datum082 hm2) ⟨23899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137653

namespace Row137654
local instance : Fact (Nat.Prime 273059) := ⟨Elkies28.K28Q016.datum091.prime⟩
noncomputable def split : SplitData 273059 where
  t0 := Elkies28.K28Q016.datum091.translatedRoot
  t1 := Elkies28.K28Q016.datum092.translatedRoot
  t2 := Elkies28.K28Q016.datum093.translatedRoot
  exponent := Elkies28.K28Q016.datum091.exponent
  root0 := Elkies28.K28Q016.datum091.root
  root1 := Elkies28.K28Q016.datum092.root
  root2 := Elkies28.K28Q016.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23908, by decide⟩ ⟨23909, by decide⟩ ⟨23910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137654) = [(23908, 2), (23909, 2), (23910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum091 (mem119 Elkies28.K28Q016.datum091 hm0) ⟨23908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum092 (mem119 Elkies28.K28Q016.datum092 hm1) ⟨23909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum093 (mem119 Elkies28.K28Q016.datum093 hm2) ⟨23910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137654

namespace Row137655
local instance : Fact (Nat.Prime 273271) := ⟨Elkies28.K28Q016.datum102.prime⟩
noncomputable def split : SplitData 273271 where
  t0 := Elkies28.K28Q016.datum102.translatedRoot
  t1 := Elkies28.K28Q016.datum103.translatedRoot
  t2 := Elkies28.K28Q016.datum104.translatedRoot
  exponent := Elkies28.K28Q016.datum102.exponent
  root0 := Elkies28.K28Q016.datum102.root
  root1 := Elkies28.K28Q016.datum103.root
  root2 := Elkies28.K28Q016.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23919, by decide⟩ ⟨23920, by decide⟩ ⟨23921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137655) = [(23919, 2), (23920, 2), (23921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum102 (mem119 Elkies28.K28Q016.datum102 hm0) ⟨23919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum103 (mem119 Elkies28.K28Q016.datum103 hm1) ⟨23920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum104 (mem119 Elkies28.K28Q016.datum104 hm2) ⟨23921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137655

namespace Row137656
local instance : Fact (Nat.Prime 273503) := ⟨Elkies28.K28Q016.datum115.prime⟩
noncomputable def split : SplitData 273503 where
  t0 := Elkies28.K28Q016.datum115.translatedRoot
  t1 := Elkies28.K28Q016.datum116.translatedRoot
  t2 := Elkies28.K28Q016.datum117.translatedRoot
  exponent := Elkies28.K28Q016.datum115.exponent
  root0 := Elkies28.K28Q016.datum115.root
  root1 := Elkies28.K28Q016.datum116.root
  root2 := Elkies28.K28Q016.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23932, by decide⟩ ⟨23933, by decide⟩ ⟨23934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137656) = [(23932, 2), (23933, 2), (23934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum115 (mem119 Elkies28.K28Q016.datum115 hm0) ⟨23932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum116 (mem119 Elkies28.K28Q016.datum116 hm1) ⟨23933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum117 (mem119 Elkies28.K28Q016.datum117 hm2) ⟨23934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137656

namespace Row137657
local instance : Fact (Nat.Prime 273929) := ⟨Elkies28.K28Q016.datum134.prime⟩
noncomputable def split : SplitData 273929 where
  t0 := Elkies28.K28Q016.datum134.translatedRoot
  t1 := Elkies28.K28Q016.datum135.translatedRoot
  t2 := Elkies28.K28Q016.datum136.translatedRoot
  exponent := Elkies28.K28Q016.datum134.exponent
  root0 := Elkies28.K28Q016.datum134.root
  root1 := Elkies28.K28Q016.datum135.root
  root2 := Elkies28.K28Q016.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23951, by decide⟩ ⟨23952, by decide⟩ ⟨23953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137657) = [(23951, 2), (23952, 2), (23953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum134 (mem119 Elkies28.K28Q016.datum134 hm0) ⟨23951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum135 (mem119 Elkies28.K28Q016.datum135 hm1) ⟨23952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum136 (mem119 Elkies28.K28Q016.datum136 hm2) ⟨23953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137657

namespace Row137658
local instance : Fact (Nat.Prime 273943) := ⟨Elkies28.K28Q016.datum138.prime⟩
noncomputable def split : SplitData 273943 where
  t0 := Elkies28.K28Q016.datum138.translatedRoot
  t1 := Elkies28.K28Q016.datum139.translatedRoot
  t2 := Elkies28.K28Q016.datum140.translatedRoot
  exponent := Elkies28.K28Q016.datum138.exponent
  root0 := Elkies28.K28Q016.datum138.root
  root1 := Elkies28.K28Q016.datum139.root
  root2 := Elkies28.K28Q016.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23955, by decide⟩ ⟨23956, by decide⟩ ⟨23957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137658) = [(23955, 2), (23956, 2), (23957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum138 (mem119 Elkies28.K28Q016.datum138 hm0) ⟨23955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum139 (mem119 Elkies28.K28Q016.datum139 hm1) ⟨23956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum140 (mem119 Elkies28.K28Q016.datum140 hm2) ⟨23957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137658

namespace Row137659
local instance : Fact (Nat.Prime 273971) := ⟨Elkies28.K28Q016.datum142.prime⟩
noncomputable def split : SplitData 273971 where
  t0 := Elkies28.K28Q016.datum142.translatedRoot
  t1 := Elkies28.K28Q016.datum143.translatedRoot
  t2 := Elkies28.K28Q016.datum144.translatedRoot
  exponent := Elkies28.K28Q016.datum142.exponent
  root0 := Elkies28.K28Q016.datum142.root
  root1 := Elkies28.K28Q016.datum143.root
  root2 := Elkies28.K28Q016.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23959, by decide⟩ ⟨23960, by decide⟩ ⟨23961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137659) = [(23959, 2), (23960, 2), (23961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum142 (mem119 Elkies28.K28Q016.datum142 hm0) ⟨23959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum143 (mem119 Elkies28.K28Q016.datum143 hm1) ⟨23960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum144 (mem119 Elkies28.K28Q016.datum144 hm2) ⟨23961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137659

namespace Row137660
local instance : Fact (Nat.Prime 273997) := ⟨Elkies28.K28Q016.datum146.prime⟩
noncomputable def split : SplitData 273997 where
  t0 := Elkies28.K28Q016.datum146.translatedRoot
  t1 := Elkies28.K28Q016.datum147.translatedRoot
  t2 := Elkies28.K28Q016.datum148.translatedRoot
  exponent := Elkies28.K28Q016.datum146.exponent
  root0 := Elkies28.K28Q016.datum146.root
  root1 := Elkies28.K28Q016.datum147.root
  root2 := Elkies28.K28Q016.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23963, by decide⟩ ⟨23964, by decide⟩ ⟨23965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137660) = [(23963, 2), (23964, 2), (23965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum146 (mem119 Elkies28.K28Q016.datum146 hm0) ⟨23963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum147 (mem119 Elkies28.K28Q016.datum147 hm1) ⟨23964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum148 (mem119 Elkies28.K28Q016.datum148 hm2) ⟨23965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137660

namespace Row137661
local instance : Fact (Nat.Prime 274061) := ⟨Elkies28.K28Q016.datum149.prime⟩
noncomputable def split : SplitData 274061 where
  t0 := Elkies28.K28Q016.datum149.translatedRoot
  t1 := Elkies28.K28Q016.datum150.translatedRoot
  t2 := Elkies28.K28Q016.datum151.translatedRoot
  exponent := Elkies28.K28Q016.datum149.exponent
  root0 := Elkies28.K28Q016.datum149.root
  root1 := Elkies28.K28Q016.datum150.root
  root2 := Elkies28.K28Q016.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23966, by decide⟩ ⟨23967, by decide⟩ ⟨23968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137661) = [(23966, 2), (23967, 2), (23968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum149 (mem119 Elkies28.K28Q016.datum149 hm0) ⟨23966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum150 (mem119 Elkies28.K28Q016.datum150 hm1) ⟨23967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum151 (mem119 Elkies28.K28Q016.datum151 hm2) ⟨23968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137661

namespace Row137662
local instance : Fact (Nat.Prime 274081) := ⟨Elkies28.K28Q016.datum152.prime⟩
noncomputable def split : SplitData 274081 where
  t0 := Elkies28.K28Q016.datum152.translatedRoot
  t1 := Elkies28.K28Q016.datum153.translatedRoot
  t2 := Elkies28.K28Q016.datum154.translatedRoot
  exponent := Elkies28.K28Q016.datum152.exponent
  root0 := Elkies28.K28Q016.datum152.root
  root1 := Elkies28.K28Q016.datum153.root
  root2 := Elkies28.K28Q016.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23969, by decide⟩ ⟨23970, by decide⟩ ⟨23971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137662) = [(23969, 2), (23970, 2), (23971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum152 (mem119 Elkies28.K28Q016.datum152 hm0) ⟨23969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum153 (mem119 Elkies28.K28Q016.datum153 hm1) ⟨23970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum154 (mem119 Elkies28.K28Q016.datum154 hm2) ⟨23971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137662

namespace Row137663
local instance : Fact (Nat.Prime 274139) := ⟨Elkies28.K28Q016.datum158.prime⟩
noncomputable def split : SplitData 274139 where
  t0 := Elkies28.K28Q016.datum158.translatedRoot
  t1 := Elkies28.K28Q016.datum159.translatedRoot
  t2 := Elkies28.K28Q016.datum160.translatedRoot
  exponent := Elkies28.K28Q016.datum158.exponent
  root0 := Elkies28.K28Q016.datum158.root
  root1 := Elkies28.K28Q016.datum159.root
  root2 := Elkies28.K28Q016.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23975, by decide⟩ ⟨23976, by decide⟩ ⟨23977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137663) = [(23975, 2), (23976, 2), (23977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum158 (mem119 Elkies28.K28Q016.datum158 hm0) ⟨23975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum159 (mem119 Elkies28.K28Q016.datum159 hm1) ⟨23976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum160 (mem119 Elkies28.K28Q016.datum160 hm2) ⟨23977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137663

namespace Row137664
local instance : Fact (Nat.Prime 274277) := ⟨Elkies28.K28Q016.datum167.prime⟩
noncomputable def split : SplitData 274277 where
  t0 := Elkies28.K28Q016.datum167.translatedRoot
  t1 := Elkies28.K28Q016.datum168.translatedRoot
  t2 := Elkies28.K28Q016.datum169.translatedRoot
  exponent := Elkies28.K28Q016.datum167.exponent
  root0 := Elkies28.K28Q016.datum167.root
  root1 := Elkies28.K28Q016.datum168.root
  root2 := Elkies28.K28Q016.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23984, by decide⟩ ⟨23985, by decide⟩ ⟨23986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137664) = [(23984, 2), (23985, 2), (23986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum167 (mem119 Elkies28.K28Q016.datum167 hm0) ⟨23984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum168 (mem119 Elkies28.K28Q016.datum168 hm1) ⟨23985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum169 (mem119 Elkies28.K28Q016.datum169 hm2) ⟨23986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137664

namespace Row137665
local instance : Fact (Nat.Prime 274451) := ⟨Elkies28.K28Q016.datum179.prime⟩
noncomputable def split : SplitData 274451 where
  t0 := Elkies28.K28Q016.datum179.translatedRoot
  t1 := Elkies28.K28Q016.datum180.translatedRoot
  t2 := Elkies28.K28Q016.datum181.translatedRoot
  exponent := Elkies28.K28Q016.datum179.exponent
  root0 := Elkies28.K28Q016.datum179.root
  root1 := Elkies28.K28Q016.datum180.root
  root2 := Elkies28.K28Q016.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23996, by decide⟩ ⟨23997, by decide⟩ ⟨23998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137665) = [(23996, 2), (23997, 2), (23998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum179 (mem119 Elkies28.K28Q016.datum179 hm0) ⟨23996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum180 (mem119 Elkies28.K28Q016.datum180 hm1) ⟨23997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum181 (mem119 Elkies28.K28Q016.datum181 hm2) ⟨23998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137665

namespace Row137666
local instance : Fact (Nat.Prime 274529) := ⟨Elkies28.K28Q016.datum185.prime⟩
noncomputable def split : SplitData 274529 where
  t0 := Elkies28.K28Q016.datum185.translatedRoot
  t1 := Elkies28.K28Q016.datum186.translatedRoot
  t2 := Elkies28.K28Q016.datum187.translatedRoot
  exponent := Elkies28.K28Q016.datum185.exponent
  root0 := Elkies28.K28Q016.datum185.root
  root1 := Elkies28.K28Q016.datum186.root
  root2 := Elkies28.K28Q016.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24002, by decide⟩ ⟨24003, by decide⟩ ⟨24004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137666) = [(24002, 2), (24003, 2), (24004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum185 (mem120 Elkies28.K28Q016.datum185 hm0) ⟨24002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum186 (mem120 Elkies28.K28Q016.datum186 hm1) ⟨24003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum187 (mem120 Elkies28.K28Q016.datum187 hm2) ⟨24004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137666

namespace Row137667
local instance : Fact (Nat.Prime 274667) := ⟨Elkies28.K28Q016.datum193.prime⟩
noncomputable def split : SplitData 274667 where
  t0 := Elkies28.K28Q016.datum193.translatedRoot
  t1 := Elkies28.K28Q016.datum194.translatedRoot
  t2 := Elkies28.K28Q016.datum195.translatedRoot
  exponent := Elkies28.K28Q016.datum193.exponent
  root0 := Elkies28.K28Q016.datum193.root
  root1 := Elkies28.K28Q016.datum194.root
  root2 := Elkies28.K28Q016.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24010, by decide⟩ ⟨24011, by decide⟩ ⟨24012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137667) = [(24010, 2), (24011, 2), (24012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum193 (mem120 Elkies28.K28Q016.datum193 hm0) ⟨24010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum194 (mem120 Elkies28.K28Q016.datum194 hm1) ⟨24011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum195 (mem120 Elkies28.K28Q016.datum195 hm2) ⟨24012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137667

namespace Row137668
local instance : Fact (Nat.Prime 274739) := ⟨Elkies28.K28Q016.datum200.prime⟩
noncomputable def split : SplitData 274739 where
  t0 := Elkies28.K28Q016.datum200.translatedRoot
  t1 := Elkies28.K28Q016.datum201.translatedRoot
  t2 := Elkies28.K28Q016.datum202.translatedRoot
  exponent := Elkies28.K28Q016.datum200.exponent
  root0 := Elkies28.K28Q016.datum200.root
  root1 := Elkies28.K28Q016.datum201.root
  root2 := Elkies28.K28Q016.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24017, by decide⟩ ⟨24018, by decide⟩ ⟨24019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137668) = [(24017, 2), (24018, 2), (24019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum200 (mem120 Elkies28.K28Q016.datum200 hm0) ⟨24017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum201 (mem120 Elkies28.K28Q016.datum201 hm1) ⟨24018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum202 (mem120 Elkies28.K28Q016.datum202 hm2) ⟨24019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137668

namespace Row137669
local instance : Fact (Nat.Prime 274843) := ⟨Elkies28.K28Q016.datum206.prime⟩
noncomputable def split : SplitData 274843 where
  t0 := Elkies28.K28Q016.datum206.translatedRoot
  t1 := Elkies28.K28Q016.datum207.translatedRoot
  t2 := Elkies28.K28Q016.datum208.translatedRoot
  exponent := Elkies28.K28Q016.datum206.exponent
  root0 := Elkies28.K28Q016.datum206.root
  root1 := Elkies28.K28Q016.datum207.root
  root2 := Elkies28.K28Q016.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24023, by decide⟩ ⟨24024, by decide⟩ ⟨24025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137669) = [(24023, 2), (24024, 2), (24025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum206 (mem120 Elkies28.K28Q016.datum206 hm0) ⟨24023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum207 (mem120 Elkies28.K28Q016.datum207 hm1) ⟨24024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum208 (mem120 Elkies28.K28Q016.datum208 hm2) ⟨24025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137669

namespace Row137670
local instance : Fact (Nat.Prime 274847) := ⟨Elkies28.K28Q016.datum209.prime⟩
noncomputable def split : SplitData 274847 where
  t0 := Elkies28.K28Q016.datum209.translatedRoot
  t1 := Elkies28.K28Q016.datum210.translatedRoot
  t2 := Elkies28.K28Q016.datum211.translatedRoot
  exponent := Elkies28.K28Q016.datum209.exponent
  root0 := Elkies28.K28Q016.datum209.root
  root1 := Elkies28.K28Q016.datum210.root
  root2 := Elkies28.K28Q016.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24026, by decide⟩ ⟨24027, by decide⟩ ⟨24028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137670) = [(24026, 2), (24027, 2), (24028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum209 (mem120 Elkies28.K28Q016.datum209 hm0) ⟨24026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum210 (mem120 Elkies28.K28Q016.datum210 hm1) ⟨24027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum211 (mem120 Elkies28.K28Q016.datum211 hm2) ⟨24028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137670

namespace Row137671
local instance : Fact (Nat.Prime 274951) := ⟨Elkies28.K28Q016.datum217.prime⟩
noncomputable def split : SplitData 274951 where
  t0 := Elkies28.K28Q016.datum217.translatedRoot
  t1 := Elkies28.K28Q016.datum218.translatedRoot
  t2 := Elkies28.K28Q016.datum219.translatedRoot
  exponent := Elkies28.K28Q016.datum217.exponent
  root0 := Elkies28.K28Q016.datum217.root
  root1 := Elkies28.K28Q016.datum218.root
  root2 := Elkies28.K28Q016.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24034, by decide⟩ ⟨24035, by decide⟩ ⟨24036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137671) = [(24034, 2), (24035, 2), (24036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum217 (mem120 Elkies28.K28Q016.datum217 hm0) ⟨24034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum218 (mem120 Elkies28.K28Q016.datum218 hm1) ⟨24035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum219 (mem120 Elkies28.K28Q016.datum219 hm2) ⟨24036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137671

namespace Row137672
local instance : Fact (Nat.Prime 275053) := ⟨Elkies28.K28Q016.datum224.prime⟩
noncomputable def split : SplitData 275053 where
  t0 := Elkies28.K28Q016.datum224.translatedRoot
  t1 := Elkies28.K28Q016.datum225.translatedRoot
  t2 := Elkies28.K28Q016.datum226.translatedRoot
  exponent := Elkies28.K28Q016.datum224.exponent
  root0 := Elkies28.K28Q016.datum224.root
  root1 := Elkies28.K28Q016.datum225.root
  root2 := Elkies28.K28Q016.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24041, by decide⟩ ⟨24042, by decide⟩ ⟨24043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137672) = [(24041, 2), (24042, 2), (24043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum224 (mem120 Elkies28.K28Q016.datum224 hm0) ⟨24041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum225 (mem120 Elkies28.K28Q016.datum225 hm1) ⟨24042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum226 (mem120 Elkies28.K28Q016.datum226 hm2) ⟨24043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137672

namespace Row137673
local instance : Fact (Nat.Prime 275207) := ⟨Elkies28.K28Q016.datum236.prime⟩
noncomputable def split : SplitData 275207 where
  t0 := Elkies28.K28Q016.datum236.translatedRoot
  t1 := Elkies28.K28Q016.datum237.translatedRoot
  t2 := Elkies28.K28Q016.datum238.translatedRoot
  exponent := Elkies28.K28Q016.datum236.exponent
  root0 := Elkies28.K28Q016.datum236.root
  root1 := Elkies28.K28Q016.datum237.root
  root2 := Elkies28.K28Q016.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24053, by decide⟩ ⟨24054, by decide⟩ ⟨24055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137673) = [(24053, 2), (24054, 2), (24055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum236 (mem120 Elkies28.K28Q016.datum236 hm0) ⟨24053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum237 (mem120 Elkies28.K28Q016.datum237 hm1) ⟨24054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum238 (mem120 Elkies28.K28Q016.datum238 hm2) ⟨24055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137673

namespace Row137674
local instance : Fact (Nat.Prime 275269) := ⟨Elkies28.K28Q016.datum241.prime⟩
noncomputable def split : SplitData 275269 where
  t0 := Elkies28.K28Q016.datum241.translatedRoot
  t1 := Elkies28.K28Q016.datum242.translatedRoot
  t2 := Elkies28.K28Q016.datum243.translatedRoot
  exponent := Elkies28.K28Q016.datum241.exponent
  root0 := Elkies28.K28Q016.datum241.root
  root1 := Elkies28.K28Q016.datum242.root
  root2 := Elkies28.K28Q016.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24058, by decide⟩ ⟨24059, by decide⟩ ⟨24060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137674) = [(24058, 2), (24059, 2), (24060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum241 (mem120 Elkies28.K28Q016.datum241 hm0) ⟨24058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum242 (mem120 Elkies28.K28Q016.datum242 hm1) ⟨24059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum243 (mem120 Elkies28.K28Q016.datum243 hm2) ⟨24060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137674

namespace Row137675
local instance : Fact (Nat.Prime 275299) := ⟨Elkies28.K28Q016.datum244.prime⟩
noncomputable def split : SplitData 275299 where
  t0 := Elkies28.K28Q016.datum244.translatedRoot
  t1 := Elkies28.K28Q016.datum245.translatedRoot
  t2 := Elkies28.K28Q016.datum246.translatedRoot
  exponent := Elkies28.K28Q016.datum244.exponent
  root0 := Elkies28.K28Q016.datum244.root
  root1 := Elkies28.K28Q016.datum245.root
  root2 := Elkies28.K28Q016.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24061, by decide⟩ ⟨24062, by decide⟩ ⟨24063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137675) = [(24061, 2), (24062, 2), (24063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum244 (mem120 Elkies28.K28Q016.datum244 hm0) ⟨24061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum245 (mem120 Elkies28.K28Q016.datum245 hm1) ⟨24062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum246 (mem120 Elkies28.K28Q016.datum246 hm2) ⟨24063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137675

namespace Row137676
local instance : Fact (Nat.Prime 275357) := ⟨Elkies28.K28Q016.datum251.prime⟩
noncomputable def split : SplitData 275357 where
  t0 := Elkies28.K28Q016.datum251.translatedRoot
  t1 := Elkies28.K28Q016.datum252.translatedRoot
  t2 := Elkies28.K28Q016.datum253.translatedRoot
  exponent := Elkies28.K28Q016.datum251.exponent
  root0 := Elkies28.K28Q016.datum251.root
  root1 := Elkies28.K28Q016.datum252.root
  root2 := Elkies28.K28Q016.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24068, by decide⟩ ⟨24069, by decide⟩ ⟨24070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137676) = [(24068, 2), (24069, 2), (24070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum251 (mem120 Elkies28.K28Q016.datum251 hm0) ⟨24068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum252 (mem120 Elkies28.K28Q016.datum252 hm1) ⟨24069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum253 (mem120 Elkies28.K28Q016.datum253 hm2) ⟨24070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137676

namespace Row137677
local instance : Fact (Nat.Prime 275371) := ⟨Elkies28.K28Q016.datum254.prime⟩
noncomputable def split : SplitData 275371 where
  t0 := Elkies28.K28Q016.datum254.translatedRoot
  t1 := Elkies28.K28Q016.datum255.translatedRoot
  t2 := Elkies28.K28Q016.datum256.translatedRoot
  exponent := Elkies28.K28Q016.datum254.exponent
  root0 := Elkies28.K28Q016.datum254.root
  root1 := Elkies28.K28Q016.datum255.root
  root2 := Elkies28.K28Q016.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24071, by decide⟩ ⟨24072, by decide⟩ ⟨24073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137677) = [(24071, 2), (24072, 2), (24073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum254 (mem120 Elkies28.K28Q016.datum254 hm0) ⟨24071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum255 (mem120 Elkies28.K28Q016.datum255 hm1) ⟨24072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum256 (mem120 Elkies28.K28Q016.datum256 hm2) ⟨24073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137677

namespace Row137678
local instance : Fact (Nat.Prime 275423) := ⟨Elkies28.K28Q016.datum258.prime⟩
noncomputable def split : SplitData 275423 where
  t0 := Elkies28.K28Q016.datum258.translatedRoot
  t1 := Elkies28.K28Q016.datum259.translatedRoot
  t2 := Elkies28.K28Q016.datum260.translatedRoot
  exponent := Elkies28.K28Q016.datum258.exponent
  root0 := Elkies28.K28Q016.datum258.root
  root1 := Elkies28.K28Q016.datum259.root
  root2 := Elkies28.K28Q016.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24075, by decide⟩ ⟨24076, by decide⟩ ⟨24077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137678) = [(24075, 2), (24076, 2), (24077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum258 (mem120 Elkies28.K28Q016.datum258 hm0) ⟨24075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum259 (mem120 Elkies28.K28Q016.datum259 hm1) ⟨24076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum260 (mem120 Elkies28.K28Q016.datum260 hm2) ⟨24077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137678

namespace Row137679
local instance : Fact (Nat.Prime 275449) := ⟨Elkies28.K28Q016.datum261.prime⟩
noncomputable def split : SplitData 275449 where
  t0 := Elkies28.K28Q016.datum261.translatedRoot
  t1 := Elkies28.K28Q016.datum262.translatedRoot
  t2 := Elkies28.K28Q016.datum263.translatedRoot
  exponent := Elkies28.K28Q016.datum261.exponent
  root0 := Elkies28.K28Q016.datum261.root
  root1 := Elkies28.K28Q016.datum262.root
  root2 := Elkies28.K28Q016.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24078, by decide⟩ ⟨24079, by decide⟩ ⟨24080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137679) = [(24078, 2), (24079, 2), (24080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum261 (mem120 Elkies28.K28Q016.datum261 hm0) ⟨24078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum262 (mem120 Elkies28.K28Q016.datum262 hm1) ⟨24079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum263 (mem120 Elkies28.K28Q016.datum263 hm2) ⟨24080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137679

namespace Row137680
local instance : Fact (Nat.Prime 275459) := ⟨Elkies28.K28Q016.datum264.prime⟩
noncomputable def split : SplitData 275459 where
  t0 := Elkies28.K28Q016.datum264.translatedRoot
  t1 := Elkies28.K28Q016.datum265.translatedRoot
  t2 := Elkies28.K28Q016.datum266.translatedRoot
  exponent := Elkies28.K28Q016.datum264.exponent
  root0 := Elkies28.K28Q016.datum264.root
  root1 := Elkies28.K28Q016.datum265.root
  root2 := Elkies28.K28Q016.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24081, by decide⟩ ⟨24082, by decide⟩ ⟨24083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137680) = [(24081, 2), (24082, 2), (24083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum264 (mem120 Elkies28.K28Q016.datum264 hm0) ⟨24081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum265 (mem120 Elkies28.K28Q016.datum265 hm1) ⟨24082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum266 (mem120 Elkies28.K28Q016.datum266 hm2) ⟨24083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137680

namespace Row137681
local instance : Fact (Nat.Prime 275489) := ⟨Elkies28.K28Q016.datum267.prime⟩
noncomputable def split : SplitData 275489 where
  t0 := Elkies28.K28Q016.datum267.translatedRoot
  t1 := Elkies28.K28Q016.datum268.translatedRoot
  t2 := Elkies28.K28Q016.datum269.translatedRoot
  exponent := Elkies28.K28Q016.datum267.exponent
  root0 := Elkies28.K28Q016.datum267.root
  root1 := Elkies28.K28Q016.datum268.root
  root2 := Elkies28.K28Q016.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24084, by decide⟩ ⟨24085, by decide⟩ ⟨24086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137681) = [(24084, 2), (24085, 2), (24086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum267 (mem120 Elkies28.K28Q016.datum267 hm0) ⟨24084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum268 (mem120 Elkies28.K28Q016.datum268 hm1) ⟨24085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum269 (mem120 Elkies28.K28Q016.datum269 hm2) ⟨24086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137681

namespace Row137682
local instance : Fact (Nat.Prime 275503) := ⟨Elkies28.K28Q016.datum271.prime⟩
noncomputable def split : SplitData 275503 where
  t0 := Elkies28.K28Q016.datum271.translatedRoot
  t1 := Elkies28.K28Q016.datum272.translatedRoot
  t2 := Elkies28.K28Q016.datum273.translatedRoot
  exponent := Elkies28.K28Q016.datum271.exponent
  root0 := Elkies28.K28Q016.datum271.root
  root1 := Elkies28.K28Q016.datum272.root
  root2 := Elkies28.K28Q016.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24088, by decide⟩ ⟨24089, by decide⟩ ⟨24090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137682) = [(24088, 2), (24089, 2), (24090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum271 (mem120 Elkies28.K28Q016.datum271 hm0) ⟨24088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum272 (mem120 Elkies28.K28Q016.datum272 hm1) ⟨24089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum273 (mem120 Elkies28.K28Q016.datum273 hm2) ⟨24090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137682

namespace Row137683
local instance : Fact (Nat.Prime 275573) := ⟨Elkies28.K28Q016.datum276.prime⟩
noncomputable def split : SplitData 275573 where
  t0 := Elkies28.K28Q016.datum276.translatedRoot
  t1 := Elkies28.K28Q016.datum277.translatedRoot
  t2 := Elkies28.K28Q016.datum278.translatedRoot
  exponent := Elkies28.K28Q016.datum276.exponent
  root0 := Elkies28.K28Q016.datum276.root
  root1 := Elkies28.K28Q016.datum277.root
  root2 := Elkies28.K28Q016.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24093, by decide⟩ ⟨24094, by decide⟩ ⟨24095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137683) = [(24093, 2), (24094, 2), (24095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum276 (mem120 Elkies28.K28Q016.datum276 hm0) ⟨24093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum277 (mem120 Elkies28.K28Q016.datum277 hm1) ⟨24094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum278 (mem120 Elkies28.K28Q016.datum278 hm2) ⟨24095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137683

namespace Row137684
local instance : Fact (Nat.Prime 275599) := ⟨Elkies28.K28Q016.datum281.prime⟩
noncomputable def split : SplitData 275599 where
  t0 := Elkies28.K28Q016.datum281.translatedRoot
  t1 := Elkies28.K28Q016.datum282.translatedRoot
  t2 := Elkies28.K28Q016.datum283.translatedRoot
  exponent := Elkies28.K28Q016.datum281.exponent
  root0 := Elkies28.K28Q016.datum281.root
  root1 := Elkies28.K28Q016.datum282.root
  root2 := Elkies28.K28Q016.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24098, by decide⟩ ⟨24099, by decide⟩ ⟨24100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137684) = [(24098, 2), (24099, 2), (24100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum281 (mem120 Elkies28.K28Q016.datum281 hm0) ⟨24098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum282 (mem120 Elkies28.K28Q016.datum282 hm1) ⟨24099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum283 (mem120 Elkies28.K28Q016.datum283 hm2) ⟨24100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137684

namespace Row137685
local instance : Fact (Nat.Prime 275699) := ⟨Elkies28.K28Q016.datum288.prime⟩
noncomputable def split : SplitData 275699 where
  t0 := Elkies28.K28Q016.datum288.translatedRoot
  t1 := Elkies28.K28Q016.datum289.translatedRoot
  t2 := Elkies28.K28Q016.datum290.translatedRoot
  exponent := Elkies28.K28Q016.datum288.exponent
  root0 := Elkies28.K28Q016.datum288.root
  root1 := Elkies28.K28Q016.datum289.root
  root2 := Elkies28.K28Q016.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24105, by decide⟩ ⟨24106, by decide⟩ ⟨24107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137685) = [(24105, 2), (24106, 2), (24107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum288 (mem120 Elkies28.K28Q016.datum288 hm0) ⟨24105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum289 (mem120 Elkies28.K28Q016.datum289 hm1) ⟨24106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum290 (mem120 Elkies28.K28Q016.datum290 hm2) ⟨24107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137685

namespace Row137686
local instance : Fact (Nat.Prime 275711) := ⟨Elkies28.K28Q016.datum291.prime⟩
noncomputable def split : SplitData 275711 where
  t0 := Elkies28.K28Q016.datum291.translatedRoot
  t1 := Elkies28.K28Q016.datum292.translatedRoot
  t2 := Elkies28.K28Q016.datum293.translatedRoot
  exponent := Elkies28.K28Q016.datum291.exponent
  root0 := Elkies28.K28Q016.datum291.root
  root1 := Elkies28.K28Q016.datum292.root
  root2 := Elkies28.K28Q016.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24108, by decide⟩ ⟨24109, by decide⟩ ⟨24110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137686) = [(24108, 2), (24109, 2), (24110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum291 (mem120 Elkies28.K28Q016.datum291 hm0) ⟨24108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum292 (mem120 Elkies28.K28Q016.datum292 hm1) ⟨24109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum293 (mem120 Elkies28.K28Q016.datum293 hm2) ⟨24110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137686

namespace Row137687
local instance : Fact (Nat.Prime 275837) := ⟨Elkies28.K28Q016.datum300.prime⟩
noncomputable def split : SplitData 275837 where
  t0 := Elkies28.K28Q016.datum300.translatedRoot
  t1 := Elkies28.K28Q016.datum301.translatedRoot
  t2 := Elkies28.K28Q016.datum302.translatedRoot
  exponent := Elkies28.K28Q016.datum300.exponent
  root0 := Elkies28.K28Q016.datum300.root
  root1 := Elkies28.K28Q016.datum301.root
  root2 := Elkies28.K28Q016.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24117, by decide⟩ ⟨24118, by decide⟩ ⟨24119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137687) = [(24117, 2), (24118, 2), (24119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum300 (mem120 Elkies28.K28Q016.datum300 hm0) ⟨24117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum301 (mem120 Elkies28.K28Q016.datum301 hm1) ⟨24118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum302 (mem120 Elkies28.K28Q016.datum302 hm2) ⟨24119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137687

namespace Row137688
local instance : Fact (Nat.Prime 275917) := ⟨Elkies28.K28Q016.datum304.prime⟩
noncomputable def split : SplitData 275917 where
  t0 := Elkies28.K28Q016.datum304.translatedRoot
  t1 := Elkies28.K28Q016.datum305.translatedRoot
  t2 := Elkies28.K28Q016.datum306.translatedRoot
  exponent := Elkies28.K28Q016.datum304.exponent
  root0 := Elkies28.K28Q016.datum304.root
  root1 := Elkies28.K28Q016.datum305.root
  root2 := Elkies28.K28Q016.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24121, by decide⟩ ⟨24122, by decide⟩ ⟨24123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137688) = [(24121, 2), (24122, 2), (24123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum304 (mem120 Elkies28.K28Q016.datum304 hm0) ⟨24121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum305 (mem120 Elkies28.K28Q016.datum305 hm1) ⟨24122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum306 (mem120 Elkies28.K28Q016.datum306 hm2) ⟨24123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137688

namespace Row137689
local instance : Fact (Nat.Prime 275929) := ⟨Elkies28.K28Q016.datum309.prime⟩
noncomputable def split : SplitData 275929 where
  t0 := Elkies28.K28Q016.datum309.translatedRoot
  t1 := Elkies28.K28Q016.datum310.translatedRoot
  t2 := Elkies28.K28Q016.datum311.translatedRoot
  exponent := Elkies28.K28Q016.datum309.exponent
  root0 := Elkies28.K28Q016.datum309.root
  root1 := Elkies28.K28Q016.datum310.root
  root2 := Elkies28.K28Q016.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24126, by decide⟩ ⟨24127, by decide⟩ ⟨24128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137689) = [(24126, 2), (24127, 2), (24128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum309 (mem120 Elkies28.K28Q016.datum309 hm0) ⟨24126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum310 (mem120 Elkies28.K28Q016.datum310 hm1) ⟨24127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum311 (mem120 Elkies28.K28Q016.datum311 hm2) ⟨24128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137689

namespace Row137690
local instance : Fact (Nat.Prime 275969) := ⟨Elkies28.K28Q016.datum314.prime⟩
noncomputable def split : SplitData 275969 where
  t0 := Elkies28.K28Q016.datum314.translatedRoot
  t1 := Elkies28.K28Q016.datum315.translatedRoot
  t2 := Elkies28.K28Q016.datum316.translatedRoot
  exponent := Elkies28.K28Q016.datum314.exponent
  root0 := Elkies28.K28Q016.datum314.root
  root1 := Elkies28.K28Q016.datum315.root
  root2 := Elkies28.K28Q016.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24131, by decide⟩ ⟨24132, by decide⟩ ⟨24133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137690) = [(24131, 2), (24132, 2), (24133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum314 (mem120 Elkies28.K28Q016.datum314 hm0) ⟨24131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum315 (mem120 Elkies28.K28Q016.datum315 hm1) ⟨24132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum316 (mem120 Elkies28.K28Q016.datum316 hm2) ⟨24133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137690

namespace Row137691
local instance : Fact (Nat.Prime 275981) := ⟨Elkies28.K28Q016.datum317.prime⟩
noncomputable def split : SplitData 275981 where
  t0 := Elkies28.K28Q016.datum317.translatedRoot
  t1 := Elkies28.K28Q016.datum318.translatedRoot
  t2 := Elkies28.K28Q016.datum319.translatedRoot
  exponent := Elkies28.K28Q016.datum317.exponent
  root0 := Elkies28.K28Q016.datum317.root
  root1 := Elkies28.K28Q016.datum318.root
  root2 := Elkies28.K28Q016.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24134, by decide⟩ ⟨24135, by decide⟩ ⟨24136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137691) = [(24134, 2), (24135, 2), (24136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum317 (mem120 Elkies28.K28Q016.datum317 hm0) ⟨24134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum318 (mem120 Elkies28.K28Q016.datum318 hm1) ⟨24135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum319 (mem120 Elkies28.K28Q016.datum319 hm2) ⟨24136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137691

namespace Row137692
local instance : Fact (Nat.Prime 276019) := ⟨Elkies28.K28Q016.datum322.prime⟩
noncomputable def split : SplitData 276019 where
  t0 := Elkies28.K28Q016.datum322.translatedRoot
  t1 := Elkies28.K28Q016.datum323.translatedRoot
  t2 := Elkies28.K28Q016.datum324.translatedRoot
  exponent := Elkies28.K28Q016.datum322.exponent
  root0 := Elkies28.K28Q016.datum322.root
  root1 := Elkies28.K28Q016.datum323.root
  root2 := Elkies28.K28Q016.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24139, by decide⟩ ⟨24140, by decide⟩ ⟨24141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137692) = [(24139, 2), (24140, 2), (24141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum322 (mem120 Elkies28.K28Q016.datum322 hm0) ⟨24139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum323 (mem120 Elkies28.K28Q016.datum323 hm1) ⟨24140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum324 (mem120 Elkies28.K28Q016.datum324 hm2) ⟨24141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137692

namespace Row137693
local instance : Fact (Nat.Prime 276173) := ⟨Elkies28.K28Q016.datum331.prime⟩
noncomputable def split : SplitData 276173 where
  t0 := Elkies28.K28Q016.datum331.translatedRoot
  t1 := Elkies28.K28Q016.datum332.translatedRoot
  t2 := Elkies28.K28Q016.datum333.translatedRoot
  exponent := Elkies28.K28Q016.datum331.exponent
  root0 := Elkies28.K28Q016.datum331.root
  root1 := Elkies28.K28Q016.datum332.root
  root2 := Elkies28.K28Q016.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24148, by decide⟩ ⟨24149, by decide⟩ ⟨24150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137693) = [(24148, 2), (24149, 2), (24150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum331 (mem120 Elkies28.K28Q016.datum331 hm0) ⟨24148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum332 (mem120 Elkies28.K28Q016.datum332 hm1) ⟨24149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum333 (mem120 Elkies28.K28Q016.datum333 hm2) ⟨24150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137693

namespace Row137694
local instance : Fact (Nat.Prime 276323) := ⟨Elkies28.K28Q016.datum343.prime⟩
noncomputable def split : SplitData 276323 where
  t0 := Elkies28.K28Q016.datum343.translatedRoot
  t1 := Elkies28.K28Q016.datum344.translatedRoot
  t2 := Elkies28.K28Q016.datum345.translatedRoot
  exponent := Elkies28.K28Q016.datum343.exponent
  root0 := Elkies28.K28Q016.datum343.root
  root1 := Elkies28.K28Q016.datum344.root
  root2 := Elkies28.K28Q016.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24160, by decide⟩ ⟨24161, by decide⟩ ⟨24162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137694) = [(24160, 2), (24161, 2), (24162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum343 (mem120 Elkies28.K28Q016.datum343 hm0) ⟨24160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum344 (mem120 Elkies28.K28Q016.datum344 hm1) ⟨24161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum345 (mem120 Elkies28.K28Q016.datum345 hm2) ⟨24162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137694

namespace Row137695
local instance : Fact (Nat.Prime 276557) := ⟨Elkies28.K28Q016.datum356.prime⟩
noncomputable def split : SplitData 276557 where
  t0 := Elkies28.K28Q016.datum356.translatedRoot
  t1 := Elkies28.K28Q016.datum357.translatedRoot
  t2 := Elkies28.K28Q016.datum358.translatedRoot
  exponent := Elkies28.K28Q016.datum356.exponent
  root0 := Elkies28.K28Q016.datum356.root
  root1 := Elkies28.K28Q016.datum357.root
  root2 := Elkies28.K28Q016.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24173, by decide⟩ ⟨24174, by decide⟩ ⟨24175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137695) = [(24173, 2), (24174, 2), (24175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum356 (mem120 Elkies28.K28Q016.datum356 hm0) ⟨24173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum357 (mem120 Elkies28.K28Q016.datum357 hm1) ⟨24174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum358 (mem120 Elkies28.K28Q016.datum358 hm2) ⟨24175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137695

namespace Row137696
local instance : Fact (Nat.Prime 276581) := ⟨Elkies28.K28Q016.datum359.prime⟩
noncomputable def split : SplitData 276581 where
  t0 := Elkies28.K28Q016.datum359.translatedRoot
  t1 := Elkies28.K28Q016.datum360.translatedRoot
  t2 := Elkies28.K28Q016.datum361.translatedRoot
  exponent := Elkies28.K28Q016.datum359.exponent
  root0 := Elkies28.K28Q016.datum359.root
  root1 := Elkies28.K28Q016.datum360.root
  root2 := Elkies28.K28Q016.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24176, by decide⟩ ⟨24177, by decide⟩ ⟨24178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137696) = [(24176, 2), (24177, 2), (24178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum359 (mem120 Elkies28.K28Q016.datum359 hm0) ⟨24176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum360 (mem120 Elkies28.K28Q016.datum360 hm1) ⟨24177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum361 (mem120 Elkies28.K28Q016.datum361 hm2) ⟨24178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137696

namespace Row137697
local instance : Fact (Nat.Prime 276593) := ⟨Elkies28.K28Q016.datum364.prime⟩
noncomputable def split : SplitData 276593 where
  t0 := Elkies28.K28Q016.datum364.translatedRoot
  t1 := Elkies28.K28Q016.datum365.translatedRoot
  t2 := Elkies28.K28Q016.datum366.translatedRoot
  exponent := Elkies28.K28Q016.datum364.exponent
  root0 := Elkies28.K28Q016.datum364.root
  root1 := Elkies28.K28Q016.datum365.root
  root2 := Elkies28.K28Q016.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24181, by decide⟩ ⟨24182, by decide⟩ ⟨24183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137697) = [(24181, 2), (24182, 2), (24183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum364 (mem120 Elkies28.K28Q016.datum364 hm0) ⟨24181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum365 (mem120 Elkies28.K28Q016.datum365 hm1) ⟨24182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum366 (mem120 Elkies28.K28Q016.datum366 hm2) ⟨24183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137697

namespace Row137698
local instance : Fact (Nat.Prime 276671) := ⟨Elkies28.K28Q016.datum368.prime⟩
noncomputable def split : SplitData 276671 where
  t0 := Elkies28.K28Q016.datum368.translatedRoot
  t1 := Elkies28.K28Q016.datum369.translatedRoot
  t2 := Elkies28.K28Q016.datum370.translatedRoot
  exponent := Elkies28.K28Q016.datum368.exponent
  root0 := Elkies28.K28Q016.datum368.root
  root1 := Elkies28.K28Q016.datum369.root
  root2 := Elkies28.K28Q016.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24185, by decide⟩ ⟨24186, by decide⟩ ⟨24187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137698) = [(24185, 2), (24186, 2), (24187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum368 (mem120 Elkies28.K28Q016.datum368 hm0) ⟨24185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum369 (mem120 Elkies28.K28Q016.datum369 hm1) ⟨24186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum370 (mem120 Elkies28.K28Q016.datum370 hm2) ⟨24187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137698

namespace Row137699
local instance : Fact (Nat.Prime 276707) := ⟨Elkies28.K28Q016.datum371.prime⟩
noncomputable def split : SplitData 276707 where
  t0 := Elkies28.K28Q016.datum371.translatedRoot
  t1 := Elkies28.K28Q016.datum372.translatedRoot
  t2 := Elkies28.K28Q016.datum373.translatedRoot
  exponent := Elkies28.K28Q016.datum371.exponent
  root0 := Elkies28.K28Q016.datum371.root
  root1 := Elkies28.K28Q016.datum372.root
  root2 := Elkies28.K28Q016.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24188, by decide⟩ ⟨24189, by decide⟩ ⟨24190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137699) = [(24188, 2), (24189, 2), (24190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum371 (mem120 Elkies28.K28Q016.datum371 hm0) ⟨24188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum372 (mem120 Elkies28.K28Q016.datum372 hm1) ⟨24189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum373 (mem120 Elkies28.K28Q016.datum373 hm2) ⟨24190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137699

namespace Row137700
local instance : Fact (Nat.Prime 276781) := ⟨Elkies28.K28Q016.datum377.prime⟩
noncomputable def split : SplitData 276781 where
  t0 := Elkies28.K28Q016.datum377.translatedRoot
  t1 := Elkies28.K28Q016.datum378.translatedRoot
  t2 := Elkies28.K28Q016.datum379.translatedRoot
  exponent := Elkies28.K28Q016.datum377.exponent
  root0 := Elkies28.K28Q016.datum377.root
  root1 := Elkies28.K28Q016.datum378.root
  root2 := Elkies28.K28Q016.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24194, by decide⟩ ⟨24195, by decide⟩ ⟨24196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137700) = [(24194, 2), (24195, 2), (24196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum377 (mem120 Elkies28.K28Q016.datum377 hm0) ⟨24194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum378 (mem120 Elkies28.K28Q016.datum378 hm1) ⟨24195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum379 (mem120 Elkies28.K28Q016.datum379 hm2) ⟨24196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137700

namespace Row137701
local instance : Fact (Nat.Prime 276833) := ⟨Elkies28.K28Q016.datum381.prime⟩
noncomputable def split : SplitData 276833 where
  t0 := Elkies28.K28Q016.datum381.translatedRoot
  t1 := Elkies28.K28Q016.datum382.translatedRoot
  t2 := Elkies28.K28Q016.datum383.translatedRoot
  exponent := Elkies28.K28Q016.datum381.exponent
  root0 := Elkies28.K28Q016.datum381.root
  root1 := Elkies28.K28Q016.datum382.root
  root2 := Elkies28.K28Q016.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24198, by decide⟩ ⟨24199, by decide⟩ ⟨24200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137701) = [(24198, 2), (24199, 2), (24200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ Elkies28.K28C120.rawData := by simp [Elkies28.K28C120.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum381 (mem120 Elkies28.K28Q016.datum381 hm0) ⟨24198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum382 (mem120 Elkies28.K28Q016.datum382 hm1) ⟨24199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum383 (mem121 Elkies28.K28Q016.datum383 hm2) ⟨24200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137701

namespace Row137702
local instance : Fact (Nat.Prime 276901) := ⟨Elkies28.K28Q016.datum386.prime⟩
noncomputable def split : SplitData 276901 where
  t0 := Elkies28.K28Q016.datum386.translatedRoot
  t1 := Elkies28.K28Q016.datum387.translatedRoot
  t2 := Elkies28.K28Q016.datum388.translatedRoot
  exponent := Elkies28.K28Q016.datum386.exponent
  root0 := Elkies28.K28Q016.datum386.root
  root1 := Elkies28.K28Q016.datum387.root
  root2 := Elkies28.K28Q016.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24203, by decide⟩ ⟨24204, by decide⟩ ⟨24205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137702) = [(24203, 2), (24204, 2), (24205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum386 (mem121 Elkies28.K28Q016.datum386 hm0) ⟨24203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum387 (mem121 Elkies28.K28Q016.datum387 hm1) ⟨24204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum388 (mem121 Elkies28.K28Q016.datum388 hm2) ⟨24205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137702

namespace Row137703
local instance : Fact (Nat.Prime 277063) := ⟨Elkies28.K28Q016.datum395.prime⟩
noncomputable def split : SplitData 277063 where
  t0 := Elkies28.K28Q016.datum395.translatedRoot
  t1 := Elkies28.K28Q016.datum396.translatedRoot
  t2 := Elkies28.K28Q016.datum397.translatedRoot
  exponent := Elkies28.K28Q016.datum395.exponent
  root0 := Elkies28.K28Q016.datum395.root
  root1 := Elkies28.K28Q016.datum396.root
  root2 := Elkies28.K28Q016.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24212, by decide⟩ ⟨24213, by decide⟩ ⟨24214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137703) = [(24212, 2), (24213, 2), (24214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum395 (mem121 Elkies28.K28Q016.datum395 hm0) ⟨24212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum396 (mem121 Elkies28.K28Q016.datum396 hm1) ⟨24213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum397 (mem121 Elkies28.K28Q016.datum397 hm2) ⟨24214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137703

namespace Row137704
local instance : Fact (Nat.Prime 277099) := ⟨Elkies28.K28Q017.datum000.prime⟩
noncomputable def split : SplitData 277099 where
  t0 := Elkies28.K28Q017.datum000.translatedRoot
  t1 := Elkies28.K28Q017.datum001.translatedRoot
  t2 := Elkies28.K28Q017.datum002.translatedRoot
  exponent := Elkies28.K28Q017.datum000.exponent
  root0 := Elkies28.K28Q017.datum000.root
  root1 := Elkies28.K28Q017.datum001.root
  root2 := Elkies28.K28Q017.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24217, by decide⟩ ⟨24218, by decide⟩ ⟨24219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137704) = [(24217, 2), (24218, 2), (24219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum000 (mem121 Elkies28.K28Q017.datum000 hm0) ⟨24217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum001 (mem121 Elkies28.K28Q017.datum001 hm1) ⟨24218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum002 (mem121 Elkies28.K28Q017.datum002 hm2) ⟨24219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137704

namespace Row137705
local instance : Fact (Nat.Prime 277157) := ⟨Elkies28.K28Q017.datum003.prime⟩
noncomputable def split : SplitData 277157 where
  t0 := Elkies28.K28Q017.datum003.translatedRoot
  t1 := Elkies28.K28Q017.datum004.translatedRoot
  t2 := Elkies28.K28Q017.datum005.translatedRoot
  exponent := Elkies28.K28Q017.datum003.exponent
  root0 := Elkies28.K28Q017.datum003.root
  root1 := Elkies28.K28Q017.datum004.root
  root2 := Elkies28.K28Q017.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24220, by decide⟩ ⟨24221, by decide⟩ ⟨24222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137705) = [(24220, 2), (24221, 2), (24222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum003 (mem121 Elkies28.K28Q017.datum003 hm0) ⟨24220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum004 (mem121 Elkies28.K28Q017.datum004 hm1) ⟨24221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum005 (mem121 Elkies28.K28Q017.datum005 hm2) ⟨24222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137705

namespace Row137706
local instance : Fact (Nat.Prime 277183) := ⟨Elkies28.K28Q017.datum009.prime⟩
noncomputable def split : SplitData 277183 where
  t0 := Elkies28.K28Q017.datum009.translatedRoot
  t1 := Elkies28.K28Q017.datum010.translatedRoot
  t2 := Elkies28.K28Q017.datum011.translatedRoot
  exponent := Elkies28.K28Q017.datum009.exponent
  root0 := Elkies28.K28Q017.datum009.root
  root1 := Elkies28.K28Q017.datum010.root
  root2 := Elkies28.K28Q017.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24226, by decide⟩ ⟨24227, by decide⟩ ⟨24228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137706) = [(24226, 2), (24227, 2), (24228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum009 (mem121 Elkies28.K28Q017.datum009 hm0) ⟨24226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum010 (mem121 Elkies28.K28Q017.datum010 hm1) ⟨24227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum011 (mem121 Elkies28.K28Q017.datum011 hm2) ⟨24228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137706

namespace Row137707
local instance : Fact (Nat.Prime 277427) := ⟨Elkies28.K28Q017.datum021.prime⟩
noncomputable def split : SplitData 277427 where
  t0 := Elkies28.K28Q017.datum021.translatedRoot
  t1 := Elkies28.K28Q017.datum022.translatedRoot
  t2 := Elkies28.K28Q017.datum023.translatedRoot
  exponent := Elkies28.K28Q017.datum021.exponent
  root0 := Elkies28.K28Q017.datum021.root
  root1 := Elkies28.K28Q017.datum022.root
  root2 := Elkies28.K28Q017.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24238, by decide⟩ ⟨24239, by decide⟩ ⟨24240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137707) = [(24238, 2), (24239, 2), (24240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum021 (mem121 Elkies28.K28Q017.datum021 hm0) ⟨24238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum022 (mem121 Elkies28.K28Q017.datum022 hm1) ⟨24239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum023 (mem121 Elkies28.K28Q017.datum023 hm2) ⟨24240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137707

namespace Row137708
local instance : Fact (Nat.Prime 277597) := ⟨Elkies28.K28Q017.datum030.prime⟩
noncomputable def split : SplitData 277597 where
  t0 := Elkies28.K28Q017.datum030.translatedRoot
  t1 := Elkies28.K28Q017.datum031.translatedRoot
  t2 := Elkies28.K28Q017.datum032.translatedRoot
  exponent := Elkies28.K28Q017.datum030.exponent
  root0 := Elkies28.K28Q017.datum030.root
  root1 := Elkies28.K28Q017.datum031.root
  root2 := Elkies28.K28Q017.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24247, by decide⟩ ⟨24248, by decide⟩ ⟨24249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137708) = [(24247, 2), (24248, 2), (24249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum030 (mem121 Elkies28.K28Q017.datum030 hm0) ⟨24247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum031 (mem121 Elkies28.K28Q017.datum031 hm1) ⟨24248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum032 (mem121 Elkies28.K28Q017.datum032 hm2) ⟨24249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137708

namespace Row137709
local instance : Fact (Nat.Prime 277793) := ⟨Elkies28.K28Q017.datum044.prime⟩
noncomputable def split : SplitData 277793 where
  t0 := Elkies28.K28Q017.datum044.translatedRoot
  t1 := Elkies28.K28Q017.datum045.translatedRoot
  t2 := Elkies28.K28Q017.datum046.translatedRoot
  exponent := Elkies28.K28Q017.datum044.exponent
  root0 := Elkies28.K28Q017.datum044.root
  root1 := Elkies28.K28Q017.datum045.root
  root2 := Elkies28.K28Q017.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24261, by decide⟩ ⟨24262, by decide⟩ ⟨24263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137709) = [(24261, 2), (24262, 2), (24263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum044 (mem121 Elkies28.K28Q017.datum044 hm0) ⟨24261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum045 (mem121 Elkies28.K28Q017.datum045 hm1) ⟨24262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum046 (mem121 Elkies28.K28Q017.datum046 hm2) ⟨24263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137709

namespace Row137710
local instance : Fact (Nat.Prime 277813) := ⟨Elkies28.K28Q017.datum047.prime⟩
noncomputable def split : SplitData 277813 where
  t0 := Elkies28.K28Q017.datum047.translatedRoot
  t1 := Elkies28.K28Q017.datum048.translatedRoot
  t2 := Elkies28.K28Q017.datum049.translatedRoot
  exponent := Elkies28.K28Q017.datum047.exponent
  root0 := Elkies28.K28Q017.datum047.root
  root1 := Elkies28.K28Q017.datum048.root
  root2 := Elkies28.K28Q017.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24264, by decide⟩ ⟨24265, by decide⟩ ⟨24266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137710) = [(24264, 2), (24265, 2), (24266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum047 (mem121 Elkies28.K28Q017.datum047 hm0) ⟨24264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum048 (mem121 Elkies28.K28Q017.datum048 hm1) ⟨24265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum049 (mem121 Elkies28.K28Q017.datum049 hm2) ⟨24266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137710

namespace Row137711
local instance : Fact (Nat.Prime 277883) := ⟨Elkies28.K28Q017.datum052.prime⟩
noncomputable def split : SplitData 277883 where
  t0 := Elkies28.K28Q017.datum052.translatedRoot
  t1 := Elkies28.K28Q017.datum053.translatedRoot
  t2 := Elkies28.K28Q017.datum054.translatedRoot
  exponent := Elkies28.K28Q017.datum052.exponent
  root0 := Elkies28.K28Q017.datum052.root
  root1 := Elkies28.K28Q017.datum053.root
  root2 := Elkies28.K28Q017.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24269, by decide⟩ ⟨24270, by decide⟩ ⟨24271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137711) = [(24269, 2), (24270, 2), (24271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum052 (mem121 Elkies28.K28Q017.datum052 hm0) ⟨24269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum053 (mem121 Elkies28.K28Q017.datum053 hm1) ⟨24270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum054 (mem121 Elkies28.K28Q017.datum054 hm2) ⟨24271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137711

namespace Row137712
local instance : Fact (Nat.Prime 277999) := ⟨Elkies28.K28Q017.datum059.prime⟩
noncomputable def split : SplitData 277999 where
  t0 := Elkies28.K28Q017.datum059.translatedRoot
  t1 := Elkies28.K28Q017.datum060.translatedRoot
  t2 := Elkies28.K28Q017.datum061.translatedRoot
  exponent := Elkies28.K28Q017.datum059.exponent
  root0 := Elkies28.K28Q017.datum059.root
  root1 := Elkies28.K28Q017.datum060.root
  root2 := Elkies28.K28Q017.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24276, by decide⟩ ⟨24277, by decide⟩ ⟨24278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137712) = [(24276, 2), (24277, 2), (24278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum059 (mem121 Elkies28.K28Q017.datum059 hm0) ⟨24276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum060 (mem121 Elkies28.K28Q017.datum060 hm1) ⟨24277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum061 (mem121 Elkies28.K28Q017.datum061 hm2) ⟨24278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137712

namespace Row137713
local instance : Fact (Nat.Prime 278123) := ⟨Elkies28.K28Q017.datum069.prime⟩
noncomputable def split : SplitData 278123 where
  t0 := Elkies28.K28Q017.datum069.translatedRoot
  t1 := Elkies28.K28Q017.datum070.translatedRoot
  t2 := Elkies28.K28Q017.datum071.translatedRoot
  exponent := Elkies28.K28Q017.datum069.exponent
  root0 := Elkies28.K28Q017.datum069.root
  root1 := Elkies28.K28Q017.datum070.root
  root2 := Elkies28.K28Q017.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24286, by decide⟩ ⟨24287, by decide⟩ ⟨24288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137713) = [(24286, 2), (24287, 2), (24288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum069 (mem121 Elkies28.K28Q017.datum069 hm0) ⟨24286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum070 (mem121 Elkies28.K28Q017.datum070 hm1) ⟨24287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum071 (mem121 Elkies28.K28Q017.datum071 hm2) ⟨24288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137713

namespace Row137714
local instance : Fact (Nat.Prime 278177) := ⟨Elkies28.K28Q017.datum075.prime⟩
noncomputable def split : SplitData 278177 where
  t0 := Elkies28.K28Q017.datum075.translatedRoot
  t1 := Elkies28.K28Q017.datum076.translatedRoot
  t2 := Elkies28.K28Q017.datum077.translatedRoot
  exponent := Elkies28.K28Q017.datum075.exponent
  root0 := Elkies28.K28Q017.datum075.root
  root1 := Elkies28.K28Q017.datum076.root
  root2 := Elkies28.K28Q017.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24292, by decide⟩ ⟨24293, by decide⟩ ⟨24294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137714) = [(24292, 2), (24293, 2), (24294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum075 (mem121 Elkies28.K28Q017.datum075 hm0) ⟨24292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum076 (mem121 Elkies28.K28Q017.datum076 hm1) ⟨24293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum077 (mem121 Elkies28.K28Q017.datum077 hm2) ⟨24294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137714

namespace Row137715
local instance : Fact (Nat.Prime 278261) := ⟨Elkies28.K28Q017.datum082.prime⟩
noncomputable def split : SplitData 278261 where
  t0 := Elkies28.K28Q017.datum082.translatedRoot
  t1 := Elkies28.K28Q017.datum083.translatedRoot
  t2 := Elkies28.K28Q017.datum084.translatedRoot
  exponent := Elkies28.K28Q017.datum082.exponent
  root0 := Elkies28.K28Q017.datum082.root
  root1 := Elkies28.K28Q017.datum083.root
  root2 := Elkies28.K28Q017.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24299, by decide⟩ ⟨24300, by decide⟩ ⟨24301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137715) = [(24299, 2), (24300, 2), (24301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum082 (mem121 Elkies28.K28Q017.datum082 hm0) ⟨24299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum083 (mem121 Elkies28.K28Q017.datum083 hm1) ⟨24300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum084 (mem121 Elkies28.K28Q017.datum084 hm2) ⟨24301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137715

namespace Row137716
local instance : Fact (Nat.Prime 278489) := ⟨Elkies28.K28Q017.datum094.prime⟩
noncomputable def split : SplitData 278489 where
  t0 := Elkies28.K28Q017.datum094.translatedRoot
  t1 := Elkies28.K28Q017.datum095.translatedRoot
  t2 := Elkies28.K28Q017.datum096.translatedRoot
  exponent := Elkies28.K28Q017.datum094.exponent
  root0 := Elkies28.K28Q017.datum094.root
  root1 := Elkies28.K28Q017.datum095.root
  root2 := Elkies28.K28Q017.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24311, by decide⟩ ⟨24312, by decide⟩ ⟨24313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137716) = [(24311, 2), (24312, 2), (24313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum094 (mem121 Elkies28.K28Q017.datum094 hm0) ⟨24311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum095 (mem121 Elkies28.K28Q017.datum095 hm1) ⟨24312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum096 (mem121 Elkies28.K28Q017.datum096 hm2) ⟨24313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137716

namespace Row137717
local instance : Fact (Nat.Prime 278491) := ⟨Elkies28.K28Q017.datum097.prime⟩
noncomputable def split : SplitData 278491 where
  t0 := Elkies28.K28Q017.datum097.translatedRoot
  t1 := Elkies28.K28Q017.datum098.translatedRoot
  t2 := Elkies28.K28Q017.datum099.translatedRoot
  exponent := Elkies28.K28Q017.datum097.exponent
  root0 := Elkies28.K28Q017.datum097.root
  root1 := Elkies28.K28Q017.datum098.root
  root2 := Elkies28.K28Q017.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24314, by decide⟩ ⟨24315, by decide⟩ ⟨24316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137717) = [(24314, 2), (24315, 2), (24316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum097 (mem121 Elkies28.K28Q017.datum097 hm0) ⟨24314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum098 (mem121 Elkies28.K28Q017.datum098 hm1) ⟨24315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum099 (mem121 Elkies28.K28Q017.datum099 hm2) ⟨24316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137717

namespace Row137718
local instance : Fact (Nat.Prime 278497) := ⟨Elkies28.K28Q017.datum100.prime⟩
noncomputable def split : SplitData 278497 where
  t0 := Elkies28.K28Q017.datum100.translatedRoot
  t1 := Elkies28.K28Q017.datum101.translatedRoot
  t2 := Elkies28.K28Q017.datum102.translatedRoot
  exponent := Elkies28.K28Q017.datum100.exponent
  root0 := Elkies28.K28Q017.datum100.root
  root1 := Elkies28.K28Q017.datum101.root
  root2 := Elkies28.K28Q017.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24317, by decide⟩ ⟨24318, by decide⟩ ⟨24319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137718) = [(24317, 2), (24318, 2), (24319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum100 (mem121 Elkies28.K28Q017.datum100 hm0) ⟨24317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum101 (mem121 Elkies28.K28Q017.datum101 hm1) ⟨24318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum102 (mem121 Elkies28.K28Q017.datum102 hm2) ⟨24319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137718

namespace Row137719
local instance : Fact (Nat.Prime 278717) := ⟨Elkies28.K28Q017.datum117.prime⟩
noncomputable def split : SplitData 278717 where
  t0 := Elkies28.K28Q017.datum117.translatedRoot
  t1 := Elkies28.K28Q017.datum118.translatedRoot
  t2 := Elkies28.K28Q017.datum119.translatedRoot
  exponent := Elkies28.K28Q017.datum117.exponent
  root0 := Elkies28.K28Q017.datum117.root
  root1 := Elkies28.K28Q017.datum118.root
  root2 := Elkies28.K28Q017.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24334, by decide⟩ ⟨24335, by decide⟩ ⟨24336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137719) = [(24334, 2), (24335, 2), (24336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum117 (mem121 Elkies28.K28Q017.datum117 hm0) ⟨24334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum118 (mem121 Elkies28.K28Q017.datum118 hm1) ⟨24335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum119 (mem121 Elkies28.K28Q017.datum119 hm2) ⟨24336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137719

namespace Row137720
local instance : Fact (Nat.Prime 278801) := ⟨Elkies28.K28Q017.datum124.prime⟩
noncomputable def split : SplitData 278801 where
  t0 := Elkies28.K28Q017.datum124.translatedRoot
  t1 := Elkies28.K28Q017.datum125.translatedRoot
  t2 := Elkies28.K28Q017.datum126.translatedRoot
  exponent := Elkies28.K28Q017.datum124.exponent
  root0 := Elkies28.K28Q017.datum124.root
  root1 := Elkies28.K28Q017.datum125.root
  root2 := Elkies28.K28Q017.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24341, by decide⟩ ⟨24342, by decide⟩ ⟨24343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137720) = [(24341, 2), (24342, 2), (24343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum124 (mem121 Elkies28.K28Q017.datum124 hm0) ⟨24341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum125 (mem121 Elkies28.K28Q017.datum125 hm1) ⟨24342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum126 (mem121 Elkies28.K28Q017.datum126 hm2) ⟨24343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137720

namespace Row137721
local instance : Fact (Nat.Prime 279023) := ⟨Elkies28.K28Q017.datum140.prime⟩
noncomputable def split : SplitData 279023 where
  t0 := Elkies28.K28Q017.datum140.translatedRoot
  t1 := Elkies28.K28Q017.datum141.translatedRoot
  t2 := Elkies28.K28Q017.datum142.translatedRoot
  exponent := Elkies28.K28Q017.datum140.exponent
  root0 := Elkies28.K28Q017.datum140.root
  root1 := Elkies28.K28Q017.datum141.root
  root2 := Elkies28.K28Q017.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24357, by decide⟩ ⟨24358, by decide⟩ ⟨24359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137721) = [(24357, 2), (24358, 2), (24359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum140 (mem121 Elkies28.K28Q017.datum140 hm0) ⟨24357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum141 (mem121 Elkies28.K28Q017.datum141 hm1) ⟨24358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum142 (mem121 Elkies28.K28Q017.datum142 hm2) ⟨24359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137721

namespace Row137722
local instance : Fact (Nat.Prime 279047) := ⟨Elkies28.K28Q017.datum144.prime⟩
noncomputable def split : SplitData 279047 where
  t0 := Elkies28.K28Q017.datum144.translatedRoot
  t1 := Elkies28.K28Q017.datum145.translatedRoot
  t2 := Elkies28.K28Q017.datum146.translatedRoot
  exponent := Elkies28.K28Q017.datum144.exponent
  root0 := Elkies28.K28Q017.datum144.root
  root1 := Elkies28.K28Q017.datum145.root
  root2 := Elkies28.K28Q017.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24361, by decide⟩ ⟨24362, by decide⟩ ⟨24363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137722) = [(24361, 2), (24362, 2), (24363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum144 (mem121 Elkies28.K28Q017.datum144 hm0) ⟨24361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum145 (mem121 Elkies28.K28Q017.datum145 hm1) ⟨24362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum146 (mem121 Elkies28.K28Q017.datum146 hm2) ⟨24363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137722

namespace Row137723
local instance : Fact (Nat.Prime 279203) := ⟨Elkies28.K28Q017.datum155.prime⟩
noncomputable def split : SplitData 279203 where
  t0 := Elkies28.K28Q017.datum155.translatedRoot
  t1 := Elkies28.K28Q017.datum156.translatedRoot
  t2 := Elkies28.K28Q017.datum157.translatedRoot
  exponent := Elkies28.K28Q017.datum155.exponent
  root0 := Elkies28.K28Q017.datum155.root
  root1 := Elkies28.K28Q017.datum156.root
  root2 := Elkies28.K28Q017.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24372, by decide⟩ ⟨24373, by decide⟩ ⟨24374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137723) = [(24372, 2), (24373, 2), (24374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum155 (mem121 Elkies28.K28Q017.datum155 hm0) ⟨24372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum156 (mem121 Elkies28.K28Q017.datum156 hm1) ⟨24373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum157 (mem121 Elkies28.K28Q017.datum157 hm2) ⟨24374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137723

namespace Row137724
local instance : Fact (Nat.Prime 279211) := ⟨Elkies28.K28Q017.datum158.prime⟩
noncomputable def split : SplitData 279211 where
  t0 := Elkies28.K28Q017.datum158.translatedRoot
  t1 := Elkies28.K28Q017.datum159.translatedRoot
  t2 := Elkies28.K28Q017.datum160.translatedRoot
  exponent := Elkies28.K28Q017.datum158.exponent
  root0 := Elkies28.K28Q017.datum158.root
  root1 := Elkies28.K28Q017.datum159.root
  root2 := Elkies28.K28Q017.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24375, by decide⟩ ⟨24376, by decide⟩ ⟨24377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137724) = [(24375, 2), (24376, 2), (24377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum158 (mem121 Elkies28.K28Q017.datum158 hm0) ⟨24375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum159 (mem121 Elkies28.K28Q017.datum159 hm1) ⟨24376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum160 (mem121 Elkies28.K28Q017.datum160 hm2) ⟨24377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137724

namespace Row137725
local instance : Fact (Nat.Prime 279337) := ⟨Elkies28.K28Q017.datum165.prime⟩
noncomputable def split : SplitData 279337 where
  t0 := Elkies28.K28Q017.datum165.translatedRoot
  t1 := Elkies28.K28Q017.datum166.translatedRoot
  t2 := Elkies28.K28Q017.datum167.translatedRoot
  exponent := Elkies28.K28Q017.datum165.exponent
  root0 := Elkies28.K28Q017.datum165.root
  root1 := Elkies28.K28Q017.datum166.root
  root2 := Elkies28.K28Q017.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24382, by decide⟩ ⟨24383, by decide⟩ ⟨24384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137725) = [(24382, 2), (24383, 2), (24384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum165 (mem121 Elkies28.K28Q017.datum165 hm0) ⟨24382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum166 (mem121 Elkies28.K28Q017.datum166 hm1) ⟨24383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum167 (mem121 Elkies28.K28Q017.datum167 hm2) ⟨24384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137725

namespace Row137726
local instance : Fact (Nat.Prime 279353) := ⟨Elkies28.K28Q017.datum168.prime⟩
noncomputable def split : SplitData 279353 where
  t0 := Elkies28.K28Q017.datum168.translatedRoot
  t1 := Elkies28.K28Q017.datum169.translatedRoot
  t2 := Elkies28.K28Q017.datum170.translatedRoot
  exponent := Elkies28.K28Q017.datum168.exponent
  root0 := Elkies28.K28Q017.datum168.root
  root1 := Elkies28.K28Q017.datum169.root
  root2 := Elkies28.K28Q017.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24385, by decide⟩ ⟨24386, by decide⟩ ⟨24387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137726) = [(24385, 2), (24386, 2), (24387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum168 (mem121 Elkies28.K28Q017.datum168 hm0) ⟨24385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum169 (mem121 Elkies28.K28Q017.datum169 hm1) ⟨24386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum170 (mem121 Elkies28.K28Q017.datum170 hm2) ⟨24387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137726

namespace Row137727
local instance : Fact (Nat.Prime 279407) := ⟨Elkies28.K28Q017.datum171.prime⟩
noncomputable def split : SplitData 279407 where
  t0 := Elkies28.K28Q017.datum171.translatedRoot
  t1 := Elkies28.K28Q017.datum172.translatedRoot
  t2 := Elkies28.K28Q017.datum173.translatedRoot
  exponent := Elkies28.K28Q017.datum171.exponent
  root0 := Elkies28.K28Q017.datum171.root
  root1 := Elkies28.K28Q017.datum172.root
  root2 := Elkies28.K28Q017.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24388, by decide⟩ ⟨24389, by decide⟩ ⟨24390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137727) = [(24388, 2), (24389, 2), (24390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ Elkies28.K28C121.rawData := by simp [Elkies28.K28C121.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum171 (mem121 Elkies28.K28Q017.datum171 hm0) ⟨24388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum172 (mem121 Elkies28.K28Q017.datum172 hm1) ⟨24389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum173 (mem121 Elkies28.K28Q017.datum173 hm2) ⟨24390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137727

namespace Row137728
local instance : Fact (Nat.Prime 279583) := ⟨Elkies28.K28Q017.datum184.prime⟩
noncomputable def split : SplitData 279583 where
  t0 := Elkies28.K28Q017.datum184.translatedRoot
  t1 := Elkies28.K28Q017.datum185.translatedRoot
  t2 := Elkies28.K28Q017.datum186.translatedRoot
  exponent := Elkies28.K28Q017.datum184.exponent
  root0 := Elkies28.K28Q017.datum184.root
  root1 := Elkies28.K28Q017.datum185.root
  root2 := Elkies28.K28Q017.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24401, by decide⟩ ⟨24402, by decide⟩ ⟨24403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137728) = [(24401, 2), (24402, 2), (24403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum184 (mem122 Elkies28.K28Q017.datum184 hm0) ⟨24401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum185 (mem122 Elkies28.K28Q017.datum185 hm1) ⟨24402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum186 (mem122 Elkies28.K28Q017.datum186 hm2) ⟨24403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137728

namespace Row137729
local instance : Fact (Nat.Prime 279823) := ⟨Elkies28.K28Q017.datum198.prime⟩
noncomputable def split : SplitData 279823 where
  t0 := Elkies28.K28Q017.datum198.translatedRoot
  t1 := Elkies28.K28Q017.datum199.translatedRoot
  t2 := Elkies28.K28Q017.datum200.translatedRoot
  exponent := Elkies28.K28Q017.datum198.exponent
  root0 := Elkies28.K28Q017.datum198.root
  root1 := Elkies28.K28Q017.datum199.root
  root2 := Elkies28.K28Q017.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24415, by decide⟩ ⟨24416, by decide⟩ ⟨24417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137729) = [(24415, 2), (24416, 2), (24417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum198 (mem122 Elkies28.K28Q017.datum198 hm0) ⟨24415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum199 (mem122 Elkies28.K28Q017.datum199 hm1) ⟨24416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum200 (mem122 Elkies28.K28Q017.datum200 hm2) ⟨24417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137729

namespace Row137730
local instance : Fact (Nat.Prime 280069) := ⟨Elkies28.K28Q017.datum213.prime⟩
noncomputable def split : SplitData 280069 where
  t0 := Elkies28.K28Q017.datum213.translatedRoot
  t1 := Elkies28.K28Q017.datum214.translatedRoot
  t2 := Elkies28.K28Q017.datum215.translatedRoot
  exponent := Elkies28.K28Q017.datum213.exponent
  root0 := Elkies28.K28Q017.datum213.root
  root1 := Elkies28.K28Q017.datum214.root
  root2 := Elkies28.K28Q017.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24430, by decide⟩ ⟨24431, by decide⟩ ⟨24432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137730) = [(24430, 2), (24431, 2), (24432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum213 (mem122 Elkies28.K28Q017.datum213 hm0) ⟨24430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum214 (mem122 Elkies28.K28Q017.datum214 hm1) ⟨24431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum215 (mem122 Elkies28.K28Q017.datum215 hm2) ⟨24432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137730

namespace Row137731
local instance : Fact (Nat.Prime 280097) := ⟨Elkies28.K28Q017.datum216.prime⟩
noncomputable def split : SplitData 280097 where
  t0 := Elkies28.K28Q017.datum216.translatedRoot
  t1 := Elkies28.K28Q017.datum217.translatedRoot
  t2 := Elkies28.K28Q017.datum218.translatedRoot
  exponent := Elkies28.K28Q017.datum216.exponent
  root0 := Elkies28.K28Q017.datum216.root
  root1 := Elkies28.K28Q017.datum217.root
  root2 := Elkies28.K28Q017.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24433, by decide⟩ ⟨24434, by decide⟩ ⟨24435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137731) = [(24433, 2), (24434, 2), (24435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum216 (mem122 Elkies28.K28Q017.datum216 hm0) ⟨24433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum217 (mem122 Elkies28.K28Q017.datum217 hm1) ⟨24434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum218 (mem122 Elkies28.K28Q017.datum218 hm2) ⟨24435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137731

namespace Row137732
local instance : Fact (Nat.Prime 280099) := ⟨Elkies28.K28Q017.datum219.prime⟩
noncomputable def split : SplitData 280099 where
  t0 := Elkies28.K28Q017.datum219.translatedRoot
  t1 := Elkies28.K28Q017.datum220.translatedRoot
  t2 := Elkies28.K28Q017.datum221.translatedRoot
  exponent := Elkies28.K28Q017.datum219.exponent
  root0 := Elkies28.K28Q017.datum219.root
  root1 := Elkies28.K28Q017.datum220.root
  root2 := Elkies28.K28Q017.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24436, by decide⟩ ⟨24437, by decide⟩ ⟨24438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137732) = [(24436, 2), (24437, 2), (24438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum219 (mem122 Elkies28.K28Q017.datum219 hm0) ⟨24436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum220 (mem122 Elkies28.K28Q017.datum220 hm1) ⟨24437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum221 (mem122 Elkies28.K28Q017.datum221 hm2) ⟨24438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137732

namespace Row137733
local instance : Fact (Nat.Prime 280103) := ⟨Elkies28.K28Q017.datum222.prime⟩
noncomputable def split : SplitData 280103 where
  t0 := Elkies28.K28Q017.datum222.translatedRoot
  t1 := Elkies28.K28Q017.datum223.translatedRoot
  t2 := Elkies28.K28Q017.datum224.translatedRoot
  exponent := Elkies28.K28Q017.datum222.exponent
  root0 := Elkies28.K28Q017.datum222.root
  root1 := Elkies28.K28Q017.datum223.root
  root2 := Elkies28.K28Q017.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24439, by decide⟩ ⟨24440, by decide⟩ ⟨24441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137733) = [(24439, 2), (24440, 2), (24441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum222 (mem122 Elkies28.K28Q017.datum222 hm0) ⟨24439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum223 (mem122 Elkies28.K28Q017.datum223 hm1) ⟨24440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum224 (mem122 Elkies28.K28Q017.datum224 hm2) ⟨24441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137733

namespace Row137734
local instance : Fact (Nat.Prime 280183) := ⟨Elkies28.K28Q017.datum227.prime⟩
noncomputable def split : SplitData 280183 where
  t0 := Elkies28.K28Q017.datum227.translatedRoot
  t1 := Elkies28.K28Q017.datum228.translatedRoot
  t2 := Elkies28.K28Q017.datum229.translatedRoot
  exponent := Elkies28.K28Q017.datum227.exponent
  root0 := Elkies28.K28Q017.datum227.root
  root1 := Elkies28.K28Q017.datum228.root
  root2 := Elkies28.K28Q017.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24444, by decide⟩ ⟨24445, by decide⟩ ⟨24446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137734) = [(24444, 2), (24445, 2), (24446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum227 (mem122 Elkies28.K28Q017.datum227 hm0) ⟨24444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum228 (mem122 Elkies28.K28Q017.datum228 hm1) ⟨24445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum229 (mem122 Elkies28.K28Q017.datum229 hm2) ⟨24446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137734

namespace Row137735
local instance : Fact (Nat.Prime 280207) := ⟨Elkies28.K28Q017.datum231.prime⟩
noncomputable def split : SplitData 280207 where
  t0 := Elkies28.K28Q017.datum231.translatedRoot
  t1 := Elkies28.K28Q017.datum232.translatedRoot
  t2 := Elkies28.K28Q017.datum233.translatedRoot
  exponent := Elkies28.K28Q017.datum231.exponent
  root0 := Elkies28.K28Q017.datum231.root
  root1 := Elkies28.K28Q017.datum232.root
  root2 := Elkies28.K28Q017.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24448, by decide⟩ ⟨24449, by decide⟩ ⟨24450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137735) = [(24448, 2), (24449, 2), (24450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum231 (mem122 Elkies28.K28Q017.datum231 hm0) ⟨24448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum232 (mem122 Elkies28.K28Q017.datum232 hm1) ⟨24449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum233 (mem122 Elkies28.K28Q017.datum233 hm2) ⟨24450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137735

namespace Row137736
local instance : Fact (Nat.Prime 280219) := ⟨Elkies28.K28Q017.datum234.prime⟩
noncomputable def split : SplitData 280219 where
  t0 := Elkies28.K28Q017.datum234.translatedRoot
  t1 := Elkies28.K28Q017.datum235.translatedRoot
  t2 := Elkies28.K28Q017.datum236.translatedRoot
  exponent := Elkies28.K28Q017.datum234.exponent
  root0 := Elkies28.K28Q017.datum234.root
  root1 := Elkies28.K28Q017.datum235.root
  root2 := Elkies28.K28Q017.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24451, by decide⟩ ⟨24452, by decide⟩ ⟨24453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137736) = [(24451, 2), (24452, 2), (24453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum234 (mem122 Elkies28.K28Q017.datum234 hm0) ⟨24451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum235 (mem122 Elkies28.K28Q017.datum235 hm1) ⟨24452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum236 (mem122 Elkies28.K28Q017.datum236 hm2) ⟨24453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137736

namespace Row137737
local instance : Fact (Nat.Prime 280229) := ⟨Elkies28.K28Q017.datum237.prime⟩
noncomputable def split : SplitData 280229 where
  t0 := Elkies28.K28Q017.datum237.translatedRoot
  t1 := Elkies28.K28Q017.datum238.translatedRoot
  t2 := Elkies28.K28Q017.datum239.translatedRoot
  exponent := Elkies28.K28Q017.datum237.exponent
  root0 := Elkies28.K28Q017.datum237.root
  root1 := Elkies28.K28Q017.datum238.root
  root2 := Elkies28.K28Q017.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24454, by decide⟩ ⟨24455, by decide⟩ ⟨24456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137737) = [(24454, 2), (24455, 2), (24456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum237 (mem122 Elkies28.K28Q017.datum237 hm0) ⟨24454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum238 (mem122 Elkies28.K28Q017.datum238 hm1) ⟨24455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum239 (mem122 Elkies28.K28Q017.datum239 hm2) ⟨24456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137737

namespace Row137738
local instance : Fact (Nat.Prime 280537) := ⟨Elkies28.K28Q017.datum253.prime⟩
noncomputable def split : SplitData 280537 where
  t0 := Elkies28.K28Q017.datum253.translatedRoot
  t1 := Elkies28.K28Q017.datum254.translatedRoot
  t2 := Elkies28.K28Q017.datum255.translatedRoot
  exponent := Elkies28.K28Q017.datum253.exponent
  root0 := Elkies28.K28Q017.datum253.root
  root1 := Elkies28.K28Q017.datum254.root
  root2 := Elkies28.K28Q017.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24470, by decide⟩ ⟨24471, by decide⟩ ⟨24472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137738) = [(24470, 2), (24471, 2), (24472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum253 (mem122 Elkies28.K28Q017.datum253 hm0) ⟨24470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum254 (mem122 Elkies28.K28Q017.datum254 hm1) ⟨24471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum255 (mem122 Elkies28.K28Q017.datum255 hm2) ⟨24472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137738

namespace Row137739
local instance : Fact (Nat.Prime 280583) := ⟨Elkies28.K28Q017.datum256.prime⟩
noncomputable def split : SplitData 280583 where
  t0 := Elkies28.K28Q017.datum256.translatedRoot
  t1 := Elkies28.K28Q017.datum257.translatedRoot
  t2 := Elkies28.K28Q017.datum258.translatedRoot
  exponent := Elkies28.K28Q017.datum256.exponent
  root0 := Elkies28.K28Q017.datum256.root
  root1 := Elkies28.K28Q017.datum257.root
  root2 := Elkies28.K28Q017.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24473, by decide⟩ ⟨24474, by decide⟩ ⟨24475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137739) = [(24473, 2), (24474, 2), (24475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum256 (mem122 Elkies28.K28Q017.datum256 hm0) ⟨24473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum257 (mem122 Elkies28.K28Q017.datum257 hm1) ⟨24474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum258 (mem122 Elkies28.K28Q017.datum258 hm2) ⟨24475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137739

namespace Row137740
local instance : Fact (Nat.Prime 280603) := ⟨Elkies28.K28Q017.datum261.prime⟩
noncomputable def split : SplitData 280603 where
  t0 := Elkies28.K28Q017.datum261.translatedRoot
  t1 := Elkies28.K28Q017.datum262.translatedRoot
  t2 := Elkies28.K28Q017.datum263.translatedRoot
  exponent := Elkies28.K28Q017.datum261.exponent
  root0 := Elkies28.K28Q017.datum261.root
  root1 := Elkies28.K28Q017.datum262.root
  root2 := Elkies28.K28Q017.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24478, by decide⟩ ⟨24479, by decide⟩ ⟨24480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137740) = [(24478, 2), (24479, 2), (24480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum261 (mem122 Elkies28.K28Q017.datum261 hm0) ⟨24478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum262 (mem122 Elkies28.K28Q017.datum262 hm1) ⟨24479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum263 (mem122 Elkies28.K28Q017.datum263 hm2) ⟨24480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137740

namespace Row137741
local instance : Fact (Nat.Prime 280967) := ⟨Elkies28.K28Q017.datum293.prime⟩
noncomputable def split : SplitData 280967 where
  t0 := Elkies28.K28Q017.datum293.translatedRoot
  t1 := Elkies28.K28Q017.datum294.translatedRoot
  t2 := Elkies28.K28Q017.datum295.translatedRoot
  exponent := Elkies28.K28Q017.datum293.exponent
  root0 := Elkies28.K28Q017.datum293.root
  root1 := Elkies28.K28Q017.datum294.root
  root2 := Elkies28.K28Q017.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24510, by decide⟩ ⟨24511, by decide⟩ ⟨24512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137741) = [(24510, 2), (24511, 2), (24512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum293 (mem122 Elkies28.K28Q017.datum293 hm0) ⟨24510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum294 (mem122 Elkies28.K28Q017.datum294 hm1) ⟨24511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum295 (mem122 Elkies28.K28Q017.datum295 hm2) ⟨24512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137741

namespace Row137742
local instance : Fact (Nat.Prime 281053) := ⟨Elkies28.K28Q017.datum298.prime⟩
noncomputable def split : SplitData 281053 where
  t0 := Elkies28.K28Q017.datum298.translatedRoot
  t1 := Elkies28.K28Q017.datum299.translatedRoot
  t2 := Elkies28.K28Q017.datum300.translatedRoot
  exponent := Elkies28.K28Q017.datum298.exponent
  root0 := Elkies28.K28Q017.datum298.root
  root1 := Elkies28.K28Q017.datum299.root
  root2 := Elkies28.K28Q017.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24515, by decide⟩ ⟨24516, by decide⟩ ⟨24517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137742) = [(24515, 2), (24516, 2), (24517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum298 (mem122 Elkies28.K28Q017.datum298 hm0) ⟨24515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum299 (mem122 Elkies28.K28Q017.datum299 hm1) ⟨24516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum300 (mem122 Elkies28.K28Q017.datum300 hm2) ⟨24517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137742

namespace Row137743
local instance : Fact (Nat.Prime 281153) := ⟨Elkies28.K28Q017.datum304.prime⟩
noncomputable def split : SplitData 281153 where
  t0 := Elkies28.K28Q017.datum304.translatedRoot
  t1 := Elkies28.K28Q017.datum305.translatedRoot
  t2 := Elkies28.K28Q017.datum306.translatedRoot
  exponent := Elkies28.K28Q017.datum304.exponent
  root0 := Elkies28.K28Q017.datum304.root
  root1 := Elkies28.K28Q017.datum305.root
  root2 := Elkies28.K28Q017.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24521, by decide⟩ ⟨24522, by decide⟩ ⟨24523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137743) = [(24521, 2), (24522, 2), (24523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum304 (mem122 Elkies28.K28Q017.datum304 hm0) ⟨24521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum305 (mem122 Elkies28.K28Q017.datum305 hm1) ⟨24522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum306 (mem122 Elkies28.K28Q017.datum306 hm2) ⟨24523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137743

namespace Row137744
local instance : Fact (Nat.Prime 281297) := ⟨Elkies28.K28Q017.datum313.prime⟩
noncomputable def split : SplitData 281297 where
  t0 := Elkies28.K28Q017.datum313.translatedRoot
  t1 := Elkies28.K28Q017.datum314.translatedRoot
  t2 := Elkies28.K28Q017.datum315.translatedRoot
  exponent := Elkies28.K28Q017.datum313.exponent
  root0 := Elkies28.K28Q017.datum313.root
  root1 := Elkies28.K28Q017.datum314.root
  root2 := Elkies28.K28Q017.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24530, by decide⟩ ⟨24531, by decide⟩ ⟨24532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137744) = [(24530, 2), (24531, 2), (24532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum313 (mem122 Elkies28.K28Q017.datum313 hm0) ⟨24530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum314 (mem122 Elkies28.K28Q017.datum314 hm1) ⟨24531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum315 (mem122 Elkies28.K28Q017.datum315 hm2) ⟨24532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137744

namespace Row137745
local instance : Fact (Nat.Prime 281327) := ⟨Elkies28.K28Q017.datum318.prime⟩
noncomputable def split : SplitData 281327 where
  t0 := Elkies28.K28Q017.datum318.translatedRoot
  t1 := Elkies28.K28Q017.datum319.translatedRoot
  t2 := Elkies28.K28Q017.datum320.translatedRoot
  exponent := Elkies28.K28Q017.datum318.exponent
  root0 := Elkies28.K28Q017.datum318.root
  root1 := Elkies28.K28Q017.datum319.root
  root2 := Elkies28.K28Q017.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24535, by decide⟩ ⟨24536, by decide⟩ ⟨24537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137745) = [(24535, 2), (24536, 2), (24537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum318 (mem122 Elkies28.K28Q017.datum318 hm0) ⟨24535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum319 (mem122 Elkies28.K28Q017.datum319 hm1) ⟨24536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum320 (mem122 Elkies28.K28Q017.datum320 hm2) ⟨24537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137745

namespace Row137746
local instance : Fact (Nat.Prime 281549) := ⟨Elkies28.K28Q017.datum326.prime⟩
noncomputable def split : SplitData 281549 where
  t0 := Elkies28.K28Q017.datum326.translatedRoot
  t1 := Elkies28.K28Q017.datum327.translatedRoot
  t2 := Elkies28.K28Q017.datum328.translatedRoot
  exponent := Elkies28.K28Q017.datum326.exponent
  root0 := Elkies28.K28Q017.datum326.root
  root1 := Elkies28.K28Q017.datum327.root
  root2 := Elkies28.K28Q017.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24543, by decide⟩ ⟨24544, by decide⟩ ⟨24545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137746) = [(24543, 2), (24544, 2), (24545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum326 (mem122 Elkies28.K28Q017.datum326 hm0) ⟨24543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum327 (mem122 Elkies28.K28Q017.datum327 hm1) ⟨24544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum328 (mem122 Elkies28.K28Q017.datum328 hm2) ⟨24545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137746

namespace Row137747
local instance : Fact (Nat.Prime 281579) := ⟨Elkies28.K28Q017.datum330.prime⟩
noncomputable def split : SplitData 281579 where
  t0 := Elkies28.K28Q017.datum330.translatedRoot
  t1 := Elkies28.K28Q017.datum331.translatedRoot
  t2 := Elkies28.K28Q017.datum332.translatedRoot
  exponent := Elkies28.K28Q017.datum330.exponent
  root0 := Elkies28.K28Q017.datum330.root
  root1 := Elkies28.K28Q017.datum331.root
  root2 := Elkies28.K28Q017.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24547, by decide⟩ ⟨24548, by decide⟩ ⟨24549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137747) = [(24547, 2), (24548, 2), (24549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum330 (mem122 Elkies28.K28Q017.datum330 hm0) ⟨24547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum331 (mem122 Elkies28.K28Q017.datum331 hm1) ⟨24548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum332 (mem122 Elkies28.K28Q017.datum332 hm2) ⟨24549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137747

def part000 : List (Fin 149155) := [rowFin 137648, rowFin 137649, rowFin 137650, rowFin 137651, rowFin 137652, rowFin 137653, rowFin 137654, rowFin 137655, rowFin 137656, rowFin 137657]

def part001 : List (Fin 149155) := [rowFin 137658, rowFin 137659, rowFin 137660, rowFin 137661, rowFin 137662, rowFin 137663, rowFin 137664, rowFin 137665, rowFin 137666, rowFin 137667]

def part002 : List (Fin 149155) := [rowFin 137668, rowFin 137669, rowFin 137670, rowFin 137671, rowFin 137672, rowFin 137673, rowFin 137674, rowFin 137675, rowFin 137676, rowFin 137677]

def part003 : List (Fin 149155) := [rowFin 137678, rowFin 137679, rowFin 137680, rowFin 137681, rowFin 137682, rowFin 137683, rowFin 137684, rowFin 137685, rowFin 137686, rowFin 137687]

def part004 : List (Fin 149155) := [rowFin 137688, rowFin 137689, rowFin 137690, rowFin 137691, rowFin 137692, rowFin 137693, rowFin 137694, rowFin 137695, rowFin 137696, rowFin 137697]

def part005 : List (Fin 149155) := [rowFin 137698, rowFin 137699, rowFin 137700, rowFin 137701, rowFin 137702, rowFin 137703, rowFin 137704, rowFin 137705, rowFin 137706, rowFin 137707]

def part006 : List (Fin 149155) := [rowFin 137708, rowFin 137709, rowFin 137710, rowFin 137711, rowFin 137712, rowFin 137713, rowFin 137714, rowFin 137715, rowFin 137716, rowFin 137717]

def part007 : List (Fin 149155) := [rowFin 137718, rowFin 137719, rowFin 137720, rowFin 137721, rowFin 137722, rowFin 137723, rowFin 137724, rowFin 137725, rowFin 137726, rowFin 137727]

def part008 : List (Fin 149155) := [rowFin 137728, rowFin 137729, rowFin 137730, rowFin 137731, rowFin 137732, rowFin 137733, rowFin 137734, rowFin 137735, rowFin 137736, rowFin 137737]

def part009 : List (Fin 149155) := [rowFin 137738, rowFin 137739, rowFin 137740, rowFin 137741, rowFin 137742, rowFin 137743, rowFin 137744, rowFin 137745, rowFin 137746, rowFin 137747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137648.done (And.intro Row137649.done (And.intro Row137650.done (And.intro Row137651.done (And.intro Row137652.done (And.intro Row137653.done (And.intro Row137654.done (And.intro Row137655.done (And.intro Row137656.done (Row137657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137658.done (And.intro Row137659.done (And.intro Row137660.done (And.intro Row137661.done (And.intro Row137662.done (And.intro Row137663.done (And.intro Row137664.done (And.intro Row137665.done (And.intro Row137666.done (Row137667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137668.done (And.intro Row137669.done (And.intro Row137670.done (And.intro Row137671.done (And.intro Row137672.done (And.intro Row137673.done (And.intro Row137674.done (And.intro Row137675.done (And.intro Row137676.done (Row137677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137678.done (And.intro Row137679.done (And.intro Row137680.done (And.intro Row137681.done (And.intro Row137682.done (And.intro Row137683.done (And.intro Row137684.done (And.intro Row137685.done (And.intro Row137686.done (Row137687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137688.done (And.intro Row137689.done (And.intro Row137690.done (And.intro Row137691.done (And.intro Row137692.done (And.intro Row137693.done (And.intro Row137694.done (And.intro Row137695.done (And.intro Row137696.done (Row137697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137698.done (And.intro Row137699.done (And.intro Row137700.done (And.intro Row137701.done (And.intro Row137702.done (And.intro Row137703.done (And.intro Row137704.done (And.intro Row137705.done (And.intro Row137706.done (Row137707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137708.done (And.intro Row137709.done (And.intro Row137710.done (And.intro Row137711.done (And.intro Row137712.done (And.intro Row137713.done (And.intro Row137714.done (And.intro Row137715.done (And.intro Row137716.done (Row137717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137718.done (And.intro Row137719.done (And.intro Row137720.done (And.intro Row137721.done (And.intro Row137722.done (And.intro Row137723.done (And.intro Row137724.done (And.intro Row137725.done (And.intro Row137726.done (Row137727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137728.done (And.intro Row137729.done (And.intro Row137730.done (And.intro Row137731.done (And.intro Row137732.done (And.intro Row137733.done (And.intro Row137734.done (And.intro Row137735.done (And.intro Row137736.done (Row137737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137738.done (And.intro Row137739.done (And.intro Row137740.done (And.intro Row137741.done (And.intro Row137742.done (And.intro Row137743.done (And.intro Row137744.done (And.intro Row137745.done (And.intro Row137746.done (Row137747.done)))))))))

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
end Elkies28.ScalarShards.G041
