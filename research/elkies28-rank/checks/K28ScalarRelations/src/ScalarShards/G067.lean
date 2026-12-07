import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q055
import roots.K28Q056

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G067
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem197 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C197.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem198 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C198.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem199 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C199.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem200 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C200.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

namespace Row140248
local instance : Fact (Nat.Prime 474413) := ⟨Elkies28.K28Q055.datum081.prime⟩
noncomputable def split : SplitData 474413 where
  t0 := Elkies28.K28Q055.datum081.translatedRoot
  t1 := Elkies28.K28Q055.datum082.translatedRoot
  t2 := Elkies28.K28Q055.datum083.translatedRoot
  exponent := Elkies28.K28Q055.datum081.exponent
  root0 := Elkies28.K28Q055.datum081.root
  root1 := Elkies28.K28Q055.datum082.root
  root2 := Elkies28.K28Q055.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39498, by decide⟩ ⟨39499, by decide⟩ ⟨39500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140248) = [(39498, 2), (39499, 2), (39500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum081 (mem197 Elkies28.K28Q055.datum081 hm0) ⟨39498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum082 (mem197 Elkies28.K28Q055.datum082 hm1) ⟨39499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum083 (mem197 Elkies28.K28Q055.datum083 hm2) ⟨39500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140248

namespace Row140249
local instance : Fact (Nat.Prime 474503) := ⟨Elkies28.K28Q055.datum087.prime⟩
noncomputable def split : SplitData 474503 where
  t0 := Elkies28.K28Q055.datum087.translatedRoot
  t1 := Elkies28.K28Q055.datum088.translatedRoot
  t2 := Elkies28.K28Q055.datum089.translatedRoot
  exponent := Elkies28.K28Q055.datum087.exponent
  root0 := Elkies28.K28Q055.datum087.root
  root1 := Elkies28.K28Q055.datum088.root
  root2 := Elkies28.K28Q055.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39504, by decide⟩ ⟨39505, by decide⟩ ⟨39506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140249) = [(39504, 2), (39505, 2), (39506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum087 (mem197 Elkies28.K28Q055.datum087 hm0) ⟨39504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum088 (mem197 Elkies28.K28Q055.datum088 hm1) ⟨39505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum089 (mem197 Elkies28.K28Q055.datum089 hm2) ⟨39506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140249

namespace Row140250
local instance : Fact (Nat.Prime 474533) := ⟨Elkies28.K28Q055.datum090.prime⟩
noncomputable def split : SplitData 474533 where
  t0 := Elkies28.K28Q055.datum090.translatedRoot
  t1 := Elkies28.K28Q055.datum091.translatedRoot
  t2 := Elkies28.K28Q055.datum092.translatedRoot
  exponent := Elkies28.K28Q055.datum090.exponent
  root0 := Elkies28.K28Q055.datum090.root
  root1 := Elkies28.K28Q055.datum091.root
  root2 := Elkies28.K28Q055.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39507, by decide⟩ ⟨39508, by decide⟩ ⟨39509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140250) = [(39507, 2), (39508, 2), (39509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum090 (mem197 Elkies28.K28Q055.datum090 hm0) ⟨39507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum091 (mem197 Elkies28.K28Q055.datum091 hm1) ⟨39508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum092 (mem197 Elkies28.K28Q055.datum092 hm2) ⟨39509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140250

namespace Row140251
local instance : Fact (Nat.Prime 474629) := ⟨Elkies28.K28Q055.datum096.prime⟩
noncomputable def split : SplitData 474629 where
  t0 := Elkies28.K28Q055.datum096.translatedRoot
  t1 := Elkies28.K28Q055.datum097.translatedRoot
  t2 := Elkies28.K28Q055.datum098.translatedRoot
  exponent := Elkies28.K28Q055.datum096.exponent
  root0 := Elkies28.K28Q055.datum096.root
  root1 := Elkies28.K28Q055.datum097.root
  root2 := Elkies28.K28Q055.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39513, by decide⟩ ⟨39514, by decide⟩ ⟨39515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140251) = [(39513, 2), (39514, 2), (39515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum096 (mem197 Elkies28.K28Q055.datum096 hm0) ⟨39513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum097 (mem197 Elkies28.K28Q055.datum097 hm1) ⟨39514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum098 (mem197 Elkies28.K28Q055.datum098 hm2) ⟨39515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140251

namespace Row140252
local instance : Fact (Nat.Prime 474647) := ⟨Elkies28.K28Q055.datum099.prime⟩
noncomputable def split : SplitData 474647 where
  t0 := Elkies28.K28Q055.datum099.translatedRoot
  t1 := Elkies28.K28Q055.datum100.translatedRoot
  t2 := Elkies28.K28Q055.datum101.translatedRoot
  exponent := Elkies28.K28Q055.datum099.exponent
  root0 := Elkies28.K28Q055.datum099.root
  root1 := Elkies28.K28Q055.datum100.root
  root2 := Elkies28.K28Q055.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39516, by decide⟩ ⟨39517, by decide⟩ ⟨39518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140252) = [(39516, 2), (39517, 2), (39518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum099 (mem197 Elkies28.K28Q055.datum099 hm0) ⟨39516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum100 (mem197 Elkies28.K28Q055.datum100 hm1) ⟨39517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum101 (mem197 Elkies28.K28Q055.datum101 hm2) ⟨39518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140252

namespace Row140253
local instance : Fact (Nat.Prime 474667) := ⟨Elkies28.K28Q055.datum103.prime⟩
noncomputable def split : SplitData 474667 where
  t0 := Elkies28.K28Q055.datum103.translatedRoot
  t1 := Elkies28.K28Q055.datum104.translatedRoot
  t2 := Elkies28.K28Q055.datum105.translatedRoot
  exponent := Elkies28.K28Q055.datum103.exponent
  root0 := Elkies28.K28Q055.datum103.root
  root1 := Elkies28.K28Q055.datum104.root
  root2 := Elkies28.K28Q055.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39520, by decide⟩ ⟨39521, by decide⟩ ⟨39522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140253) = [(39520, 2), (39521, 2), (39522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum103 (mem197 Elkies28.K28Q055.datum103 hm0) ⟨39520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum104 (mem197 Elkies28.K28Q055.datum104 hm1) ⟨39521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum105 (mem197 Elkies28.K28Q055.datum105 hm2) ⟨39522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140253

namespace Row140254
local instance : Fact (Nat.Prime 474709) := ⟨Elkies28.K28Q055.datum108.prime⟩
noncomputable def split : SplitData 474709 where
  t0 := Elkies28.K28Q055.datum108.translatedRoot
  t1 := Elkies28.K28Q055.datum109.translatedRoot
  t2 := Elkies28.K28Q055.datum110.translatedRoot
  exponent := Elkies28.K28Q055.datum108.exponent
  root0 := Elkies28.K28Q055.datum108.root
  root1 := Elkies28.K28Q055.datum109.root
  root2 := Elkies28.K28Q055.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39525, by decide⟩ ⟨39526, by decide⟩ ⟨39527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140254) = [(39525, 2), (39526, 2), (39527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum108 (mem197 Elkies28.K28Q055.datum108 hm0) ⟨39525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum109 (mem197 Elkies28.K28Q055.datum109 hm1) ⟨39526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum110 (mem197 Elkies28.K28Q055.datum110 hm2) ⟨39527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140254

namespace Row140255
local instance : Fact (Nat.Prime 474811) := ⟨Elkies28.K28Q055.datum115.prime⟩
noncomputable def split : SplitData 474811 where
  t0 := Elkies28.K28Q055.datum115.translatedRoot
  t1 := Elkies28.K28Q055.datum116.translatedRoot
  t2 := Elkies28.K28Q055.datum117.translatedRoot
  exponent := Elkies28.K28Q055.datum115.exponent
  root0 := Elkies28.K28Q055.datum115.root
  root1 := Elkies28.K28Q055.datum116.root
  root2 := Elkies28.K28Q055.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39532, by decide⟩ ⟨39533, by decide⟩ ⟨39534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140255) = [(39532, 2), (39533, 2), (39534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum115 (mem197 Elkies28.K28Q055.datum115 hm0) ⟨39532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum116 (mem197 Elkies28.K28Q055.datum116 hm1) ⟨39533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum117 (mem197 Elkies28.K28Q055.datum117 hm2) ⟨39534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140255

namespace Row140256
local instance : Fact (Nat.Prime 474839) := ⟨Elkies28.K28Q055.datum118.prime⟩
noncomputable def split : SplitData 474839 where
  t0 := Elkies28.K28Q055.datum118.translatedRoot
  t1 := Elkies28.K28Q055.datum119.translatedRoot
  t2 := Elkies28.K28Q055.datum120.translatedRoot
  exponent := Elkies28.K28Q055.datum118.exponent
  root0 := Elkies28.K28Q055.datum118.root
  root1 := Elkies28.K28Q055.datum119.root
  root2 := Elkies28.K28Q055.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39535, by decide⟩ ⟨39536, by decide⟩ ⟨39537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140256) = [(39535, 2), (39536, 2), (39537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum118 (mem197 Elkies28.K28Q055.datum118 hm0) ⟨39535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum119 (mem197 Elkies28.K28Q055.datum119 hm1) ⟨39536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum120 (mem197 Elkies28.K28Q055.datum120 hm2) ⟨39537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140256

namespace Row140257
local instance : Fact (Nat.Prime 474959) := ⟨Elkies28.K28Q055.datum128.prime⟩
noncomputable def split : SplitData 474959 where
  t0 := Elkies28.K28Q055.datum128.translatedRoot
  t1 := Elkies28.K28Q055.datum129.translatedRoot
  t2 := Elkies28.K28Q055.datum130.translatedRoot
  exponent := Elkies28.K28Q055.datum128.exponent
  root0 := Elkies28.K28Q055.datum128.root
  root1 := Elkies28.K28Q055.datum129.root
  root2 := Elkies28.K28Q055.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39545, by decide⟩ ⟨39546, by decide⟩ ⟨39547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140257) = [(39545, 2), (39546, 2), (39547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum128 (mem197 Elkies28.K28Q055.datum128 hm0) ⟨39545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum129 (mem197 Elkies28.K28Q055.datum129 hm1) ⟨39546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum130 (mem197 Elkies28.K28Q055.datum130 hm2) ⟨39547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140257

namespace Row140258
local instance : Fact (Nat.Prime 475073) := ⟨Elkies28.K28Q055.datum134.prime⟩
noncomputable def split : SplitData 475073 where
  t0 := Elkies28.K28Q055.datum134.translatedRoot
  t1 := Elkies28.K28Q055.datum135.translatedRoot
  t2 := Elkies28.K28Q055.datum136.translatedRoot
  exponent := Elkies28.K28Q055.datum134.exponent
  root0 := Elkies28.K28Q055.datum134.root
  root1 := Elkies28.K28Q055.datum135.root
  root2 := Elkies28.K28Q055.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39551, by decide⟩ ⟨39552, by decide⟩ ⟨39553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140258) = [(39551, 2), (39552, 2), (39553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum134 (mem197 Elkies28.K28Q055.datum134 hm0) ⟨39551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum135 (mem197 Elkies28.K28Q055.datum135 hm1) ⟨39552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum136 (mem197 Elkies28.K28Q055.datum136 hm2) ⟨39553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140258

namespace Row140259
local instance : Fact (Nat.Prime 475091) := ⟨Elkies28.K28Q055.datum138.prime⟩
noncomputable def split : SplitData 475091 where
  t0 := Elkies28.K28Q055.datum138.translatedRoot
  t1 := Elkies28.K28Q055.datum139.translatedRoot
  t2 := Elkies28.K28Q055.datum140.translatedRoot
  exponent := Elkies28.K28Q055.datum138.exponent
  root0 := Elkies28.K28Q055.datum138.root
  root1 := Elkies28.K28Q055.datum139.root
  root2 := Elkies28.K28Q055.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39555, by decide⟩ ⟨39556, by decide⟩ ⟨39557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140259) = [(39555, 2), (39556, 2), (39557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum138 (mem197 Elkies28.K28Q055.datum138 hm0) ⟨39555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum139 (mem197 Elkies28.K28Q055.datum139 hm1) ⟨39556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum140 (mem197 Elkies28.K28Q055.datum140 hm2) ⟨39557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140259

namespace Row140260
local instance : Fact (Nat.Prime 475141) := ⟨Elkies28.K28Q055.datum144.prime⟩
noncomputable def split : SplitData 475141 where
  t0 := Elkies28.K28Q055.datum144.translatedRoot
  t1 := Elkies28.K28Q055.datum145.translatedRoot
  t2 := Elkies28.K28Q055.datum146.translatedRoot
  exponent := Elkies28.K28Q055.datum144.exponent
  root0 := Elkies28.K28Q055.datum144.root
  root1 := Elkies28.K28Q055.datum145.root
  root2 := Elkies28.K28Q055.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39561, by decide⟩ ⟨39562, by decide⟩ ⟨39563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140260) = [(39561, 2), (39562, 2), (39563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum144 (mem197 Elkies28.K28Q055.datum144 hm0) ⟨39561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum145 (mem197 Elkies28.K28Q055.datum145 hm1) ⟨39562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum146 (mem197 Elkies28.K28Q055.datum146 hm2) ⟨39563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140260

namespace Row140261
local instance : Fact (Nat.Prime 475147) := ⟨Elkies28.K28Q055.datum147.prime⟩
noncomputable def split : SplitData 475147 where
  t0 := Elkies28.K28Q055.datum147.translatedRoot
  t1 := Elkies28.K28Q055.datum148.translatedRoot
  t2 := Elkies28.K28Q055.datum149.translatedRoot
  exponent := Elkies28.K28Q055.datum147.exponent
  root0 := Elkies28.K28Q055.datum147.root
  root1 := Elkies28.K28Q055.datum148.root
  root2 := Elkies28.K28Q055.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39564, by decide⟩ ⟨39565, by decide⟩ ⟨39566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140261) = [(39564, 2), (39565, 2), (39566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum147 (mem197 Elkies28.K28Q055.datum147 hm0) ⟨39564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum148 (mem197 Elkies28.K28Q055.datum148 hm1) ⟨39565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum149 (mem197 Elkies28.K28Q055.datum149 hm2) ⟨39566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140261

namespace Row140262
local instance : Fact (Nat.Prime 475159) := ⟨Elkies28.K28Q055.datum151.prime⟩
noncomputable def split : SplitData 475159 where
  t0 := Elkies28.K28Q055.datum151.translatedRoot
  t1 := Elkies28.K28Q055.datum152.translatedRoot
  t2 := Elkies28.K28Q055.datum153.translatedRoot
  exponent := Elkies28.K28Q055.datum151.exponent
  root0 := Elkies28.K28Q055.datum151.root
  root1 := Elkies28.K28Q055.datum152.root
  root2 := Elkies28.K28Q055.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39568, by decide⟩ ⟨39569, by decide⟩ ⟨39570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140262) = [(39568, 2), (39569, 2), (39570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum151 (mem197 Elkies28.K28Q055.datum151 hm0) ⟨39568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum152 (mem197 Elkies28.K28Q055.datum152 hm1) ⟨39569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum153 (mem197 Elkies28.K28Q055.datum153 hm2) ⟨39570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140262

namespace Row140263
local instance : Fact (Nat.Prime 475169) := ⟨Elkies28.K28Q055.datum154.prime⟩
noncomputable def split : SplitData 475169 where
  t0 := Elkies28.K28Q055.datum154.translatedRoot
  t1 := Elkies28.K28Q055.datum155.translatedRoot
  t2 := Elkies28.K28Q055.datum156.translatedRoot
  exponent := Elkies28.K28Q055.datum154.exponent
  root0 := Elkies28.K28Q055.datum154.root
  root1 := Elkies28.K28Q055.datum155.root
  root2 := Elkies28.K28Q055.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39571, by decide⟩ ⟨39572, by decide⟩ ⟨39573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140263) = [(39571, 2), (39572, 2), (39573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum154 (mem197 Elkies28.K28Q055.datum154 hm0) ⟨39571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum155 (mem197 Elkies28.K28Q055.datum155 hm1) ⟨39572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum156 (mem197 Elkies28.K28Q055.datum156 hm2) ⟨39573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140263

namespace Row140264
local instance : Fact (Nat.Prime 475271) := ⟨Elkies28.K28Q055.datum160.prime⟩
noncomputable def split : SplitData 475271 where
  t0 := Elkies28.K28Q055.datum160.translatedRoot
  t1 := Elkies28.K28Q055.datum161.translatedRoot
  t2 := Elkies28.K28Q055.datum162.translatedRoot
  exponent := Elkies28.K28Q055.datum160.exponent
  root0 := Elkies28.K28Q055.datum160.root
  root1 := Elkies28.K28Q055.datum161.root
  root2 := Elkies28.K28Q055.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39577, by decide⟩ ⟨39578, by decide⟩ ⟨39579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140264) = [(39577, 2), (39578, 2), (39579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum160 (mem197 Elkies28.K28Q055.datum160 hm0) ⟨39577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum161 (mem197 Elkies28.K28Q055.datum161 hm1) ⟨39578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum162 (mem197 Elkies28.K28Q055.datum162 hm2) ⟨39579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140264

namespace Row140265
local instance : Fact (Nat.Prime 475369) := ⟨Elkies28.K28Q055.datum169.prime⟩
noncomputable def split : SplitData 475369 where
  t0 := Elkies28.K28Q055.datum169.translatedRoot
  t1 := Elkies28.K28Q055.datum170.translatedRoot
  t2 := Elkies28.K28Q055.datum171.translatedRoot
  exponent := Elkies28.K28Q055.datum169.exponent
  root0 := Elkies28.K28Q055.datum169.root
  root1 := Elkies28.K28Q055.datum170.root
  root2 := Elkies28.K28Q055.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39586, by decide⟩ ⟨39587, by decide⟩ ⟨39588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140265) = [(39586, 2), (39587, 2), (39588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum169 (mem197 Elkies28.K28Q055.datum169 hm0) ⟨39586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum170 (mem197 Elkies28.K28Q055.datum170 hm1) ⟨39587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum171 (mem197 Elkies28.K28Q055.datum171 hm2) ⟨39588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140265

namespace Row140266
local instance : Fact (Nat.Prime 475549) := ⟨Elkies28.K28Q055.datum180.prime⟩
noncomputable def split : SplitData 475549 where
  t0 := Elkies28.K28Q055.datum180.translatedRoot
  t1 := Elkies28.K28Q055.datum181.translatedRoot
  t2 := Elkies28.K28Q055.datum182.translatedRoot
  exponent := Elkies28.K28Q055.datum180.exponent
  root0 := Elkies28.K28Q055.datum180.root
  root1 := Elkies28.K28Q055.datum181.root
  root2 := Elkies28.K28Q055.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39597, by decide⟩ ⟨39598, by decide⟩ ⟨39599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140266) = [(39597, 2), (39598, 2), (39599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum180 (mem197 Elkies28.K28Q055.datum180 hm0) ⟨39597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum181 (mem197 Elkies28.K28Q055.datum181 hm1) ⟨39598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum182 (mem197 Elkies28.K28Q055.datum182 hm2) ⟨39599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140266

namespace Row140267
local instance : Fact (Nat.Prime 475613) := ⟨Elkies28.K28Q055.datum184.prime⟩
noncomputable def split : SplitData 475613 where
  t0 := Elkies28.K28Q055.datum184.translatedRoot
  t1 := Elkies28.K28Q055.datum185.translatedRoot
  t2 := Elkies28.K28Q055.datum186.translatedRoot
  exponent := Elkies28.K28Q055.datum184.exponent
  root0 := Elkies28.K28Q055.datum184.root
  root1 := Elkies28.K28Q055.datum185.root
  root2 := Elkies28.K28Q055.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39601, by decide⟩ ⟨39602, by decide⟩ ⟨39603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140267) = [(39601, 2), (39602, 2), (39603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum184 (mem198 Elkies28.K28Q055.datum184 hm0) ⟨39601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum185 (mem198 Elkies28.K28Q055.datum185 hm1) ⟨39602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum186 (mem198 Elkies28.K28Q055.datum186 hm2) ⟨39603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140267

namespace Row140268
local instance : Fact (Nat.Prime 475649) := ⟨Elkies28.K28Q055.datum188.prime⟩
noncomputable def split : SplitData 475649 where
  t0 := Elkies28.K28Q055.datum188.translatedRoot
  t1 := Elkies28.K28Q055.datum189.translatedRoot
  t2 := Elkies28.K28Q055.datum190.translatedRoot
  exponent := Elkies28.K28Q055.datum188.exponent
  root0 := Elkies28.K28Q055.datum188.root
  root1 := Elkies28.K28Q055.datum189.root
  root2 := Elkies28.K28Q055.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39605, by decide⟩ ⟨39606, by decide⟩ ⟨39607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140268) = [(39605, 2), (39606, 2), (39607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum188 (mem198 Elkies28.K28Q055.datum188 hm0) ⟨39605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum189 (mem198 Elkies28.K28Q055.datum189 hm1) ⟨39606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum190 (mem198 Elkies28.K28Q055.datum190 hm2) ⟨39607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140268

namespace Row140269
local instance : Fact (Nat.Prime 475691) := ⟨Elkies28.K28Q055.datum193.prime⟩
noncomputable def split : SplitData 475691 where
  t0 := Elkies28.K28Q055.datum193.translatedRoot
  t1 := Elkies28.K28Q055.datum194.translatedRoot
  t2 := Elkies28.K28Q055.datum195.translatedRoot
  exponent := Elkies28.K28Q055.datum193.exponent
  root0 := Elkies28.K28Q055.datum193.root
  root1 := Elkies28.K28Q055.datum194.root
  root2 := Elkies28.K28Q055.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39610, by decide⟩ ⟨39611, by decide⟩ ⟨39612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140269) = [(39610, 2), (39611, 2), (39612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum193 (mem198 Elkies28.K28Q055.datum193 hm0) ⟨39610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum194 (mem198 Elkies28.K28Q055.datum194 hm1) ⟨39611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum195 (mem198 Elkies28.K28Q055.datum195 hm2) ⟨39612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140269

namespace Row140270
local instance : Fact (Nat.Prime 475693) := ⟨Elkies28.K28Q055.datum196.prime⟩
noncomputable def split : SplitData 475693 where
  t0 := Elkies28.K28Q055.datum196.translatedRoot
  t1 := Elkies28.K28Q055.datum197.translatedRoot
  t2 := Elkies28.K28Q055.datum198.translatedRoot
  exponent := Elkies28.K28Q055.datum196.exponent
  root0 := Elkies28.K28Q055.datum196.root
  root1 := Elkies28.K28Q055.datum197.root
  root2 := Elkies28.K28Q055.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39613, by decide⟩ ⟨39614, by decide⟩ ⟨39615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140270) = [(39613, 2), (39614, 2), (39615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum196 (mem198 Elkies28.K28Q055.datum196 hm0) ⟨39613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum197 (mem198 Elkies28.K28Q055.datum197 hm1) ⟨39614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum198 (mem198 Elkies28.K28Q055.datum198 hm2) ⟨39615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140270

namespace Row140271
local instance : Fact (Nat.Prime 475753) := ⟨Elkies28.K28Q055.datum201.prime⟩
noncomputable def split : SplitData 475753 where
  t0 := Elkies28.K28Q055.datum201.translatedRoot
  t1 := Elkies28.K28Q055.datum202.translatedRoot
  t2 := Elkies28.K28Q055.datum203.translatedRoot
  exponent := Elkies28.K28Q055.datum201.exponent
  root0 := Elkies28.K28Q055.datum201.root
  root1 := Elkies28.K28Q055.datum202.root
  root2 := Elkies28.K28Q055.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39618, by decide⟩ ⟨39619, by decide⟩ ⟨39620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140271) = [(39618, 2), (39619, 2), (39620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum201 (mem198 Elkies28.K28Q055.datum201 hm0) ⟨39618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum202 (mem198 Elkies28.K28Q055.datum202 hm1) ⟨39619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum203 (mem198 Elkies28.K28Q055.datum203 hm2) ⟨39620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140271

namespace Row140272
local instance : Fact (Nat.Prime 475759) := ⟨Elkies28.K28Q055.datum204.prime⟩
noncomputable def split : SplitData 475759 where
  t0 := Elkies28.K28Q055.datum204.translatedRoot
  t1 := Elkies28.K28Q055.datum205.translatedRoot
  t2 := Elkies28.K28Q055.datum206.translatedRoot
  exponent := Elkies28.K28Q055.datum204.exponent
  root0 := Elkies28.K28Q055.datum204.root
  root1 := Elkies28.K28Q055.datum205.root
  root2 := Elkies28.K28Q055.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39621, by decide⟩ ⟨39622, by decide⟩ ⟨39623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140272) = [(39621, 2), (39622, 2), (39623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum204 (mem198 Elkies28.K28Q055.datum204 hm0) ⟨39621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum205 (mem198 Elkies28.K28Q055.datum205 hm1) ⟨39622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum206 (mem198 Elkies28.K28Q055.datum206 hm2) ⟨39623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140272

namespace Row140273
local instance : Fact (Nat.Prime 475763) := ⟨Elkies28.K28Q055.datum207.prime⟩
noncomputable def split : SplitData 475763 where
  t0 := Elkies28.K28Q055.datum207.translatedRoot
  t1 := Elkies28.K28Q055.datum208.translatedRoot
  t2 := Elkies28.K28Q055.datum209.translatedRoot
  exponent := Elkies28.K28Q055.datum207.exponent
  root0 := Elkies28.K28Q055.datum207.root
  root1 := Elkies28.K28Q055.datum208.root
  root2 := Elkies28.K28Q055.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39624, by decide⟩ ⟨39625, by decide⟩ ⟨39626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140273) = [(39624, 2), (39625, 2), (39626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum207 (mem198 Elkies28.K28Q055.datum207 hm0) ⟨39624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum208 (mem198 Elkies28.K28Q055.datum208 hm1) ⟨39625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum209 (mem198 Elkies28.K28Q055.datum209 hm2) ⟨39626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140273

namespace Row140274
local instance : Fact (Nat.Prime 475793) := ⟨Elkies28.K28Q055.datum210.prime⟩
noncomputable def split : SplitData 475793 where
  t0 := Elkies28.K28Q055.datum210.translatedRoot
  t1 := Elkies28.K28Q055.datum211.translatedRoot
  t2 := Elkies28.K28Q055.datum212.translatedRoot
  exponent := Elkies28.K28Q055.datum210.exponent
  root0 := Elkies28.K28Q055.datum210.root
  root1 := Elkies28.K28Q055.datum211.root
  root2 := Elkies28.K28Q055.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39627, by decide⟩ ⟨39628, by decide⟩ ⟨39629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140274) = [(39627, 2), (39628, 2), (39629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum210 (mem198 Elkies28.K28Q055.datum210 hm0) ⟨39627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum211 (mem198 Elkies28.K28Q055.datum211 hm1) ⟨39628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum212 (mem198 Elkies28.K28Q055.datum212 hm2) ⟨39629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140274

namespace Row140275
local instance : Fact (Nat.Prime 475831) := ⟨Elkies28.K28Q055.datum214.prime⟩
noncomputable def split : SplitData 475831 where
  t0 := Elkies28.K28Q055.datum214.translatedRoot
  t1 := Elkies28.K28Q055.datum215.translatedRoot
  t2 := Elkies28.K28Q055.datum216.translatedRoot
  exponent := Elkies28.K28Q055.datum214.exponent
  root0 := Elkies28.K28Q055.datum214.root
  root1 := Elkies28.K28Q055.datum215.root
  root2 := Elkies28.K28Q055.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39631, by decide⟩ ⟨39632, by decide⟩ ⟨39633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140275) = [(39631, 2), (39632, 2), (39633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum214 (mem198 Elkies28.K28Q055.datum214 hm0) ⟨39631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum215 (mem198 Elkies28.K28Q055.datum215 hm1) ⟨39632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum216 (mem198 Elkies28.K28Q055.datum216 hm2) ⟨39633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140275

namespace Row140276
local instance : Fact (Nat.Prime 475841) := ⟨Elkies28.K28Q055.datum217.prime⟩
noncomputable def split : SplitData 475841 where
  t0 := Elkies28.K28Q055.datum217.translatedRoot
  t1 := Elkies28.K28Q055.datum218.translatedRoot
  t2 := Elkies28.K28Q055.datum219.translatedRoot
  exponent := Elkies28.K28Q055.datum217.exponent
  root0 := Elkies28.K28Q055.datum217.root
  root1 := Elkies28.K28Q055.datum218.root
  root2 := Elkies28.K28Q055.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39634, by decide⟩ ⟨39635, by decide⟩ ⟨39636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140276) = [(39634, 2), (39635, 2), (39636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum217 (mem198 Elkies28.K28Q055.datum217 hm0) ⟨39634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum218 (mem198 Elkies28.K28Q055.datum218 hm1) ⟨39635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum219 (mem198 Elkies28.K28Q055.datum219 hm2) ⟨39636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140276

namespace Row140277
local instance : Fact (Nat.Prime 475889) := ⟨Elkies28.K28Q055.datum223.prime⟩
noncomputable def split : SplitData 475889 where
  t0 := Elkies28.K28Q055.datum223.translatedRoot
  t1 := Elkies28.K28Q055.datum224.translatedRoot
  t2 := Elkies28.K28Q055.datum225.translatedRoot
  exponent := Elkies28.K28Q055.datum223.exponent
  root0 := Elkies28.K28Q055.datum223.root
  root1 := Elkies28.K28Q055.datum224.root
  root2 := Elkies28.K28Q055.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39640, by decide⟩ ⟨39641, by decide⟩ ⟨39642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140277) = [(39640, 2), (39641, 2), (39642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum223 (mem198 Elkies28.K28Q055.datum223 hm0) ⟨39640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum224 (mem198 Elkies28.K28Q055.datum224 hm1) ⟨39641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum225 (mem198 Elkies28.K28Q055.datum225 hm2) ⟨39642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140277

namespace Row140278
local instance : Fact (Nat.Prime 476101) := ⟨Elkies28.K28Q055.datum235.prime⟩
noncomputable def split : SplitData 476101 where
  t0 := Elkies28.K28Q055.datum235.translatedRoot
  t1 := Elkies28.K28Q055.datum236.translatedRoot
  t2 := Elkies28.K28Q055.datum237.translatedRoot
  exponent := Elkies28.K28Q055.datum235.exponent
  root0 := Elkies28.K28Q055.datum235.root
  root1 := Elkies28.K28Q055.datum236.root
  root2 := Elkies28.K28Q055.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39652, by decide⟩ ⟨39653, by decide⟩ ⟨39654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140278) = [(39652, 2), (39653, 2), (39654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum235 (mem198 Elkies28.K28Q055.datum235 hm0) ⟨39652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum236 (mem198 Elkies28.K28Q055.datum236 hm1) ⟨39653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum237 (mem198 Elkies28.K28Q055.datum237 hm2) ⟨39654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140278

namespace Row140279
local instance : Fact (Nat.Prime 476423) := ⟨Elkies28.K28Q055.datum253.prime⟩
noncomputable def split : SplitData 476423 where
  t0 := Elkies28.K28Q055.datum253.translatedRoot
  t1 := Elkies28.K28Q055.datum254.translatedRoot
  t2 := Elkies28.K28Q055.datum255.translatedRoot
  exponent := Elkies28.K28Q055.datum253.exponent
  root0 := Elkies28.K28Q055.datum253.root
  root1 := Elkies28.K28Q055.datum254.root
  root2 := Elkies28.K28Q055.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39670, by decide⟩ ⟨39671, by decide⟩ ⟨39672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140279) = [(39670, 2), (39671, 2), (39672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum253 (mem198 Elkies28.K28Q055.datum253 hm0) ⟨39670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum254 (mem198 Elkies28.K28Q055.datum254 hm1) ⟨39671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum255 (mem198 Elkies28.K28Q055.datum255 hm2) ⟨39672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140279

namespace Row140280
local instance : Fact (Nat.Prime 476477) := ⟨Elkies28.K28Q055.datum257.prime⟩
noncomputable def split : SplitData 476477 where
  t0 := Elkies28.K28Q055.datum257.translatedRoot
  t1 := Elkies28.K28Q055.datum258.translatedRoot
  t2 := Elkies28.K28Q055.datum259.translatedRoot
  exponent := Elkies28.K28Q055.datum257.exponent
  root0 := Elkies28.K28Q055.datum257.root
  root1 := Elkies28.K28Q055.datum258.root
  root2 := Elkies28.K28Q055.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39674, by decide⟩ ⟨39675, by decide⟩ ⟨39676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140280) = [(39674, 2), (39675, 2), (39676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum257 (mem198 Elkies28.K28Q055.datum257 hm0) ⟨39674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum258 (mem198 Elkies28.K28Q055.datum258 hm1) ⟨39675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum259 (mem198 Elkies28.K28Q055.datum259 hm2) ⟨39676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140280

namespace Row140281
local instance : Fact (Nat.Prime 476591) := ⟨Elkies28.K28Q055.datum264.prime⟩
noncomputable def split : SplitData 476591 where
  t0 := Elkies28.K28Q055.datum264.translatedRoot
  t1 := Elkies28.K28Q055.datum265.translatedRoot
  t2 := Elkies28.K28Q055.datum266.translatedRoot
  exponent := Elkies28.K28Q055.datum264.exponent
  root0 := Elkies28.K28Q055.datum264.root
  root1 := Elkies28.K28Q055.datum265.root
  root2 := Elkies28.K28Q055.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39681, by decide⟩ ⟨39682, by decide⟩ ⟨39683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140281) = [(39681, 2), (39682, 2), (39683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum264 (mem198 Elkies28.K28Q055.datum264 hm0) ⟨39681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum265 (mem198 Elkies28.K28Q055.datum265 hm1) ⟨39682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum266 (mem198 Elkies28.K28Q055.datum266 hm2) ⟨39683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140281

namespace Row140282
local instance : Fact (Nat.Prime 476611) := ⟨Elkies28.K28Q055.datum269.prime⟩
noncomputable def split : SplitData 476611 where
  t0 := Elkies28.K28Q055.datum269.translatedRoot
  t1 := Elkies28.K28Q055.datum270.translatedRoot
  t2 := Elkies28.K28Q055.datum271.translatedRoot
  exponent := Elkies28.K28Q055.datum269.exponent
  root0 := Elkies28.K28Q055.datum269.root
  root1 := Elkies28.K28Q055.datum270.root
  root2 := Elkies28.K28Q055.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39686, by decide⟩ ⟨39687, by decide⟩ ⟨39688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140282) = [(39686, 2), (39687, 2), (39688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum269 (mem198 Elkies28.K28Q055.datum269 hm0) ⟨39686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum270 (mem198 Elkies28.K28Q055.datum270 hm1) ⟨39687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum271 (mem198 Elkies28.K28Q055.datum271 hm2) ⟨39688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140282

namespace Row140283
local instance : Fact (Nat.Prime 476701) := ⟨Elkies28.K28Q055.datum276.prime⟩
noncomputable def split : SplitData 476701 where
  t0 := Elkies28.K28Q055.datum276.translatedRoot
  t1 := Elkies28.K28Q055.datum277.translatedRoot
  t2 := Elkies28.K28Q055.datum278.translatedRoot
  exponent := Elkies28.K28Q055.datum276.exponent
  root0 := Elkies28.K28Q055.datum276.root
  root1 := Elkies28.K28Q055.datum277.root
  root2 := Elkies28.K28Q055.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39693, by decide⟩ ⟨39694, by decide⟩ ⟨39695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140283) = [(39693, 2), (39694, 2), (39695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum276 (mem198 Elkies28.K28Q055.datum276 hm0) ⟨39693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum277 (mem198 Elkies28.K28Q055.datum277 hm1) ⟨39694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum278 (mem198 Elkies28.K28Q055.datum278 hm2) ⟨39695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140283

namespace Row140284
local instance : Fact (Nat.Prime 476737) := ⟨Elkies28.K28Q055.datum280.prime⟩
noncomputable def split : SplitData 476737 where
  t0 := Elkies28.K28Q055.datum280.translatedRoot
  t1 := Elkies28.K28Q055.datum281.translatedRoot
  t2 := Elkies28.K28Q055.datum282.translatedRoot
  exponent := Elkies28.K28Q055.datum280.exponent
  root0 := Elkies28.K28Q055.datum280.root
  root1 := Elkies28.K28Q055.datum281.root
  root2 := Elkies28.K28Q055.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39697, by decide⟩ ⟨39698, by decide⟩ ⟨39699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140284) = [(39697, 2), (39698, 2), (39699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum280 (mem198 Elkies28.K28Q055.datum280 hm0) ⟨39697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum281 (mem198 Elkies28.K28Q055.datum281 hm1) ⟨39698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum282 (mem198 Elkies28.K28Q055.datum282 hm2) ⟨39699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140284

namespace Row140285
local instance : Fact (Nat.Prime 476753) := ⟨Elkies28.K28Q055.datum283.prime⟩
noncomputable def split : SplitData 476753 where
  t0 := Elkies28.K28Q055.datum283.translatedRoot
  t1 := Elkies28.K28Q055.datum284.translatedRoot
  t2 := Elkies28.K28Q055.datum285.translatedRoot
  exponent := Elkies28.K28Q055.datum283.exponent
  root0 := Elkies28.K28Q055.datum283.root
  root1 := Elkies28.K28Q055.datum284.root
  root2 := Elkies28.K28Q055.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39700, by decide⟩ ⟨39701, by decide⟩ ⟨39702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140285) = [(39700, 2), (39701, 2), (39702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum283 (mem198 Elkies28.K28Q055.datum283 hm0) ⟨39700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum284 (mem198 Elkies28.K28Q055.datum284 hm1) ⟨39701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum285 (mem198 Elkies28.K28Q055.datum285 hm2) ⟨39702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140285

namespace Row140286
local instance : Fact (Nat.Prime 476911) := ⟨Elkies28.K28Q055.datum291.prime⟩
noncomputable def split : SplitData 476911 where
  t0 := Elkies28.K28Q055.datum291.translatedRoot
  t1 := Elkies28.K28Q055.datum292.translatedRoot
  t2 := Elkies28.K28Q055.datum293.translatedRoot
  exponent := Elkies28.K28Q055.datum291.exponent
  root0 := Elkies28.K28Q055.datum291.root
  root1 := Elkies28.K28Q055.datum292.root
  root2 := Elkies28.K28Q055.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39708, by decide⟩ ⟨39709, by decide⟩ ⟨39710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140286) = [(39708, 2), (39709, 2), (39710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum291 (mem198 Elkies28.K28Q055.datum291 hm0) ⟨39708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum292 (mem198 Elkies28.K28Q055.datum292 hm1) ⟨39709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum293 (mem198 Elkies28.K28Q055.datum293 hm2) ⟨39710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140286

namespace Row140287
local instance : Fact (Nat.Prime 477149) := ⟨Elkies28.K28Q055.datum301.prime⟩
noncomputable def split : SplitData 477149 where
  t0 := Elkies28.K28Q055.datum301.translatedRoot
  t1 := Elkies28.K28Q055.datum302.translatedRoot
  t2 := Elkies28.K28Q055.datum303.translatedRoot
  exponent := Elkies28.K28Q055.datum301.exponent
  root0 := Elkies28.K28Q055.datum301.root
  root1 := Elkies28.K28Q055.datum302.root
  root2 := Elkies28.K28Q055.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39718, by decide⟩ ⟨39719, by decide⟩ ⟨39720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140287) = [(39718, 2), (39719, 2), (39720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum301 (mem198 Elkies28.K28Q055.datum301 hm0) ⟨39718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum302 (mem198 Elkies28.K28Q055.datum302 hm1) ⟨39719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum303 (mem198 Elkies28.K28Q055.datum303 hm2) ⟨39720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140287

namespace Row140288
local instance : Fact (Nat.Prime 477329) := ⟨Elkies28.K28Q055.datum311.prime⟩
noncomputable def split : SplitData 477329 where
  t0 := Elkies28.K28Q055.datum311.translatedRoot
  t1 := Elkies28.K28Q055.datum312.translatedRoot
  t2 := Elkies28.K28Q055.datum313.translatedRoot
  exponent := Elkies28.K28Q055.datum311.exponent
  root0 := Elkies28.K28Q055.datum311.root
  root1 := Elkies28.K28Q055.datum312.root
  root2 := Elkies28.K28Q055.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39728, by decide⟩ ⟨39729, by decide⟩ ⟨39730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140288) = [(39728, 2), (39729, 2), (39730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum311 (mem198 Elkies28.K28Q055.datum311 hm0) ⟨39728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum312 (mem198 Elkies28.K28Q055.datum312 hm1) ⟨39729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum313 (mem198 Elkies28.K28Q055.datum313 hm2) ⟨39730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140288

namespace Row140289
local instance : Fact (Nat.Prime 477359) := ⟨Elkies28.K28Q055.datum315.prime⟩
noncomputable def split : SplitData 477359 where
  t0 := Elkies28.K28Q055.datum315.translatedRoot
  t1 := Elkies28.K28Q055.datum316.translatedRoot
  t2 := Elkies28.K28Q055.datum317.translatedRoot
  exponent := Elkies28.K28Q055.datum315.exponent
  root0 := Elkies28.K28Q055.datum315.root
  root1 := Elkies28.K28Q055.datum316.root
  root2 := Elkies28.K28Q055.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39732, by decide⟩ ⟨39733, by decide⟩ ⟨39734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140289) = [(39732, 2), (39733, 2), (39734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum315 (mem198 Elkies28.K28Q055.datum315 hm0) ⟨39732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum316 (mem198 Elkies28.K28Q055.datum316 hm1) ⟨39733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum317 (mem198 Elkies28.K28Q055.datum317 hm2) ⟨39734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140289

namespace Row140290
local instance : Fact (Nat.Prime 477409) := ⟨Elkies28.K28Q055.datum318.prime⟩
noncomputable def split : SplitData 477409 where
  t0 := Elkies28.K28Q055.datum318.translatedRoot
  t1 := Elkies28.K28Q055.datum319.translatedRoot
  t2 := Elkies28.K28Q055.datum320.translatedRoot
  exponent := Elkies28.K28Q055.datum318.exponent
  root0 := Elkies28.K28Q055.datum318.root
  root1 := Elkies28.K28Q055.datum319.root
  root2 := Elkies28.K28Q055.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39735, by decide⟩ ⟨39736, by decide⟩ ⟨39737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140290) = [(39735, 2), (39736, 2), (39737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum318 (mem198 Elkies28.K28Q055.datum318 hm0) ⟨39735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum319 (mem198 Elkies28.K28Q055.datum319 hm1) ⟨39736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum320 (mem198 Elkies28.K28Q055.datum320 hm2) ⟨39737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140290

namespace Row140291
local instance : Fact (Nat.Prime 477511) := ⟨Elkies28.K28Q055.datum324.prime⟩
noncomputable def split : SplitData 477511 where
  t0 := Elkies28.K28Q055.datum324.translatedRoot
  t1 := Elkies28.K28Q055.datum325.translatedRoot
  t2 := Elkies28.K28Q055.datum326.translatedRoot
  exponent := Elkies28.K28Q055.datum324.exponent
  root0 := Elkies28.K28Q055.datum324.root
  root1 := Elkies28.K28Q055.datum325.root
  root2 := Elkies28.K28Q055.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39741, by decide⟩ ⟨39742, by decide⟩ ⟨39743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140291) = [(39741, 2), (39742, 2), (39743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum324 (mem198 Elkies28.K28Q055.datum324 hm0) ⟨39741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum325 (mem198 Elkies28.K28Q055.datum325 hm1) ⟨39742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum326 (mem198 Elkies28.K28Q055.datum326 hm2) ⟨39743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140291

namespace Row140292
local instance : Fact (Nat.Prime 477517) := ⟨Elkies28.K28Q055.datum327.prime⟩
noncomputable def split : SplitData 477517 where
  t0 := Elkies28.K28Q055.datum327.translatedRoot
  t1 := Elkies28.K28Q055.datum328.translatedRoot
  t2 := Elkies28.K28Q055.datum329.translatedRoot
  exponent := Elkies28.K28Q055.datum327.exponent
  root0 := Elkies28.K28Q055.datum327.root
  root1 := Elkies28.K28Q055.datum328.root
  root2 := Elkies28.K28Q055.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39744, by decide⟩ ⟨39745, by decide⟩ ⟨39746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140292) = [(39744, 2), (39745, 2), (39746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum327 (mem198 Elkies28.K28Q055.datum327 hm0) ⟨39744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum328 (mem198 Elkies28.K28Q055.datum328 hm1) ⟨39745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum329 (mem198 Elkies28.K28Q055.datum329 hm2) ⟨39746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140292

namespace Row140293
local instance : Fact (Nat.Prime 477523) := ⟨Elkies28.K28Q055.datum330.prime⟩
noncomputable def split : SplitData 477523 where
  t0 := Elkies28.K28Q055.datum330.translatedRoot
  t1 := Elkies28.K28Q055.datum331.translatedRoot
  t2 := Elkies28.K28Q055.datum332.translatedRoot
  exponent := Elkies28.K28Q055.datum330.exponent
  root0 := Elkies28.K28Q055.datum330.root
  root1 := Elkies28.K28Q055.datum331.root
  root2 := Elkies28.K28Q055.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39747, by decide⟩ ⟨39748, by decide⟩ ⟨39749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140293) = [(39747, 2), (39748, 2), (39749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum330 (mem198 Elkies28.K28Q055.datum330 hm0) ⟨39747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum331 (mem198 Elkies28.K28Q055.datum331 hm1) ⟨39748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum332 (mem198 Elkies28.K28Q055.datum332 hm2) ⟨39749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140293

namespace Row140294
local instance : Fact (Nat.Prime 477551) := ⟨Elkies28.K28Q055.datum334.prime⟩
noncomputable def split : SplitData 477551 where
  t0 := Elkies28.K28Q055.datum334.translatedRoot
  t1 := Elkies28.K28Q055.datum335.translatedRoot
  t2 := Elkies28.K28Q055.datum336.translatedRoot
  exponent := Elkies28.K28Q055.datum334.exponent
  root0 := Elkies28.K28Q055.datum334.root
  root1 := Elkies28.K28Q055.datum335.root
  root2 := Elkies28.K28Q055.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39751, by decide⟩ ⟨39752, by decide⟩ ⟨39753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140294) = [(39751, 2), (39752, 2), (39753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum334 (mem198 Elkies28.K28Q055.datum334 hm0) ⟨39751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum335 (mem198 Elkies28.K28Q055.datum335 hm1) ⟨39752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum336 (mem198 Elkies28.K28Q055.datum336 hm2) ⟨39753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140294

namespace Row140295
local instance : Fact (Nat.Prime 477553) := ⟨Elkies28.K28Q055.datum337.prime⟩
noncomputable def split : SplitData 477553 where
  t0 := Elkies28.K28Q055.datum337.translatedRoot
  t1 := Elkies28.K28Q055.datum338.translatedRoot
  t2 := Elkies28.K28Q055.datum339.translatedRoot
  exponent := Elkies28.K28Q055.datum337.exponent
  root0 := Elkies28.K28Q055.datum337.root
  root1 := Elkies28.K28Q055.datum338.root
  root2 := Elkies28.K28Q055.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39754, by decide⟩ ⟨39755, by decide⟩ ⟨39756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140295) = [(39754, 2), (39755, 2), (39756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum337 (mem198 Elkies28.K28Q055.datum337 hm0) ⟨39754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum338 (mem198 Elkies28.K28Q055.datum338 hm1) ⟨39755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum339 (mem198 Elkies28.K28Q055.datum339 hm2) ⟨39756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140295

namespace Row140296
local instance : Fact (Nat.Prime 477727) := ⟨Elkies28.K28Q055.datum346.prime⟩
noncomputable def split : SplitData 477727 where
  t0 := Elkies28.K28Q055.datum346.translatedRoot
  t1 := Elkies28.K28Q055.datum347.translatedRoot
  t2 := Elkies28.K28Q055.datum348.translatedRoot
  exponent := Elkies28.K28Q055.datum346.exponent
  root0 := Elkies28.K28Q055.datum346.root
  root1 := Elkies28.K28Q055.datum347.root
  root2 := Elkies28.K28Q055.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39763, by decide⟩ ⟨39764, by decide⟩ ⟨39765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140296) = [(39763, 2), (39764, 2), (39765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum346 (mem198 Elkies28.K28Q055.datum346 hm0) ⟨39763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum347 (mem198 Elkies28.K28Q055.datum347 hm1) ⟨39764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum348 (mem198 Elkies28.K28Q055.datum348 hm2) ⟨39765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140296

namespace Row140297
local instance : Fact (Nat.Prime 477731) := ⟨Elkies28.K28Q055.datum349.prime⟩
noncomputable def split : SplitData 477731 where
  t0 := Elkies28.K28Q055.datum349.translatedRoot
  t1 := Elkies28.K28Q055.datum350.translatedRoot
  t2 := Elkies28.K28Q055.datum351.translatedRoot
  exponent := Elkies28.K28Q055.datum349.exponent
  root0 := Elkies28.K28Q055.datum349.root
  root1 := Elkies28.K28Q055.datum350.root
  root2 := Elkies28.K28Q055.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39766, by decide⟩ ⟨39767, by decide⟩ ⟨39768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140297) = [(39766, 2), (39767, 2), (39768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum349 (mem198 Elkies28.K28Q055.datum349 hm0) ⟨39766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum350 (mem198 Elkies28.K28Q055.datum350 hm1) ⟨39767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum351 (mem198 Elkies28.K28Q055.datum351 hm2) ⟨39768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140297

namespace Row140298
local instance : Fact (Nat.Prime 477769) := ⟨Elkies28.K28Q055.datum352.prime⟩
noncomputable def split : SplitData 477769 where
  t0 := Elkies28.K28Q055.datum352.translatedRoot
  t1 := Elkies28.K28Q055.datum353.translatedRoot
  t2 := Elkies28.K28Q055.datum354.translatedRoot
  exponent := Elkies28.K28Q055.datum352.exponent
  root0 := Elkies28.K28Q055.datum352.root
  root1 := Elkies28.K28Q055.datum353.root
  root2 := Elkies28.K28Q055.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39769, by decide⟩ ⟨39770, by decide⟩ ⟨39771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140298) = [(39769, 2), (39770, 2), (39771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum352 (mem198 Elkies28.K28Q055.datum352 hm0) ⟨39769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum353 (mem198 Elkies28.K28Q055.datum353 hm1) ⟨39770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum354 (mem198 Elkies28.K28Q055.datum354 hm2) ⟨39771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140298

namespace Row140299
local instance : Fact (Nat.Prime 477941) := ⟨Elkies28.K28Q055.datum362.prime⟩
noncomputable def split : SplitData 477941 where
  t0 := Elkies28.K28Q055.datum362.translatedRoot
  t1 := Elkies28.K28Q055.datum363.translatedRoot
  t2 := Elkies28.K28Q055.datum364.translatedRoot
  exponent := Elkies28.K28Q055.datum362.exponent
  root0 := Elkies28.K28Q055.datum362.root
  root1 := Elkies28.K28Q055.datum363.root
  root2 := Elkies28.K28Q055.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39779, by decide⟩ ⟨39780, by decide⟩ ⟨39781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140299) = [(39779, 2), (39780, 2), (39781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum362 (mem198 Elkies28.K28Q055.datum362 hm0) ⟨39779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum363 (mem198 Elkies28.K28Q055.datum363 hm1) ⟨39780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum364 (mem198 Elkies28.K28Q055.datum364 hm2) ⟨39781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140299

namespace Row140300
local instance : Fact (Nat.Prime 477973) := ⟨Elkies28.K28Q055.datum365.prime⟩
noncomputable def split : SplitData 477973 where
  t0 := Elkies28.K28Q055.datum365.translatedRoot
  t1 := Elkies28.K28Q055.datum366.translatedRoot
  t2 := Elkies28.K28Q055.datum367.translatedRoot
  exponent := Elkies28.K28Q055.datum365.exponent
  root0 := Elkies28.K28Q055.datum365.root
  root1 := Elkies28.K28Q055.datum366.root
  root2 := Elkies28.K28Q055.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39782, by decide⟩ ⟨39783, by decide⟩ ⟨39784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140300) = [(39782, 2), (39783, 2), (39784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum365 (mem198 Elkies28.K28Q055.datum365 hm0) ⟨39782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum366 (mem198 Elkies28.K28Q055.datum366 hm1) ⟨39783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum367 (mem198 Elkies28.K28Q055.datum367 hm2) ⟨39784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140300

namespace Row140301
local instance : Fact (Nat.Prime 477977) := ⟨Elkies28.K28Q055.datum368.prime⟩
noncomputable def split : SplitData 477977 where
  t0 := Elkies28.K28Q055.datum368.translatedRoot
  t1 := Elkies28.K28Q055.datum369.translatedRoot
  t2 := Elkies28.K28Q055.datum370.translatedRoot
  exponent := Elkies28.K28Q055.datum368.exponent
  root0 := Elkies28.K28Q055.datum368.root
  root1 := Elkies28.K28Q055.datum369.root
  root2 := Elkies28.K28Q055.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39785, by decide⟩ ⟨39786, by decide⟩ ⟨39787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140301) = [(39785, 2), (39786, 2), (39787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum368 (mem198 Elkies28.K28Q055.datum368 hm0) ⟨39785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum369 (mem198 Elkies28.K28Q055.datum369 hm1) ⟨39786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum370 (mem198 Elkies28.K28Q055.datum370 hm2) ⟨39787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140301

namespace Row140302
local instance : Fact (Nat.Prime 478099) := ⟨Elkies28.K28Q055.datum374.prime⟩
noncomputable def split : SplitData 478099 where
  t0 := Elkies28.K28Q055.datum374.translatedRoot
  t1 := Elkies28.K28Q055.datum375.translatedRoot
  t2 := Elkies28.K28Q055.datum376.translatedRoot
  exponent := Elkies28.K28Q055.datum374.exponent
  root0 := Elkies28.K28Q055.datum374.root
  root1 := Elkies28.K28Q055.datum375.root
  root2 := Elkies28.K28Q055.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39791, by decide⟩ ⟨39792, by decide⟩ ⟨39793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140302) = [(39791, 2), (39792, 2), (39793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum374 (mem198 Elkies28.K28Q055.datum374 hm0) ⟨39791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum375 (mem198 Elkies28.K28Q055.datum375 hm1) ⟨39792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum376 (mem198 Elkies28.K28Q055.datum376 hm2) ⟨39793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140302

namespace Row140303
local instance : Fact (Nat.Prime 478139) := ⟨Elkies28.K28Q055.datum378.prime⟩
noncomputable def split : SplitData 478139 where
  t0 := Elkies28.K28Q055.datum378.translatedRoot
  t1 := Elkies28.K28Q055.datum379.translatedRoot
  t2 := Elkies28.K28Q055.datum380.translatedRoot
  exponent := Elkies28.K28Q055.datum378.exponent
  root0 := Elkies28.K28Q055.datum378.root
  root1 := Elkies28.K28Q055.datum379.root
  root2 := Elkies28.K28Q055.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39795, by decide⟩ ⟨39796, by decide⟩ ⟨39797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140303) = [(39795, 2), (39796, 2), (39797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ Elkies28.K28C198.rawData := by simp [Elkies28.K28C198.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum378 (mem198 Elkies28.K28Q055.datum378 hm0) ⟨39795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum379 (mem198 Elkies28.K28Q055.datum379 hm1) ⟨39796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum380 (mem198 Elkies28.K28Q055.datum380 hm2) ⟨39797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140303

namespace Row140304
local instance : Fact (Nat.Prime 478241) := ⟨Elkies28.K28Q055.datum387.prime⟩
noncomputable def split : SplitData 478241 where
  t0 := Elkies28.K28Q055.datum387.translatedRoot
  t1 := Elkies28.K28Q055.datum388.translatedRoot
  t2 := Elkies28.K28Q055.datum389.translatedRoot
  exponent := Elkies28.K28Q055.datum387.exponent
  root0 := Elkies28.K28Q055.datum387.root
  root1 := Elkies28.K28Q055.datum388.root
  root2 := Elkies28.K28Q055.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39804, by decide⟩ ⟨39805, by decide⟩ ⟨39806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140304) = [(39804, 2), (39805, 2), (39806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum387 (mem199 Elkies28.K28Q055.datum387 hm0) ⟨39804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum388 (mem199 Elkies28.K28Q055.datum388 hm1) ⟨39805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum389 (mem199 Elkies28.K28Q055.datum389 hm2) ⟨39806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140304

namespace Row140305
local instance : Fact (Nat.Prime 478271) := ⟨Elkies28.K28Q055.datum391.prime⟩
noncomputable def split : SplitData 478271 where
  t0 := Elkies28.K28Q055.datum391.translatedRoot
  t1 := Elkies28.K28Q055.datum392.translatedRoot
  t2 := Elkies28.K28Q055.datum393.translatedRoot
  exponent := Elkies28.K28Q055.datum391.exponent
  root0 := Elkies28.K28Q055.datum391.root
  root1 := Elkies28.K28Q055.datum392.root
  root2 := Elkies28.K28Q055.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39808, by decide⟩ ⟨39809, by decide⟩ ⟨39810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140305) = [(39808, 2), (39809, 2), (39810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum391 (mem199 Elkies28.K28Q055.datum391 hm0) ⟨39808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum392 (mem199 Elkies28.K28Q055.datum392 hm1) ⟨39809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum393 (mem199 Elkies28.K28Q055.datum393 hm2) ⟨39810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140305

namespace Row140306
local instance : Fact (Nat.Prime 478459) := ⟨Elkies28.K28Q056.datum002.prime⟩
noncomputable def split : SplitData 478459 where
  t0 := Elkies28.K28Q056.datum002.translatedRoot
  t1 := Elkies28.K28Q056.datum003.translatedRoot
  t2 := Elkies28.K28Q056.datum004.translatedRoot
  exponent := Elkies28.K28Q056.datum002.exponent
  root0 := Elkies28.K28Q056.datum002.root
  root1 := Elkies28.K28Q056.datum003.root
  root2 := Elkies28.K28Q056.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39819, by decide⟩ ⟨39820, by decide⟩ ⟨39821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140306) = [(39819, 2), (39820, 2), (39821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum002 (mem199 Elkies28.K28Q056.datum002 hm0) ⟨39819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum003 (mem199 Elkies28.K28Q056.datum003 hm1) ⟨39820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum004 (mem199 Elkies28.K28Q056.datum004 hm2) ⟨39821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140306

namespace Row140307
local instance : Fact (Nat.Prime 478697) := ⟨Elkies28.K28Q056.datum011.prime⟩
noncomputable def split : SplitData 478697 where
  t0 := Elkies28.K28Q056.datum011.translatedRoot
  t1 := Elkies28.K28Q056.datum012.translatedRoot
  t2 := Elkies28.K28Q056.datum013.translatedRoot
  exponent := Elkies28.K28Q056.datum011.exponent
  root0 := Elkies28.K28Q056.datum011.root
  root1 := Elkies28.K28Q056.datum012.root
  root2 := Elkies28.K28Q056.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39828, by decide⟩ ⟨39829, by decide⟩ ⟨39830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140307) = [(39828, 2), (39829, 2), (39830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum011 (mem199 Elkies28.K28Q056.datum011 hm0) ⟨39828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum012 (mem199 Elkies28.K28Q056.datum012 hm1) ⟨39829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum013 (mem199 Elkies28.K28Q056.datum013 hm2) ⟨39830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140307

namespace Row140308
local instance : Fact (Nat.Prime 478727) := ⟨Elkies28.K28Q056.datum015.prime⟩
noncomputable def split : SplitData 478727 where
  t0 := Elkies28.K28Q056.datum015.translatedRoot
  t1 := Elkies28.K28Q056.datum016.translatedRoot
  t2 := Elkies28.K28Q056.datum017.translatedRoot
  exponent := Elkies28.K28Q056.datum015.exponent
  root0 := Elkies28.K28Q056.datum015.root
  root1 := Elkies28.K28Q056.datum016.root
  root2 := Elkies28.K28Q056.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39832, by decide⟩ ⟨39833, by decide⟩ ⟨39834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140308) = [(39832, 2), (39833, 2), (39834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum015 (mem199 Elkies28.K28Q056.datum015 hm0) ⟨39832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum016 (mem199 Elkies28.K28Q056.datum016 hm1) ⟨39833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum017 (mem199 Elkies28.K28Q056.datum017 hm2) ⟨39834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140308

namespace Row140309
local instance : Fact (Nat.Prime 478741) := ⟨Elkies28.K28Q056.datum019.prime⟩
noncomputable def split : SplitData 478741 where
  t0 := Elkies28.K28Q056.datum019.translatedRoot
  t1 := Elkies28.K28Q056.datum020.translatedRoot
  t2 := Elkies28.K28Q056.datum021.translatedRoot
  exponent := Elkies28.K28Q056.datum019.exponent
  root0 := Elkies28.K28Q056.datum019.root
  root1 := Elkies28.K28Q056.datum020.root
  root2 := Elkies28.K28Q056.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39836, by decide⟩ ⟨39837, by decide⟩ ⟨39838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140309) = [(39836, 2), (39837, 2), (39838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum019 (mem199 Elkies28.K28Q056.datum019 hm0) ⟨39836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum020 (mem199 Elkies28.K28Q056.datum020 hm1) ⟨39837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum021 (mem199 Elkies28.K28Q056.datum021 hm2) ⟨39838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140309

namespace Row140310
local instance : Fact (Nat.Prime 478861) := ⟨Elkies28.K28Q056.datum026.prime⟩
noncomputable def split : SplitData 478861 where
  t0 := Elkies28.K28Q056.datum026.translatedRoot
  t1 := Elkies28.K28Q056.datum027.translatedRoot
  t2 := Elkies28.K28Q056.datum028.translatedRoot
  exponent := Elkies28.K28Q056.datum026.exponent
  root0 := Elkies28.K28Q056.datum026.root
  root1 := Elkies28.K28Q056.datum027.root
  root2 := Elkies28.K28Q056.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39843, by decide⟩ ⟨39844, by decide⟩ ⟨39845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140310) = [(39843, 2), (39844, 2), (39845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum026 (mem199 Elkies28.K28Q056.datum026 hm0) ⟨39843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum027 (mem199 Elkies28.K28Q056.datum027 hm1) ⟨39844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum028 (mem199 Elkies28.K28Q056.datum028 hm2) ⟨39845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140310

namespace Row140311
local instance : Fact (Nat.Prime 478901) := ⟨Elkies28.K28Q056.datum032.prime⟩
noncomputable def split : SplitData 478901 where
  t0 := Elkies28.K28Q056.datum032.translatedRoot
  t1 := Elkies28.K28Q056.datum033.translatedRoot
  t2 := Elkies28.K28Q056.datum034.translatedRoot
  exponent := Elkies28.K28Q056.datum032.exponent
  root0 := Elkies28.K28Q056.datum032.root
  root1 := Elkies28.K28Q056.datum033.root
  root2 := Elkies28.K28Q056.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39849, by decide⟩ ⟨39850, by decide⟩ ⟨39851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140311) = [(39849, 2), (39850, 2), (39851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum032 (mem199 Elkies28.K28Q056.datum032 hm0) ⟨39849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum033 (mem199 Elkies28.K28Q056.datum033 hm1) ⟨39850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum034 (mem199 Elkies28.K28Q056.datum034 hm2) ⟨39851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140311

namespace Row140312
local instance : Fact (Nat.Prime 478943) := ⟨Elkies28.K28Q056.datum039.prime⟩
noncomputable def split : SplitData 478943 where
  t0 := Elkies28.K28Q056.datum039.translatedRoot
  t1 := Elkies28.K28Q056.datum040.translatedRoot
  t2 := Elkies28.K28Q056.datum041.translatedRoot
  exponent := Elkies28.K28Q056.datum039.exponent
  root0 := Elkies28.K28Q056.datum039.root
  root1 := Elkies28.K28Q056.datum040.root
  root2 := Elkies28.K28Q056.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39856, by decide⟩ ⟨39857, by decide⟩ ⟨39858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140312) = [(39856, 2), (39857, 2), (39858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum039 (mem199 Elkies28.K28Q056.datum039 hm0) ⟨39856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum040 (mem199 Elkies28.K28Q056.datum040 hm1) ⟨39857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum041 (mem199 Elkies28.K28Q056.datum041 hm2) ⟨39858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140312

namespace Row140313
local instance : Fact (Nat.Prime 478999) := ⟨Elkies28.K28Q056.datum045.prime⟩
noncomputable def split : SplitData 478999 where
  t0 := Elkies28.K28Q056.datum045.translatedRoot
  t1 := Elkies28.K28Q056.datum046.translatedRoot
  t2 := Elkies28.K28Q056.datum047.translatedRoot
  exponent := Elkies28.K28Q056.datum045.exponent
  root0 := Elkies28.K28Q056.datum045.root
  root1 := Elkies28.K28Q056.datum046.root
  root2 := Elkies28.K28Q056.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39862, by decide⟩ ⟨39863, by decide⟩ ⟨39864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140313) = [(39862, 2), (39863, 2), (39864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum045 (mem199 Elkies28.K28Q056.datum045 hm0) ⟨39862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum046 (mem199 Elkies28.K28Q056.datum046 hm1) ⟨39863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum047 (mem199 Elkies28.K28Q056.datum047 hm2) ⟨39864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140313

namespace Row140314
local instance : Fact (Nat.Prime 479191) := ⟨Elkies28.K28Q056.datum055.prime⟩
noncomputable def split : SplitData 479191 where
  t0 := Elkies28.K28Q056.datum055.translatedRoot
  t1 := Elkies28.K28Q056.datum056.translatedRoot
  t2 := Elkies28.K28Q056.datum057.translatedRoot
  exponent := Elkies28.K28Q056.datum055.exponent
  root0 := Elkies28.K28Q056.datum055.root
  root1 := Elkies28.K28Q056.datum056.root
  root2 := Elkies28.K28Q056.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39872, by decide⟩ ⟨39873, by decide⟩ ⟨39874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140314) = [(39872, 2), (39873, 2), (39874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum055 (mem199 Elkies28.K28Q056.datum055 hm0) ⟨39872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum056 (mem199 Elkies28.K28Q056.datum056 hm1) ⟨39873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum057 (mem199 Elkies28.K28Q056.datum057 hm2) ⟨39874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140314

namespace Row140315
local instance : Fact (Nat.Prime 479299) := ⟨Elkies28.K28Q056.datum063.prime⟩
noncomputable def split : SplitData 479299 where
  t0 := Elkies28.K28Q056.datum063.translatedRoot
  t1 := Elkies28.K28Q056.datum064.translatedRoot
  t2 := Elkies28.K28Q056.datum065.translatedRoot
  exponent := Elkies28.K28Q056.datum063.exponent
  root0 := Elkies28.K28Q056.datum063.root
  root1 := Elkies28.K28Q056.datum064.root
  root2 := Elkies28.K28Q056.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39880, by decide⟩ ⟨39881, by decide⟩ ⟨39882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140315) = [(39880, 2), (39881, 2), (39882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum063 (mem199 Elkies28.K28Q056.datum063 hm0) ⟨39880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum064 (mem199 Elkies28.K28Q056.datum064 hm1) ⟨39881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum065 (mem199 Elkies28.K28Q056.datum065 hm2) ⟨39882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140315

namespace Row140316
local instance : Fact (Nat.Prime 479309) := ⟨Elkies28.K28Q056.datum066.prime⟩
noncomputable def split : SplitData 479309 where
  t0 := Elkies28.K28Q056.datum066.translatedRoot
  t1 := Elkies28.K28Q056.datum067.translatedRoot
  t2 := Elkies28.K28Q056.datum068.translatedRoot
  exponent := Elkies28.K28Q056.datum066.exponent
  root0 := Elkies28.K28Q056.datum066.root
  root1 := Elkies28.K28Q056.datum067.root
  root2 := Elkies28.K28Q056.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39883, by decide⟩ ⟨39884, by decide⟩ ⟨39885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140316) = [(39883, 2), (39884, 2), (39885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum066 (mem199 Elkies28.K28Q056.datum066 hm0) ⟨39883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum067 (mem199 Elkies28.K28Q056.datum067 hm1) ⟨39884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum068 (mem199 Elkies28.K28Q056.datum068 hm2) ⟨39885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140316

namespace Row140317
local instance : Fact (Nat.Prime 479317) := ⟨Elkies28.K28Q056.datum069.prime⟩
noncomputable def split : SplitData 479317 where
  t0 := Elkies28.K28Q056.datum069.translatedRoot
  t1 := Elkies28.K28Q056.datum070.translatedRoot
  t2 := Elkies28.K28Q056.datum071.translatedRoot
  exponent := Elkies28.K28Q056.datum069.exponent
  root0 := Elkies28.K28Q056.datum069.root
  root1 := Elkies28.K28Q056.datum070.root
  root2 := Elkies28.K28Q056.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39886, by decide⟩ ⟨39887, by decide⟩ ⟨39888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140317) = [(39886, 2), (39887, 2), (39888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum069 (mem199 Elkies28.K28Q056.datum069 hm0) ⟨39886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum070 (mem199 Elkies28.K28Q056.datum070 hm1) ⟨39887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum071 (mem199 Elkies28.K28Q056.datum071 hm2) ⟨39888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140317

namespace Row140318
local instance : Fact (Nat.Prime 479371) := ⟨Elkies28.K28Q056.datum072.prime⟩
noncomputable def split : SplitData 479371 where
  t0 := Elkies28.K28Q056.datum072.translatedRoot
  t1 := Elkies28.K28Q056.datum073.translatedRoot
  t2 := Elkies28.K28Q056.datum074.translatedRoot
  exponent := Elkies28.K28Q056.datum072.exponent
  root0 := Elkies28.K28Q056.datum072.root
  root1 := Elkies28.K28Q056.datum073.root
  root2 := Elkies28.K28Q056.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39889, by decide⟩ ⟨39890, by decide⟩ ⟨39891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140318) = [(39889, 2), (39890, 2), (39891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum072 (mem199 Elkies28.K28Q056.datum072 hm0) ⟨39889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum073 (mem199 Elkies28.K28Q056.datum073 hm1) ⟨39890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum074 (mem199 Elkies28.K28Q056.datum074 hm2) ⟨39891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140318

namespace Row140319
local instance : Fact (Nat.Prime 479387) := ⟨Elkies28.K28Q056.datum076.prime⟩
noncomputable def split : SplitData 479387 where
  t0 := Elkies28.K28Q056.datum076.translatedRoot
  t1 := Elkies28.K28Q056.datum077.translatedRoot
  t2 := Elkies28.K28Q056.datum078.translatedRoot
  exponent := Elkies28.K28Q056.datum076.exponent
  root0 := Elkies28.K28Q056.datum076.root
  root1 := Elkies28.K28Q056.datum077.root
  root2 := Elkies28.K28Q056.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39893, by decide⟩ ⟨39894, by decide⟩ ⟨39895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140319) = [(39893, 2), (39894, 2), (39895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum076 (mem199 Elkies28.K28Q056.datum076 hm0) ⟨39893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum077 (mem199 Elkies28.K28Q056.datum077 hm1) ⟨39894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum078 (mem199 Elkies28.K28Q056.datum078 hm2) ⟨39895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140319

namespace Row140320
local instance : Fact (Nat.Prime 479461) := ⟨Elkies28.K28Q056.datum082.prime⟩
noncomputable def split : SplitData 479461 where
  t0 := Elkies28.K28Q056.datum082.translatedRoot
  t1 := Elkies28.K28Q056.datum083.translatedRoot
  t2 := Elkies28.K28Q056.datum084.translatedRoot
  exponent := Elkies28.K28Q056.datum082.exponent
  root0 := Elkies28.K28Q056.datum082.root
  root1 := Elkies28.K28Q056.datum083.root
  root2 := Elkies28.K28Q056.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39899, by decide⟩ ⟨39900, by decide⟩ ⟨39901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140320) = [(39899, 2), (39900, 2), (39901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum082 (mem199 Elkies28.K28Q056.datum082 hm0) ⟨39899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum083 (mem199 Elkies28.K28Q056.datum083 hm1) ⟨39900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum084 (mem199 Elkies28.K28Q056.datum084 hm2) ⟨39901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140320

namespace Row140321
local instance : Fact (Nat.Prime 479473) := ⟨Elkies28.K28Q056.datum085.prime⟩
noncomputable def split : SplitData 479473 where
  t0 := Elkies28.K28Q056.datum085.translatedRoot
  t1 := Elkies28.K28Q056.datum086.translatedRoot
  t2 := Elkies28.K28Q056.datum087.translatedRoot
  exponent := Elkies28.K28Q056.datum085.exponent
  root0 := Elkies28.K28Q056.datum085.root
  root1 := Elkies28.K28Q056.datum086.root
  root2 := Elkies28.K28Q056.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39902, by decide⟩ ⟨39903, by decide⟩ ⟨39904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140321) = [(39902, 2), (39903, 2), (39904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum085 (mem199 Elkies28.K28Q056.datum085 hm0) ⟨39902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum086 (mem199 Elkies28.K28Q056.datum086 hm1) ⟨39903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum087 (mem199 Elkies28.K28Q056.datum087 hm2) ⟨39904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140321

namespace Row140322
local instance : Fact (Nat.Prime 479543) := ⟨Elkies28.K28Q056.datum092.prime⟩
noncomputable def split : SplitData 479543 where
  t0 := Elkies28.K28Q056.datum092.translatedRoot
  t1 := Elkies28.K28Q056.datum093.translatedRoot
  t2 := Elkies28.K28Q056.datum094.translatedRoot
  exponent := Elkies28.K28Q056.datum092.exponent
  root0 := Elkies28.K28Q056.datum092.root
  root1 := Elkies28.K28Q056.datum093.root
  root2 := Elkies28.K28Q056.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39909, by decide⟩ ⟨39910, by decide⟩ ⟨39911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140322) = [(39909, 2), (39910, 2), (39911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum092 (mem199 Elkies28.K28Q056.datum092 hm0) ⟨39909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum093 (mem199 Elkies28.K28Q056.datum093 hm1) ⟨39910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum094 (mem199 Elkies28.K28Q056.datum094 hm2) ⟨39911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140322

namespace Row140323
local instance : Fact (Nat.Prime 479599) := ⟨Elkies28.K28Q056.datum098.prime⟩
noncomputable def split : SplitData 479599 where
  t0 := Elkies28.K28Q056.datum098.translatedRoot
  t1 := Elkies28.K28Q056.datum099.translatedRoot
  t2 := Elkies28.K28Q056.datum100.translatedRoot
  exponent := Elkies28.K28Q056.datum098.exponent
  root0 := Elkies28.K28Q056.datum098.root
  root1 := Elkies28.K28Q056.datum099.root
  root2 := Elkies28.K28Q056.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39915, by decide⟩ ⟨39916, by decide⟩ ⟨39917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140323) = [(39915, 2), (39916, 2), (39917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum098 (mem199 Elkies28.K28Q056.datum098 hm0) ⟨39915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum099 (mem199 Elkies28.K28Q056.datum099 hm1) ⟨39916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum100 (mem199 Elkies28.K28Q056.datum100 hm2) ⟨39917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140323

namespace Row140324
local instance : Fact (Nat.Prime 479701) := ⟨Elkies28.K28Q056.datum103.prime⟩
noncomputable def split : SplitData 479701 where
  t0 := Elkies28.K28Q056.datum103.translatedRoot
  t1 := Elkies28.K28Q056.datum104.translatedRoot
  t2 := Elkies28.K28Q056.datum105.translatedRoot
  exponent := Elkies28.K28Q056.datum103.exponent
  root0 := Elkies28.K28Q056.datum103.root
  root1 := Elkies28.K28Q056.datum104.root
  root2 := Elkies28.K28Q056.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39920, by decide⟩ ⟨39921, by decide⟩ ⟨39922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140324) = [(39920, 2), (39921, 2), (39922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum103 (mem199 Elkies28.K28Q056.datum103 hm0) ⟨39920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum104 (mem199 Elkies28.K28Q056.datum104 hm1) ⟨39921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum105 (mem199 Elkies28.K28Q056.datum105 hm2) ⟨39922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140324

namespace Row140325
local instance : Fact (Nat.Prime 479833) := ⟨Elkies28.K28Q056.datum113.prime⟩
noncomputable def split : SplitData 479833 where
  t0 := Elkies28.K28Q056.datum113.translatedRoot
  t1 := Elkies28.K28Q056.datum114.translatedRoot
  t2 := Elkies28.K28Q056.datum115.translatedRoot
  exponent := Elkies28.K28Q056.datum113.exponent
  root0 := Elkies28.K28Q056.datum113.root
  root1 := Elkies28.K28Q056.datum114.root
  root2 := Elkies28.K28Q056.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39930, by decide⟩ ⟨39931, by decide⟩ ⟨39932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140325) = [(39930, 2), (39931, 2), (39932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum113 (mem199 Elkies28.K28Q056.datum113 hm0) ⟨39930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum114 (mem199 Elkies28.K28Q056.datum114 hm1) ⟨39931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum115 (mem199 Elkies28.K28Q056.datum115 hm2) ⟨39932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140325

namespace Row140326
local instance : Fact (Nat.Prime 480169) := ⟨Elkies28.K28Q056.datum133.prime⟩
noncomputable def split : SplitData 480169 where
  t0 := Elkies28.K28Q056.datum133.translatedRoot
  t1 := Elkies28.K28Q056.datum134.translatedRoot
  t2 := Elkies28.K28Q056.datum135.translatedRoot
  exponent := Elkies28.K28Q056.datum133.exponent
  root0 := Elkies28.K28Q056.datum133.root
  root1 := Elkies28.K28Q056.datum134.root
  root2 := Elkies28.K28Q056.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39950, by decide⟩ ⟨39951, by decide⟩ ⟨39952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140326) = [(39950, 2), (39951, 2), (39952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum133 (mem199 Elkies28.K28Q056.datum133 hm0) ⟨39950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum134 (mem199 Elkies28.K28Q056.datum134 hm1) ⟨39951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum135 (mem199 Elkies28.K28Q056.datum135 hm2) ⟨39952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140326

namespace Row140327
local instance : Fact (Nat.Prime 480329) := ⟨Elkies28.K28Q056.datum139.prime⟩
noncomputable def split : SplitData 480329 where
  t0 := Elkies28.K28Q056.datum139.translatedRoot
  t1 := Elkies28.K28Q056.datum140.translatedRoot
  t2 := Elkies28.K28Q056.datum141.translatedRoot
  exponent := Elkies28.K28Q056.datum139.exponent
  root0 := Elkies28.K28Q056.datum139.root
  root1 := Elkies28.K28Q056.datum140.root
  root2 := Elkies28.K28Q056.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39956, by decide⟩ ⟨39957, by decide⟩ ⟨39958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140327) = [(39956, 2), (39957, 2), (39958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum139 (mem199 Elkies28.K28Q056.datum139 hm0) ⟨39956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum140 (mem199 Elkies28.K28Q056.datum140 hm1) ⟨39957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum141 (mem199 Elkies28.K28Q056.datum141 hm2) ⟨39958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140327

namespace Row140328
local instance : Fact (Nat.Prime 480379) := ⟨Elkies28.K28Q056.datum146.prime⟩
noncomputable def split : SplitData 480379 where
  t0 := Elkies28.K28Q056.datum146.translatedRoot
  t1 := Elkies28.K28Q056.datum147.translatedRoot
  t2 := Elkies28.K28Q056.datum148.translatedRoot
  exponent := Elkies28.K28Q056.datum146.exponent
  root0 := Elkies28.K28Q056.datum146.root
  root1 := Elkies28.K28Q056.datum147.root
  root2 := Elkies28.K28Q056.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39963, by decide⟩ ⟨39964, by decide⟩ ⟨39965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140328) = [(39963, 2), (39964, 2), (39965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum146 (mem199 Elkies28.K28Q056.datum146 hm0) ⟨39963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum147 (mem199 Elkies28.K28Q056.datum147 hm1) ⟨39964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum148 (mem199 Elkies28.K28Q056.datum148 hm2) ⟨39965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140328

namespace Row140329
local instance : Fact (Nat.Prime 480383) := ⟨Elkies28.K28Q056.datum149.prime⟩
noncomputable def split : SplitData 480383 where
  t0 := Elkies28.K28Q056.datum149.translatedRoot
  t1 := Elkies28.K28Q056.datum150.translatedRoot
  t2 := Elkies28.K28Q056.datum151.translatedRoot
  exponent := Elkies28.K28Q056.datum149.exponent
  root0 := Elkies28.K28Q056.datum149.root
  root1 := Elkies28.K28Q056.datum150.root
  root2 := Elkies28.K28Q056.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39966, by decide⟩ ⟨39967, by decide⟩ ⟨39968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140329) = [(39966, 2), (39967, 2), (39968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum149 (mem199 Elkies28.K28Q056.datum149 hm0) ⟨39966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum150 (mem199 Elkies28.K28Q056.datum150 hm1) ⟨39967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum151 (mem199 Elkies28.K28Q056.datum151 hm2) ⟨39968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140329

namespace Row140330
local instance : Fact (Nat.Prime 480461) := ⟨Elkies28.K28Q056.datum156.prime⟩
noncomputable def split : SplitData 480461 where
  t0 := Elkies28.K28Q056.datum156.translatedRoot
  t1 := Elkies28.K28Q056.datum157.translatedRoot
  t2 := Elkies28.K28Q056.datum158.translatedRoot
  exponent := Elkies28.K28Q056.datum156.exponent
  root0 := Elkies28.K28Q056.datum156.root
  root1 := Elkies28.K28Q056.datum157.root
  root2 := Elkies28.K28Q056.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39973, by decide⟩ ⟨39974, by decide⟩ ⟨39975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140330) = [(39973, 2), (39974, 2), (39975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum156 (mem199 Elkies28.K28Q056.datum156 hm0) ⟨39973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum157 (mem199 Elkies28.K28Q056.datum157 hm1) ⟨39974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum158 (mem199 Elkies28.K28Q056.datum158 hm2) ⟨39975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140330

namespace Row140331
local instance : Fact (Nat.Prime 480517) := ⟨Elkies28.K28Q056.datum162.prime⟩
noncomputable def split : SplitData 480517 where
  t0 := Elkies28.K28Q056.datum162.translatedRoot
  t1 := Elkies28.K28Q056.datum163.translatedRoot
  t2 := Elkies28.K28Q056.datum164.translatedRoot
  exponent := Elkies28.K28Q056.datum162.exponent
  root0 := Elkies28.K28Q056.datum162.root
  root1 := Elkies28.K28Q056.datum163.root
  root2 := Elkies28.K28Q056.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39979, by decide⟩ ⟨39980, by decide⟩ ⟨39981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140331) = [(39979, 2), (39980, 2), (39981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum162 (mem199 Elkies28.K28Q056.datum162 hm0) ⟨39979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum163 (mem199 Elkies28.K28Q056.datum163 hm1) ⟨39980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum164 (mem199 Elkies28.K28Q056.datum164 hm2) ⟨39981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140331

namespace Row140332
local instance : Fact (Nat.Prime 480587) := ⟨Elkies28.K28Q056.datum170.prime⟩
noncomputable def split : SplitData 480587 where
  t0 := Elkies28.K28Q056.datum170.translatedRoot
  t1 := Elkies28.K28Q056.datum171.translatedRoot
  t2 := Elkies28.K28Q056.datum172.translatedRoot
  exponent := Elkies28.K28Q056.datum170.exponent
  root0 := Elkies28.K28Q056.datum170.root
  root1 := Elkies28.K28Q056.datum171.root
  root2 := Elkies28.K28Q056.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39987, by decide⟩ ⟨39988, by decide⟩ ⟨39989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140332) = [(39987, 2), (39988, 2), (39989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum170 (mem199 Elkies28.K28Q056.datum170 hm0) ⟨39987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum171 (mem199 Elkies28.K28Q056.datum171 hm1) ⟨39988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum172 (mem199 Elkies28.K28Q056.datum172 hm2) ⟨39989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140332

namespace Row140333
local instance : Fact (Nat.Prime 480647) := ⟨Elkies28.K28Q056.datum173.prime⟩
noncomputable def split : SplitData 480647 where
  t0 := Elkies28.K28Q056.datum173.translatedRoot
  t1 := Elkies28.K28Q056.datum174.translatedRoot
  t2 := Elkies28.K28Q056.datum175.translatedRoot
  exponent := Elkies28.K28Q056.datum173.exponent
  root0 := Elkies28.K28Q056.datum173.root
  root1 := Elkies28.K28Q056.datum174.root
  root2 := Elkies28.K28Q056.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39990, by decide⟩ ⟨39991, by decide⟩ ⟨39992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140333) = [(39990, 2), (39991, 2), (39992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum173 (mem199 Elkies28.K28Q056.datum173 hm0) ⟨39990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum174 (mem199 Elkies28.K28Q056.datum174 hm1) ⟨39991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum175 (mem199 Elkies28.K28Q056.datum175 hm2) ⟨39992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140333

namespace Row140334
local instance : Fact (Nat.Prime 480731) := ⟨Elkies28.K28Q056.datum178.prime⟩
noncomputable def split : SplitData 480731 where
  t0 := Elkies28.K28Q056.datum178.translatedRoot
  t1 := Elkies28.K28Q056.datum179.translatedRoot
  t2 := Elkies28.K28Q056.datum180.translatedRoot
  exponent := Elkies28.K28Q056.datum178.exponent
  root0 := Elkies28.K28Q056.datum178.root
  root1 := Elkies28.K28Q056.datum179.root
  root2 := Elkies28.K28Q056.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39995, by decide⟩ ⟨39996, by decide⟩ ⟨39997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140334) = [(39995, 2), (39996, 2), (39997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum178 (mem199 Elkies28.K28Q056.datum178 hm0) ⟨39995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum179 (mem199 Elkies28.K28Q056.datum179 hm1) ⟨39996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum180 (mem199 Elkies28.K28Q056.datum180 hm2) ⟨39997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140334

namespace Row140335
local instance : Fact (Nat.Prime 480827) := ⟨Elkies28.K28Q056.datum182.prime⟩
noncomputable def split : SplitData 480827 where
  t0 := Elkies28.K28Q056.datum182.translatedRoot
  t1 := Elkies28.K28Q056.datum183.translatedRoot
  t2 := Elkies28.K28Q056.datum184.translatedRoot
  exponent := Elkies28.K28Q056.datum182.exponent
  root0 := Elkies28.K28Q056.datum182.root
  root1 := Elkies28.K28Q056.datum183.root
  root2 := Elkies28.K28Q056.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39999, by decide⟩ ⟨40000, by decide⟩ ⟨40001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140335) = [(39999, 2), (40000, 2), (40001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ Elkies28.K28C199.rawData := by simp [Elkies28.K28C199.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum182 (mem199 Elkies28.K28Q056.datum182 hm0) ⟨39999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum183 (mem200 Elkies28.K28Q056.datum183 hm1) ⟨40000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum184 (mem200 Elkies28.K28Q056.datum184 hm2) ⟨40001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140335

namespace Row140336
local instance : Fact (Nat.Prime 480989) := ⟨Elkies28.K28Q056.datum193.prime⟩
noncomputable def split : SplitData 480989 where
  t0 := Elkies28.K28Q056.datum193.translatedRoot
  t1 := Elkies28.K28Q056.datum194.translatedRoot
  t2 := Elkies28.K28Q056.datum195.translatedRoot
  exponent := Elkies28.K28Q056.datum193.exponent
  root0 := Elkies28.K28Q056.datum193.root
  root1 := Elkies28.K28Q056.datum194.root
  root2 := Elkies28.K28Q056.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40010, by decide⟩ ⟨40011, by decide⟩ ⟨40012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140336) = [(40010, 2), (40011, 2), (40012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum193 (mem200 Elkies28.K28Q056.datum193 hm0) ⟨40010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum194 (mem200 Elkies28.K28Q056.datum194 hm1) ⟨40011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum195 (mem200 Elkies28.K28Q056.datum195 hm2) ⟨40012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140336

namespace Row140337
local instance : Fact (Nat.Prime 481051) := ⟨Elkies28.K28Q056.datum201.prime⟩
noncomputable def split : SplitData 481051 where
  t0 := Elkies28.K28Q056.datum201.translatedRoot
  t1 := Elkies28.K28Q056.datum202.translatedRoot
  t2 := Elkies28.K28Q056.datum203.translatedRoot
  exponent := Elkies28.K28Q056.datum201.exponent
  root0 := Elkies28.K28Q056.datum201.root
  root1 := Elkies28.K28Q056.datum202.root
  root2 := Elkies28.K28Q056.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40018, by decide⟩ ⟨40019, by decide⟩ ⟨40020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140337) = [(40018, 2), (40019, 2), (40020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum201 (mem200 Elkies28.K28Q056.datum201 hm0) ⟨40018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum202 (mem200 Elkies28.K28Q056.datum202 hm1) ⟨40019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum203 (mem200 Elkies28.K28Q056.datum203 hm2) ⟨40020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140337

namespace Row140338
local instance : Fact (Nat.Prime 481097) := ⟨Elkies28.K28Q056.datum205.prime⟩
noncomputable def split : SplitData 481097 where
  t0 := Elkies28.K28Q056.datum205.translatedRoot
  t1 := Elkies28.K28Q056.datum206.translatedRoot
  t2 := Elkies28.K28Q056.datum207.translatedRoot
  exponent := Elkies28.K28Q056.datum205.exponent
  root0 := Elkies28.K28Q056.datum205.root
  root1 := Elkies28.K28Q056.datum206.root
  root2 := Elkies28.K28Q056.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40022, by decide⟩ ⟨40023, by decide⟩ ⟨40024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140338) = [(40022, 2), (40023, 2), (40024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum205 (mem200 Elkies28.K28Q056.datum205 hm0) ⟨40022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum206 (mem200 Elkies28.K28Q056.datum206 hm1) ⟨40023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum207 (mem200 Elkies28.K28Q056.datum207 hm2) ⟨40024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140338

namespace Row140339
local instance : Fact (Nat.Prime 481181) := ⟨Elkies28.K28Q056.datum215.prime⟩
noncomputable def split : SplitData 481181 where
  t0 := Elkies28.K28Q056.datum215.translatedRoot
  t1 := Elkies28.K28Q056.datum216.translatedRoot
  t2 := Elkies28.K28Q056.datum217.translatedRoot
  exponent := Elkies28.K28Q056.datum215.exponent
  root0 := Elkies28.K28Q056.datum215.root
  root1 := Elkies28.K28Q056.datum216.root
  root2 := Elkies28.K28Q056.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40032, by decide⟩ ⟨40033, by decide⟩ ⟨40034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140339) = [(40032, 2), (40033, 2), (40034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum215 (mem200 Elkies28.K28Q056.datum215 hm0) ⟨40032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum216 (mem200 Elkies28.K28Q056.datum216 hm1) ⟨40033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum217 (mem200 Elkies28.K28Q056.datum217 hm2) ⟨40034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140339

namespace Row140340
local instance : Fact (Nat.Prime 481231) := ⟨Elkies28.K28Q056.datum219.prime⟩
noncomputable def split : SplitData 481231 where
  t0 := Elkies28.K28Q056.datum219.translatedRoot
  t1 := Elkies28.K28Q056.datum220.translatedRoot
  t2 := Elkies28.K28Q056.datum221.translatedRoot
  exponent := Elkies28.K28Q056.datum219.exponent
  root0 := Elkies28.K28Q056.datum219.root
  root1 := Elkies28.K28Q056.datum220.root
  root2 := Elkies28.K28Q056.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40036, by decide⟩ ⟨40037, by decide⟩ ⟨40038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140340) = [(40036, 2), (40037, 2), (40038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum219 (mem200 Elkies28.K28Q056.datum219 hm0) ⟨40036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum220 (mem200 Elkies28.K28Q056.datum220 hm1) ⟨40037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum221 (mem200 Elkies28.K28Q056.datum221 hm2) ⟨40038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140340

namespace Row140341
local instance : Fact (Nat.Prime 481373) := ⟨Elkies28.K28Q056.datum226.prime⟩
noncomputable def split : SplitData 481373 where
  t0 := Elkies28.K28Q056.datum226.translatedRoot
  t1 := Elkies28.K28Q056.datum227.translatedRoot
  t2 := Elkies28.K28Q056.datum228.translatedRoot
  exponent := Elkies28.K28Q056.datum226.exponent
  root0 := Elkies28.K28Q056.datum226.root
  root1 := Elkies28.K28Q056.datum227.root
  root2 := Elkies28.K28Q056.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40043, by decide⟩ ⟨40044, by decide⟩ ⟨40045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140341) = [(40043, 2), (40044, 2), (40045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum226 (mem200 Elkies28.K28Q056.datum226 hm0) ⟨40043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum227 (mem200 Elkies28.K28Q056.datum227 hm1) ⟨40044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum228 (mem200 Elkies28.K28Q056.datum228 hm2) ⟨40045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140341

namespace Row140342
local instance : Fact (Nat.Prime 481577) := ⟨Elkies28.K28Q056.datum236.prime⟩
noncomputable def split : SplitData 481577 where
  t0 := Elkies28.K28Q056.datum236.translatedRoot
  t1 := Elkies28.K28Q056.datum237.translatedRoot
  t2 := Elkies28.K28Q056.datum238.translatedRoot
  exponent := Elkies28.K28Q056.datum236.exponent
  root0 := Elkies28.K28Q056.datum236.root
  root1 := Elkies28.K28Q056.datum237.root
  root2 := Elkies28.K28Q056.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40053, by decide⟩ ⟨40054, by decide⟩ ⟨40055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140342) = [(40053, 2), (40054, 2), (40055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum236 (mem200 Elkies28.K28Q056.datum236 hm0) ⟨40053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum237 (mem200 Elkies28.K28Q056.datum237 hm1) ⟨40054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum238 (mem200 Elkies28.K28Q056.datum238 hm2) ⟨40055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140342

namespace Row140343
local instance : Fact (Nat.Prime 481651) := ⟨Elkies28.K28Q056.datum242.prime⟩
noncomputable def split : SplitData 481651 where
  t0 := Elkies28.K28Q056.datum242.translatedRoot
  t1 := Elkies28.K28Q056.datum243.translatedRoot
  t2 := Elkies28.K28Q056.datum244.translatedRoot
  exponent := Elkies28.K28Q056.datum242.exponent
  root0 := Elkies28.K28Q056.datum242.root
  root1 := Elkies28.K28Q056.datum243.root
  root2 := Elkies28.K28Q056.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40059, by decide⟩ ⟨40060, by decide⟩ ⟨40061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140343) = [(40059, 2), (40060, 2), (40061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum242 (mem200 Elkies28.K28Q056.datum242 hm0) ⟨40059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum243 (mem200 Elkies28.K28Q056.datum243 hm1) ⟨40060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum244 (mem200 Elkies28.K28Q056.datum244 hm2) ⟨40061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140343

namespace Row140344
local instance : Fact (Nat.Prime 481699) := ⟨Elkies28.K28Q056.datum248.prime⟩
noncomputable def split : SplitData 481699 where
  t0 := Elkies28.K28Q056.datum248.translatedRoot
  t1 := Elkies28.K28Q056.datum249.translatedRoot
  t2 := Elkies28.K28Q056.datum250.translatedRoot
  exponent := Elkies28.K28Q056.datum248.exponent
  root0 := Elkies28.K28Q056.datum248.root
  root1 := Elkies28.K28Q056.datum249.root
  root2 := Elkies28.K28Q056.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40065, by decide⟩ ⟨40066, by decide⟩ ⟨40067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140344) = [(40065, 2), (40066, 2), (40067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum248 (mem200 Elkies28.K28Q056.datum248 hm0) ⟨40065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum249 (mem200 Elkies28.K28Q056.datum249 hm1) ⟨40066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum250 (mem200 Elkies28.K28Q056.datum250 hm2) ⟨40067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140344

namespace Row140345
local instance : Fact (Nat.Prime 482093) := ⟨Elkies28.K28Q056.datum264.prime⟩
noncomputable def split : SplitData 482093 where
  t0 := Elkies28.K28Q056.datum264.translatedRoot
  t1 := Elkies28.K28Q056.datum265.translatedRoot
  t2 := Elkies28.K28Q056.datum266.translatedRoot
  exponent := Elkies28.K28Q056.datum264.exponent
  root0 := Elkies28.K28Q056.datum264.root
  root1 := Elkies28.K28Q056.datum265.root
  root2 := Elkies28.K28Q056.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40081, by decide⟩ ⟨40082, by decide⟩ ⟨40083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140345) = [(40081, 2), (40082, 2), (40083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum264 (mem200 Elkies28.K28Q056.datum264 hm0) ⟨40081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum265 (mem200 Elkies28.K28Q056.datum265 hm1) ⟨40082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum266 (mem200 Elkies28.K28Q056.datum266 hm2) ⟨40083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140345

namespace Row140346
local instance : Fact (Nat.Prime 482179) := ⟨Elkies28.K28Q056.datum269.prime⟩
noncomputable def split : SplitData 482179 where
  t0 := Elkies28.K28Q056.datum269.translatedRoot
  t1 := Elkies28.K28Q056.datum270.translatedRoot
  t2 := Elkies28.K28Q056.datum271.translatedRoot
  exponent := Elkies28.K28Q056.datum269.exponent
  root0 := Elkies28.K28Q056.datum269.root
  root1 := Elkies28.K28Q056.datum270.root
  root2 := Elkies28.K28Q056.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40086, by decide⟩ ⟨40087, by decide⟩ ⟨40088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140346) = [(40086, 2), (40087, 2), (40088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum269 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum270 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum271 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum269 (mem200 Elkies28.K28Q056.datum269 hm0) ⟨40086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum270 (mem200 Elkies28.K28Q056.datum270 hm1) ⟨40087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum271 (mem200 Elkies28.K28Q056.datum271 hm2) ⟨40088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140346

namespace Row140347
local instance : Fact (Nat.Prime 482203) := ⟨Elkies28.K28Q056.datum272.prime⟩
noncomputable def split : SplitData 482203 where
  t0 := Elkies28.K28Q056.datum272.translatedRoot
  t1 := Elkies28.K28Q056.datum273.translatedRoot
  t2 := Elkies28.K28Q056.datum274.translatedRoot
  exponent := Elkies28.K28Q056.datum272.exponent
  root0 := Elkies28.K28Q056.datum272.root
  root1 := Elkies28.K28Q056.datum273.root
  root2 := Elkies28.K28Q056.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40089, by decide⟩ ⟨40090, by decide⟩ ⟨40091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140347) = [(40089, 2), (40090, 2), (40091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum272 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum273 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum274 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum272 (mem200 Elkies28.K28Q056.datum272 hm0) ⟨40089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum273 (mem200 Elkies28.K28Q056.datum273 hm1) ⟨40090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum274 (mem200 Elkies28.K28Q056.datum274 hm2) ⟨40091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140347

def part000 : List (Fin 149155) := [rowFin 140248, rowFin 140249, rowFin 140250, rowFin 140251, rowFin 140252, rowFin 140253, rowFin 140254, rowFin 140255, rowFin 140256, rowFin 140257]

def part001 : List (Fin 149155) := [rowFin 140258, rowFin 140259, rowFin 140260, rowFin 140261, rowFin 140262, rowFin 140263, rowFin 140264, rowFin 140265, rowFin 140266, rowFin 140267]

def part002 : List (Fin 149155) := [rowFin 140268, rowFin 140269, rowFin 140270, rowFin 140271, rowFin 140272, rowFin 140273, rowFin 140274, rowFin 140275, rowFin 140276, rowFin 140277]

def part003 : List (Fin 149155) := [rowFin 140278, rowFin 140279, rowFin 140280, rowFin 140281, rowFin 140282, rowFin 140283, rowFin 140284, rowFin 140285, rowFin 140286, rowFin 140287]

def part004 : List (Fin 149155) := [rowFin 140288, rowFin 140289, rowFin 140290, rowFin 140291, rowFin 140292, rowFin 140293, rowFin 140294, rowFin 140295, rowFin 140296, rowFin 140297]

def part005 : List (Fin 149155) := [rowFin 140298, rowFin 140299, rowFin 140300, rowFin 140301, rowFin 140302, rowFin 140303, rowFin 140304, rowFin 140305, rowFin 140306, rowFin 140307]

def part006 : List (Fin 149155) := [rowFin 140308, rowFin 140309, rowFin 140310, rowFin 140311, rowFin 140312, rowFin 140313, rowFin 140314, rowFin 140315, rowFin 140316, rowFin 140317]

def part007 : List (Fin 149155) := [rowFin 140318, rowFin 140319, rowFin 140320, rowFin 140321, rowFin 140322, rowFin 140323, rowFin 140324, rowFin 140325, rowFin 140326, rowFin 140327]

def part008 : List (Fin 149155) := [rowFin 140328, rowFin 140329, rowFin 140330, rowFin 140331, rowFin 140332, rowFin 140333, rowFin 140334, rowFin 140335, rowFin 140336, rowFin 140337]

def part009 : List (Fin 149155) := [rowFin 140338, rowFin 140339, rowFin 140340, rowFin 140341, rowFin 140342, rowFin 140343, rowFin 140344, rowFin 140345, rowFin 140346, rowFin 140347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140248.done (And.intro Row140249.done (And.intro Row140250.done (And.intro Row140251.done (And.intro Row140252.done (And.intro Row140253.done (And.intro Row140254.done (And.intro Row140255.done (And.intro Row140256.done (Row140257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140258.done (And.intro Row140259.done (And.intro Row140260.done (And.intro Row140261.done (And.intro Row140262.done (And.intro Row140263.done (And.intro Row140264.done (And.intro Row140265.done (And.intro Row140266.done (Row140267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140268.done (And.intro Row140269.done (And.intro Row140270.done (And.intro Row140271.done (And.intro Row140272.done (And.intro Row140273.done (And.intro Row140274.done (And.intro Row140275.done (And.intro Row140276.done (Row140277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140278.done (And.intro Row140279.done (And.intro Row140280.done (And.intro Row140281.done (And.intro Row140282.done (And.intro Row140283.done (And.intro Row140284.done (And.intro Row140285.done (And.intro Row140286.done (Row140287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140288.done (And.intro Row140289.done (And.intro Row140290.done (And.intro Row140291.done (And.intro Row140292.done (And.intro Row140293.done (And.intro Row140294.done (And.intro Row140295.done (And.intro Row140296.done (Row140297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140298.done (And.intro Row140299.done (And.intro Row140300.done (And.intro Row140301.done (And.intro Row140302.done (And.intro Row140303.done (And.intro Row140304.done (And.intro Row140305.done (And.intro Row140306.done (Row140307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140308.done (And.intro Row140309.done (And.intro Row140310.done (And.intro Row140311.done (And.intro Row140312.done (And.intro Row140313.done (And.intro Row140314.done (And.intro Row140315.done (And.intro Row140316.done (Row140317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140318.done (And.intro Row140319.done (And.intro Row140320.done (And.intro Row140321.done (And.intro Row140322.done (And.intro Row140323.done (And.intro Row140324.done (And.intro Row140325.done (And.intro Row140326.done (Row140327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140328.done (And.intro Row140329.done (And.intro Row140330.done (And.intro Row140331.done (And.intro Row140332.done (And.intro Row140333.done (And.intro Row140334.done (And.intro Row140335.done (And.intro Row140336.done (Row140337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140338.done (And.intro Row140339.done (And.intro Row140340.done (And.intro Row140341.done (And.intro Row140342.done (And.intro Row140343.done (And.intro Row140344.done (And.intro Row140345.done (And.intro Row140346.done (Row140347.done)))))))))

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
end Elkies28.ScalarShards.G067
