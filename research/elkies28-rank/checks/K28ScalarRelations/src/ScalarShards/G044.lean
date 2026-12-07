import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q020
import roots.K28Q021
import roots.K28Q022

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G044
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem128 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C128.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

private lemma mem129 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C129.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem130 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C130.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem131 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C131.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row137948
local instance : Fact (Nat.Prime 296551) := ⟨Elkies28.K28Q020.datum334.prime⟩
noncomputable def split : SplitData 296551 where
  t0 := Elkies28.K28Q020.datum334.translatedRoot
  t1 := Elkies28.K28Q020.datum335.translatedRoot
  t2 := Elkies28.K28Q020.datum336.translatedRoot
  exponent := Elkies28.K28Q020.datum334.exponent
  root0 := Elkies28.K28Q020.datum334.root
  root1 := Elkies28.K28Q020.datum335.root
  root2 := Elkies28.K28Q020.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25751, by decide⟩ ⟨25752, by decide⟩ ⟨25753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137948) = [(25751, 2), (25752, 2), (25753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum334 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum335 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum336 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum334 (mem128 Elkies28.K28Q020.datum334 hm0) ⟨25751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum335 (mem128 Elkies28.K28Q020.datum335 hm1) ⟨25752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum336 (mem128 Elkies28.K28Q020.datum336 hm2) ⟨25753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137948

namespace Row137949
local instance : Fact (Nat.Prime 296561) := ⟨Elkies28.K28Q020.datum338.prime⟩
noncomputable def split : SplitData 296561 where
  t0 := Elkies28.K28Q020.datum338.translatedRoot
  t1 := Elkies28.K28Q020.datum339.translatedRoot
  t2 := Elkies28.K28Q020.datum340.translatedRoot
  exponent := Elkies28.K28Q020.datum338.exponent
  root0 := Elkies28.K28Q020.datum338.root
  root1 := Elkies28.K28Q020.datum339.root
  root2 := Elkies28.K28Q020.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25755, by decide⟩ ⟨25756, by decide⟩ ⟨25757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137949) = [(25755, 2), (25756, 2), (25757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum338 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum339 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum340 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum338 (mem128 Elkies28.K28Q020.datum338 hm0) ⟨25755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum339 (mem128 Elkies28.K28Q020.datum339 hm1) ⟨25756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum340 (mem128 Elkies28.K28Q020.datum340 hm2) ⟨25757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137949

namespace Row137950
local instance : Fact (Nat.Prime 296581) := ⟨Elkies28.K28Q020.datum343.prime⟩
noncomputable def split : SplitData 296581 where
  t0 := Elkies28.K28Q020.datum343.translatedRoot
  t1 := Elkies28.K28Q020.datum344.translatedRoot
  t2 := Elkies28.K28Q020.datum345.translatedRoot
  exponent := Elkies28.K28Q020.datum343.exponent
  root0 := Elkies28.K28Q020.datum343.root
  root1 := Elkies28.K28Q020.datum344.root
  root2 := Elkies28.K28Q020.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25760, by decide⟩ ⟨25761, by decide⟩ ⟨25762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137950) = [(25760, 2), (25761, 2), (25762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum343 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum344 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum345 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum343 (mem128 Elkies28.K28Q020.datum343 hm0) ⟨25760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum344 (mem128 Elkies28.K28Q020.datum344 hm1) ⟨25761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum345 (mem128 Elkies28.K28Q020.datum345 hm2) ⟨25762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137950

namespace Row137951
local instance : Fact (Nat.Prime 296741) := ⟨Elkies28.K28Q020.datum354.prime⟩
noncomputable def split : SplitData 296741 where
  t0 := Elkies28.K28Q020.datum354.translatedRoot
  t1 := Elkies28.K28Q020.datum355.translatedRoot
  t2 := Elkies28.K28Q020.datum356.translatedRoot
  exponent := Elkies28.K28Q020.datum354.exponent
  root0 := Elkies28.K28Q020.datum354.root
  root1 := Elkies28.K28Q020.datum355.root
  root2 := Elkies28.K28Q020.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25771, by decide⟩ ⟨25772, by decide⟩ ⟨25773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137951) = [(25771, 2), (25772, 2), (25773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum354 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum355 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum356 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum354 (mem128 Elkies28.K28Q020.datum354 hm0) ⟨25771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum355 (mem128 Elkies28.K28Q020.datum355 hm1) ⟨25772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum356 (mem128 Elkies28.K28Q020.datum356 hm2) ⟨25773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137951

namespace Row137952
local instance : Fact (Nat.Prime 296909) := ⟨Elkies28.K28Q020.datum361.prime⟩
noncomputable def split : SplitData 296909 where
  t0 := Elkies28.K28Q020.datum361.translatedRoot
  t1 := Elkies28.K28Q020.datum362.translatedRoot
  t2 := Elkies28.K28Q020.datum363.translatedRoot
  exponent := Elkies28.K28Q020.datum361.exponent
  root0 := Elkies28.K28Q020.datum361.root
  root1 := Elkies28.K28Q020.datum362.root
  root2 := Elkies28.K28Q020.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25778, by decide⟩ ⟨25779, by decide⟩ ⟨25780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137952) = [(25778, 2), (25779, 2), (25780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum361 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum362 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum363 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum361 (mem128 Elkies28.K28Q020.datum361 hm0) ⟨25778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum362 (mem128 Elkies28.K28Q020.datum362 hm1) ⟨25779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum363 (mem128 Elkies28.K28Q020.datum363 hm2) ⟨25780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137952

namespace Row137953
local instance : Fact (Nat.Prime 296941) := ⟨Elkies28.K28Q020.datum366.prime⟩
noncomputable def split : SplitData 296941 where
  t0 := Elkies28.K28Q020.datum366.translatedRoot
  t1 := Elkies28.K28Q020.datum367.translatedRoot
  t2 := Elkies28.K28Q020.datum368.translatedRoot
  exponent := Elkies28.K28Q020.datum366.exponent
  root0 := Elkies28.K28Q020.datum366.root
  root1 := Elkies28.K28Q020.datum367.root
  root2 := Elkies28.K28Q020.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25783, by decide⟩ ⟨25784, by decide⟩ ⟨25785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137953) = [(25783, 2), (25784, 2), (25785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum366 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum367 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum368 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum366 (mem128 Elkies28.K28Q020.datum366 hm0) ⟨25783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum367 (mem128 Elkies28.K28Q020.datum367 hm1) ⟨25784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum368 (mem128 Elkies28.K28Q020.datum368 hm2) ⟨25785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137953

namespace Row137954
local instance : Fact (Nat.Prime 297079) := ⟨Elkies28.K28Q020.datum374.prime⟩
noncomputable def split : SplitData 297079 where
  t0 := Elkies28.K28Q020.datum374.translatedRoot
  t1 := Elkies28.K28Q020.datum375.translatedRoot
  t2 := Elkies28.K28Q020.datum376.translatedRoot
  exponent := Elkies28.K28Q020.datum374.exponent
  root0 := Elkies28.K28Q020.datum374.root
  root1 := Elkies28.K28Q020.datum375.root
  root2 := Elkies28.K28Q020.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25791, by decide⟩ ⟨25792, by decide⟩ ⟨25793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137954) = [(25791, 2), (25792, 2), (25793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum374 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum375 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum376 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum374 (mem128 Elkies28.K28Q020.datum374 hm0) ⟨25791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum375 (mem128 Elkies28.K28Q020.datum375 hm1) ⟨25792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum376 (mem128 Elkies28.K28Q020.datum376 hm2) ⟨25793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137954

namespace Row137955
local instance : Fact (Nat.Prime 297371) := ⟨Elkies28.K28Q020.datum388.prime⟩
noncomputable def split : SplitData 297371 where
  t0 := Elkies28.K28Q020.datum388.translatedRoot
  t1 := Elkies28.K28Q020.datum389.translatedRoot
  t2 := Elkies28.K28Q020.datum390.translatedRoot
  exponent := Elkies28.K28Q020.datum388.exponent
  root0 := Elkies28.K28Q020.datum388.root
  root1 := Elkies28.K28Q020.datum389.root
  root2 := Elkies28.K28Q020.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25805, by decide⟩ ⟨25806, by decide⟩ ⟨25807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137955) = [(25805, 2), (25806, 2), (25807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum388 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum389 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum390 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum388 (mem129 Elkies28.K28Q020.datum388 hm0) ⟨25805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum389 (mem129 Elkies28.K28Q020.datum389 hm1) ⟨25806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum390 (mem129 Elkies28.K28Q020.datum390 hm2) ⟨25807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137955

namespace Row137956
local instance : Fact (Nat.Prime 297523) := ⟨Elkies28.K28Q020.datum399.prime⟩
noncomputable def split : SplitData 297523 where
  t0 := Elkies28.K28Q020.datum399.translatedRoot
  t1 := Elkies28.K28Q021.datum000.translatedRoot
  t2 := Elkies28.K28Q021.datum001.translatedRoot
  exponent := Elkies28.K28Q020.datum399.exponent
  root0 := Elkies28.K28Q020.datum399.root
  root1 := Elkies28.K28Q021.datum000.root
  root2 := Elkies28.K28Q021.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25816, by decide⟩ ⟨25817, by decide⟩ ⟨25818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137956) = [(25816, 2), (25817, 2), (25818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum399 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum000 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum001 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum399 (mem129 Elkies28.K28Q020.datum399 hm0) ⟨25816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum000 (mem129 Elkies28.K28Q021.datum000 hm1) ⟨25817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum001 (mem129 Elkies28.K28Q021.datum001 hm2) ⟨25818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137956

namespace Row137957
local instance : Fact (Nat.Prime 297623) := ⟨Elkies28.K28Q021.datum008.prime⟩
noncomputable def split : SplitData 297623 where
  t0 := Elkies28.K28Q021.datum008.translatedRoot
  t1 := Elkies28.K28Q021.datum009.translatedRoot
  t2 := Elkies28.K28Q021.datum010.translatedRoot
  exponent := Elkies28.K28Q021.datum008.exponent
  root0 := Elkies28.K28Q021.datum008.root
  root1 := Elkies28.K28Q021.datum009.root
  root2 := Elkies28.K28Q021.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25825, by decide⟩ ⟨25826, by decide⟩ ⟨25827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137957) = [(25825, 2), (25826, 2), (25827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum008 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum009 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum010 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum008 (mem129 Elkies28.K28Q021.datum008 hm0) ⟨25825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum009 (mem129 Elkies28.K28Q021.datum009 hm1) ⟨25826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum010 (mem129 Elkies28.K28Q021.datum010 hm2) ⟨25827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137957

namespace Row137958
local instance : Fact (Nat.Prime 297719) := ⟨Elkies28.K28Q021.datum014.prime⟩
noncomputable def split : SplitData 297719 where
  t0 := Elkies28.K28Q021.datum014.translatedRoot
  t1 := Elkies28.K28Q021.datum015.translatedRoot
  t2 := Elkies28.K28Q021.datum016.translatedRoot
  exponent := Elkies28.K28Q021.datum014.exponent
  root0 := Elkies28.K28Q021.datum014.root
  root1 := Elkies28.K28Q021.datum015.root
  root2 := Elkies28.K28Q021.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25831, by decide⟩ ⟨25832, by decide⟩ ⟨25833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137958) = [(25831, 2), (25832, 2), (25833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum014 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum015 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum016 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum014 (mem129 Elkies28.K28Q021.datum014 hm0) ⟨25831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum015 (mem129 Elkies28.K28Q021.datum015 hm1) ⟨25832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum016 (mem129 Elkies28.K28Q021.datum016 hm2) ⟨25833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137958

namespace Row137959
local instance : Fact (Nat.Prime 297853) := ⟨Elkies28.K28Q021.datum023.prime⟩
noncomputable def split : SplitData 297853 where
  t0 := Elkies28.K28Q021.datum023.translatedRoot
  t1 := Elkies28.K28Q021.datum024.translatedRoot
  t2 := Elkies28.K28Q021.datum025.translatedRoot
  exponent := Elkies28.K28Q021.datum023.exponent
  root0 := Elkies28.K28Q021.datum023.root
  root1 := Elkies28.K28Q021.datum024.root
  root2 := Elkies28.K28Q021.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25840, by decide⟩ ⟨25841, by decide⟩ ⟨25842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137959) = [(25840, 2), (25841, 2), (25842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum023 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum024 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum025 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum023 (mem129 Elkies28.K28Q021.datum023 hm0) ⟨25840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum024 (mem129 Elkies28.K28Q021.datum024 hm1) ⟨25841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum025 (mem129 Elkies28.K28Q021.datum025 hm2) ⟨25842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137959

namespace Row137960
local instance : Fact (Nat.Prime 297889) := ⟨Elkies28.K28Q021.datum026.prime⟩
noncomputable def split : SplitData 297889 where
  t0 := Elkies28.K28Q021.datum026.translatedRoot
  t1 := Elkies28.K28Q021.datum027.translatedRoot
  t2 := Elkies28.K28Q021.datum028.translatedRoot
  exponent := Elkies28.K28Q021.datum026.exponent
  root0 := Elkies28.K28Q021.datum026.root
  root1 := Elkies28.K28Q021.datum027.root
  root2 := Elkies28.K28Q021.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25843, by decide⟩ ⟨25844, by decide⟩ ⟨25845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137960) = [(25843, 2), (25844, 2), (25845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum026 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum027 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum028 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum026 (mem129 Elkies28.K28Q021.datum026 hm0) ⟨25843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum027 (mem129 Elkies28.K28Q021.datum027 hm1) ⟨25844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum028 (mem129 Elkies28.K28Q021.datum028 hm2) ⟨25845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137960

namespace Row137961
local instance : Fact (Nat.Prime 297967) := ⟨Elkies28.K28Q021.datum032.prime⟩
noncomputable def split : SplitData 297967 where
  t0 := Elkies28.K28Q021.datum032.translatedRoot
  t1 := Elkies28.K28Q021.datum033.translatedRoot
  t2 := Elkies28.K28Q021.datum034.translatedRoot
  exponent := Elkies28.K28Q021.datum032.exponent
  root0 := Elkies28.K28Q021.datum032.root
  root1 := Elkies28.K28Q021.datum033.root
  root2 := Elkies28.K28Q021.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25849, by decide⟩ ⟨25850, by decide⟩ ⟨25851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137961) = [(25849, 2), (25850, 2), (25851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum032 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum033 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum034 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum032 (mem129 Elkies28.K28Q021.datum032 hm0) ⟨25849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum033 (mem129 Elkies28.K28Q021.datum033 hm1) ⟨25850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum034 (mem129 Elkies28.K28Q021.datum034 hm2) ⟨25851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137961

namespace Row137962
local instance : Fact (Nat.Prime 297971) := ⟨Elkies28.K28Q021.datum035.prime⟩
noncomputable def split : SplitData 297971 where
  t0 := Elkies28.K28Q021.datum035.translatedRoot
  t1 := Elkies28.K28Q021.datum036.translatedRoot
  t2 := Elkies28.K28Q021.datum037.translatedRoot
  exponent := Elkies28.K28Q021.datum035.exponent
  root0 := Elkies28.K28Q021.datum035.root
  root1 := Elkies28.K28Q021.datum036.root
  root2 := Elkies28.K28Q021.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25852, by decide⟩ ⟨25853, by decide⟩ ⟨25854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137962) = [(25852, 2), (25853, 2), (25854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum035 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum036 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum037 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum035 (mem129 Elkies28.K28Q021.datum035 hm0) ⟨25852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum036 (mem129 Elkies28.K28Q021.datum036 hm1) ⟨25853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum037 (mem129 Elkies28.K28Q021.datum037 hm2) ⟨25854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137962

namespace Row137963
local instance : Fact (Nat.Prime 298087) := ⟨Elkies28.K28Q021.datum045.prime⟩
noncomputable def split : SplitData 298087 where
  t0 := Elkies28.K28Q021.datum045.translatedRoot
  t1 := Elkies28.K28Q021.datum046.translatedRoot
  t2 := Elkies28.K28Q021.datum047.translatedRoot
  exponent := Elkies28.K28Q021.datum045.exponent
  root0 := Elkies28.K28Q021.datum045.root
  root1 := Elkies28.K28Q021.datum046.root
  root2 := Elkies28.K28Q021.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25862, by decide⟩ ⟨25863, by decide⟩ ⟨25864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137963) = [(25862, 2), (25863, 2), (25864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum045 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum046 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum047 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum045 (mem129 Elkies28.K28Q021.datum045 hm0) ⟨25862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum046 (mem129 Elkies28.K28Q021.datum046 hm1) ⟨25863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum047 (mem129 Elkies28.K28Q021.datum047 hm2) ⟨25864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137963

namespace Row137964
local instance : Fact (Nat.Prime 298099) := ⟨Elkies28.K28Q021.datum048.prime⟩
noncomputable def split : SplitData 298099 where
  t0 := Elkies28.K28Q021.datum048.translatedRoot
  t1 := Elkies28.K28Q021.datum049.translatedRoot
  t2 := Elkies28.K28Q021.datum050.translatedRoot
  exponent := Elkies28.K28Q021.datum048.exponent
  root0 := Elkies28.K28Q021.datum048.root
  root1 := Elkies28.K28Q021.datum049.root
  root2 := Elkies28.K28Q021.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25865, by decide⟩ ⟨25866, by decide⟩ ⟨25867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137964) = [(25865, 2), (25866, 2), (25867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum048 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum049 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum050 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum048 (mem129 Elkies28.K28Q021.datum048 hm0) ⟨25865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum049 (mem129 Elkies28.K28Q021.datum049 hm1) ⟨25866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum050 (mem129 Elkies28.K28Q021.datum050 hm2) ⟨25867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137964

namespace Row137965
local instance : Fact (Nat.Prime 298171) := ⟨Elkies28.K28Q021.datum053.prime⟩
noncomputable def split : SplitData 298171 where
  t0 := Elkies28.K28Q021.datum053.translatedRoot
  t1 := Elkies28.K28Q021.datum054.translatedRoot
  t2 := Elkies28.K28Q021.datum055.translatedRoot
  exponent := Elkies28.K28Q021.datum053.exponent
  root0 := Elkies28.K28Q021.datum053.root
  root1 := Elkies28.K28Q021.datum054.root
  root2 := Elkies28.K28Q021.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25870, by decide⟩ ⟨25871, by decide⟩ ⟨25872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137965) = [(25870, 2), (25871, 2), (25872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum053 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum054 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum055 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum053 (mem129 Elkies28.K28Q021.datum053 hm0) ⟨25870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum054 (mem129 Elkies28.K28Q021.datum054 hm1) ⟨25871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum055 (mem129 Elkies28.K28Q021.datum055 hm2) ⟨25872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137965

namespace Row137966
local instance : Fact (Nat.Prime 298201) := ⟨Elkies28.K28Q021.datum057.prime⟩
noncomputable def split : SplitData 298201 where
  t0 := Elkies28.K28Q021.datum057.translatedRoot
  t1 := Elkies28.K28Q021.datum058.translatedRoot
  t2 := Elkies28.K28Q021.datum059.translatedRoot
  exponent := Elkies28.K28Q021.datum057.exponent
  root0 := Elkies28.K28Q021.datum057.root
  root1 := Elkies28.K28Q021.datum058.root
  root2 := Elkies28.K28Q021.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25874, by decide⟩ ⟨25875, by decide⟩ ⟨25876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137966) = [(25874, 2), (25875, 2), (25876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum057 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum058 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum059 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum057 (mem129 Elkies28.K28Q021.datum057 hm0) ⟨25874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum058 (mem129 Elkies28.K28Q021.datum058 hm1) ⟨25875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum059 (mem129 Elkies28.K28Q021.datum059 hm2) ⟨25876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137966

namespace Row137967
local instance : Fact (Nat.Prime 298307) := ⟨Elkies28.K28Q021.datum064.prime⟩
noncomputable def split : SplitData 298307 where
  t0 := Elkies28.K28Q021.datum064.translatedRoot
  t1 := Elkies28.K28Q021.datum065.translatedRoot
  t2 := Elkies28.K28Q021.datum066.translatedRoot
  exponent := Elkies28.K28Q021.datum064.exponent
  root0 := Elkies28.K28Q021.datum064.root
  root1 := Elkies28.K28Q021.datum065.root
  root2 := Elkies28.K28Q021.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25881, by decide⟩ ⟨25882, by decide⟩ ⟨25883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137967) = [(25881, 2), (25882, 2), (25883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum064 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum065 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum066 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum064 (mem129 Elkies28.K28Q021.datum064 hm0) ⟨25881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum065 (mem129 Elkies28.K28Q021.datum065 hm1) ⟨25882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum066 (mem129 Elkies28.K28Q021.datum066 hm2) ⟨25883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137967

namespace Row137968
local instance : Fact (Nat.Prime 298339) := ⟨Elkies28.K28Q021.datum068.prime⟩
noncomputable def split : SplitData 298339 where
  t0 := Elkies28.K28Q021.datum068.translatedRoot
  t1 := Elkies28.K28Q021.datum069.translatedRoot
  t2 := Elkies28.K28Q021.datum070.translatedRoot
  exponent := Elkies28.K28Q021.datum068.exponent
  root0 := Elkies28.K28Q021.datum068.root
  root1 := Elkies28.K28Q021.datum069.root
  root2 := Elkies28.K28Q021.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25885, by decide⟩ ⟨25886, by decide⟩ ⟨25887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137968) = [(25885, 2), (25886, 2), (25887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum068 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum069 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum070 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum068 (mem129 Elkies28.K28Q021.datum068 hm0) ⟨25885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum069 (mem129 Elkies28.K28Q021.datum069 hm1) ⟨25886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum070 (mem129 Elkies28.K28Q021.datum070 hm2) ⟨25887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137968

namespace Row137969
local instance : Fact (Nat.Prime 298411) := ⟨Elkies28.K28Q021.datum075.prime⟩
noncomputable def split : SplitData 298411 where
  t0 := Elkies28.K28Q021.datum075.translatedRoot
  t1 := Elkies28.K28Q021.datum076.translatedRoot
  t2 := Elkies28.K28Q021.datum077.translatedRoot
  exponent := Elkies28.K28Q021.datum075.exponent
  root0 := Elkies28.K28Q021.datum075.root
  root1 := Elkies28.K28Q021.datum076.root
  root2 := Elkies28.K28Q021.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25892, by decide⟩ ⟨25893, by decide⟩ ⟨25894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137969) = [(25892, 2), (25893, 2), (25894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum075 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum076 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum077 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum075 (mem129 Elkies28.K28Q021.datum075 hm0) ⟨25892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum076 (mem129 Elkies28.K28Q021.datum076 hm1) ⟨25893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum077 (mem129 Elkies28.K28Q021.datum077 hm2) ⟨25894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137969

namespace Row137970
local instance : Fact (Nat.Prime 298601) := ⟨Elkies28.K28Q021.datum083.prime⟩
noncomputable def split : SplitData 298601 where
  t0 := Elkies28.K28Q021.datum083.translatedRoot
  t1 := Elkies28.K28Q021.datum084.translatedRoot
  t2 := Elkies28.K28Q021.datum085.translatedRoot
  exponent := Elkies28.K28Q021.datum083.exponent
  root0 := Elkies28.K28Q021.datum083.root
  root1 := Elkies28.K28Q021.datum084.root
  root2 := Elkies28.K28Q021.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25900, by decide⟩ ⟨25901, by decide⟩ ⟨25902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137970) = [(25900, 2), (25901, 2), (25902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum083 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum084 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum085 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum083 (mem129 Elkies28.K28Q021.datum083 hm0) ⟨25900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum084 (mem129 Elkies28.K28Q021.datum084 hm1) ⟨25901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum085 (mem129 Elkies28.K28Q021.datum085 hm2) ⟨25902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137970

namespace Row137971
local instance : Fact (Nat.Prime 298607) := ⟨Elkies28.K28Q021.datum086.prime⟩
noncomputable def split : SplitData 298607 where
  t0 := Elkies28.K28Q021.datum086.translatedRoot
  t1 := Elkies28.K28Q021.datum087.translatedRoot
  t2 := Elkies28.K28Q021.datum088.translatedRoot
  exponent := Elkies28.K28Q021.datum086.exponent
  root0 := Elkies28.K28Q021.datum086.root
  root1 := Elkies28.K28Q021.datum087.root
  root2 := Elkies28.K28Q021.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25903, by decide⟩ ⟨25904, by decide⟩ ⟨25905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137971) = [(25903, 2), (25904, 2), (25905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum086 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum087 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum088 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum086 (mem129 Elkies28.K28Q021.datum086 hm0) ⟨25903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum087 (mem129 Elkies28.K28Q021.datum087 hm1) ⟨25904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum088 (mem129 Elkies28.K28Q021.datum088 hm2) ⟨25905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137971

namespace Row137972
local instance : Fact (Nat.Prime 298679) := ⟨Elkies28.K28Q021.datum092.prime⟩
noncomputable def split : SplitData 298679 where
  t0 := Elkies28.K28Q021.datum092.translatedRoot
  t1 := Elkies28.K28Q021.datum093.translatedRoot
  t2 := Elkies28.K28Q021.datum094.translatedRoot
  exponent := Elkies28.K28Q021.datum092.exponent
  root0 := Elkies28.K28Q021.datum092.root
  root1 := Elkies28.K28Q021.datum093.root
  root2 := Elkies28.K28Q021.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25909, by decide⟩ ⟨25910, by decide⟩ ⟨25911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137972) = [(25909, 2), (25910, 2), (25911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum092 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum093 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum094 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum092 (mem129 Elkies28.K28Q021.datum092 hm0) ⟨25909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum093 (mem129 Elkies28.K28Q021.datum093 hm1) ⟨25910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum094 (mem129 Elkies28.K28Q021.datum094 hm2) ⟨25911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137972

namespace Row137973
local instance : Fact (Nat.Prime 298693) := ⟨Elkies28.K28Q021.datum097.prime⟩
noncomputable def split : SplitData 298693 where
  t0 := Elkies28.K28Q021.datum097.translatedRoot
  t1 := Elkies28.K28Q021.datum098.translatedRoot
  t2 := Elkies28.K28Q021.datum099.translatedRoot
  exponent := Elkies28.K28Q021.datum097.exponent
  root0 := Elkies28.K28Q021.datum097.root
  root1 := Elkies28.K28Q021.datum098.root
  root2 := Elkies28.K28Q021.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25914, by decide⟩ ⟨25915, by decide⟩ ⟨25916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137973) = [(25914, 2), (25915, 2), (25916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum097 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum098 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum099 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum097 (mem129 Elkies28.K28Q021.datum097 hm0) ⟨25914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum098 (mem129 Elkies28.K28Q021.datum098 hm1) ⟨25915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum099 (mem129 Elkies28.K28Q021.datum099 hm2) ⟨25916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137973

namespace Row137974
local instance : Fact (Nat.Prime 298757) := ⟨Elkies28.K28Q021.datum102.prime⟩
noncomputable def split : SplitData 298757 where
  t0 := Elkies28.K28Q021.datum102.translatedRoot
  t1 := Elkies28.K28Q021.datum103.translatedRoot
  t2 := Elkies28.K28Q021.datum104.translatedRoot
  exponent := Elkies28.K28Q021.datum102.exponent
  root0 := Elkies28.K28Q021.datum102.root
  root1 := Elkies28.K28Q021.datum103.root
  root2 := Elkies28.K28Q021.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25919, by decide⟩ ⟨25920, by decide⟩ ⟨25921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137974) = [(25919, 2), (25920, 2), (25921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum102 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum103 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum104 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum102 (mem129 Elkies28.K28Q021.datum102 hm0) ⟨25919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum103 (mem129 Elkies28.K28Q021.datum103 hm1) ⟨25920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum104 (mem129 Elkies28.K28Q021.datum104 hm2) ⟨25921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137974

namespace Row137975
local instance : Fact (Nat.Prime 298841) := ⟨Elkies28.K28Q021.datum108.prime⟩
noncomputable def split : SplitData 298841 where
  t0 := Elkies28.K28Q021.datum108.translatedRoot
  t1 := Elkies28.K28Q021.datum109.translatedRoot
  t2 := Elkies28.K28Q021.datum110.translatedRoot
  exponent := Elkies28.K28Q021.datum108.exponent
  root0 := Elkies28.K28Q021.datum108.root
  root1 := Elkies28.K28Q021.datum109.root
  root2 := Elkies28.K28Q021.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25925, by decide⟩ ⟨25926, by decide⟩ ⟨25927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137975) = [(25925, 2), (25926, 2), (25927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum108 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum109 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum110 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum108 (mem129 Elkies28.K28Q021.datum108 hm0) ⟨25925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum109 (mem129 Elkies28.K28Q021.datum109 hm1) ⟨25926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum110 (mem129 Elkies28.K28Q021.datum110 hm2) ⟨25927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137975

namespace Row137976
local instance : Fact (Nat.Prime 298853) := ⟨Elkies28.K28Q021.datum111.prime⟩
noncomputable def split : SplitData 298853 where
  t0 := Elkies28.K28Q021.datum111.translatedRoot
  t1 := Elkies28.K28Q021.datum112.translatedRoot
  t2 := Elkies28.K28Q021.datum113.translatedRoot
  exponent := Elkies28.K28Q021.datum111.exponent
  root0 := Elkies28.K28Q021.datum111.root
  root1 := Elkies28.K28Q021.datum112.root
  root2 := Elkies28.K28Q021.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25928, by decide⟩ ⟨25929, by decide⟩ ⟨25930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137976) = [(25928, 2), (25929, 2), (25930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum111 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum112 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum113 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum111 (mem129 Elkies28.K28Q021.datum111 hm0) ⟨25928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum112 (mem129 Elkies28.K28Q021.datum112 hm1) ⟨25929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum113 (mem129 Elkies28.K28Q021.datum113 hm2) ⟨25930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137976

namespace Row137977
local instance : Fact (Nat.Prime 298861) := ⟨Elkies28.K28Q021.datum114.prime⟩
noncomputable def split : SplitData 298861 where
  t0 := Elkies28.K28Q021.datum114.translatedRoot
  t1 := Elkies28.K28Q021.datum115.translatedRoot
  t2 := Elkies28.K28Q021.datum116.translatedRoot
  exponent := Elkies28.K28Q021.datum114.exponent
  root0 := Elkies28.K28Q021.datum114.root
  root1 := Elkies28.K28Q021.datum115.root
  root2 := Elkies28.K28Q021.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25931, by decide⟩ ⟨25932, by decide⟩ ⟨25933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137977) = [(25931, 2), (25932, 2), (25933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum114 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum115 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum116 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum114 (mem129 Elkies28.K28Q021.datum114 hm0) ⟨25931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum115 (mem129 Elkies28.K28Q021.datum115 hm1) ⟨25932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum116 (mem129 Elkies28.K28Q021.datum116 hm2) ⟨25933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137977

namespace Row137978
local instance : Fact (Nat.Prime 298937) := ⟨Elkies28.K28Q021.datum117.prime⟩
noncomputable def split : SplitData 298937 where
  t0 := Elkies28.K28Q021.datum117.translatedRoot
  t1 := Elkies28.K28Q021.datum118.translatedRoot
  t2 := Elkies28.K28Q021.datum119.translatedRoot
  exponent := Elkies28.K28Q021.datum117.exponent
  root0 := Elkies28.K28Q021.datum117.root
  root1 := Elkies28.K28Q021.datum118.root
  root2 := Elkies28.K28Q021.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25934, by decide⟩ ⟨25935, by decide⟩ ⟨25936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137978) = [(25934, 2), (25935, 2), (25936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum117 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum118 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum119 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum117 (mem129 Elkies28.K28Q021.datum117 hm0) ⟨25934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum118 (mem129 Elkies28.K28Q021.datum118 hm1) ⟨25935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum119 (mem129 Elkies28.K28Q021.datum119 hm2) ⟨25936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137978

namespace Row137979
local instance : Fact (Nat.Prime 299099) := ⟨Elkies28.K28Q021.datum128.prime⟩
noncomputable def split : SplitData 299099 where
  t0 := Elkies28.K28Q021.datum128.translatedRoot
  t1 := Elkies28.K28Q021.datum129.translatedRoot
  t2 := Elkies28.K28Q021.datum130.translatedRoot
  exponent := Elkies28.K28Q021.datum128.exponent
  root0 := Elkies28.K28Q021.datum128.root
  root1 := Elkies28.K28Q021.datum129.root
  root2 := Elkies28.K28Q021.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25945, by decide⟩ ⟨25946, by decide⟩ ⟨25947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137979) = [(25945, 2), (25946, 2), (25947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum128 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum129 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum130 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum128 (mem129 Elkies28.K28Q021.datum128 hm0) ⟨25945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum129 (mem129 Elkies28.K28Q021.datum129 hm1) ⟨25946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum130 (mem129 Elkies28.K28Q021.datum130 hm2) ⟨25947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137979

namespace Row137980
local instance : Fact (Nat.Prime 299261) := ⟨Elkies28.K28Q021.datum136.prime⟩
noncomputable def split : SplitData 299261 where
  t0 := Elkies28.K28Q021.datum136.translatedRoot
  t1 := Elkies28.K28Q021.datum137.translatedRoot
  t2 := Elkies28.K28Q021.datum138.translatedRoot
  exponent := Elkies28.K28Q021.datum136.exponent
  root0 := Elkies28.K28Q021.datum136.root
  root1 := Elkies28.K28Q021.datum137.root
  root2 := Elkies28.K28Q021.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25953, by decide⟩ ⟨25954, by decide⟩ ⟨25955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137980) = [(25953, 2), (25954, 2), (25955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum136 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum137 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum138 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum136 (mem129 Elkies28.K28Q021.datum136 hm0) ⟨25953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum137 (mem129 Elkies28.K28Q021.datum137 hm1) ⟨25954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum138 (mem129 Elkies28.K28Q021.datum138 hm2) ⟨25955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137980

namespace Row137981
local instance : Fact (Nat.Prime 299287) := ⟨Elkies28.K28Q021.datum140.prime⟩
noncomputable def split : SplitData 299287 where
  t0 := Elkies28.K28Q021.datum140.translatedRoot
  t1 := Elkies28.K28Q021.datum141.translatedRoot
  t2 := Elkies28.K28Q021.datum142.translatedRoot
  exponent := Elkies28.K28Q021.datum140.exponent
  root0 := Elkies28.K28Q021.datum140.root
  root1 := Elkies28.K28Q021.datum141.root
  root2 := Elkies28.K28Q021.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25957, by decide⟩ ⟨25958, by decide⟩ ⟨25959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137981) = [(25957, 2), (25958, 2), (25959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum140 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum141 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum142 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum140 (mem129 Elkies28.K28Q021.datum140 hm0) ⟨25957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum141 (mem129 Elkies28.K28Q021.datum141 hm1) ⟨25958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum142 (mem129 Elkies28.K28Q021.datum142 hm2) ⟨25959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137981

namespace Row137982
local instance : Fact (Nat.Prime 299363) := ⟨Elkies28.K28Q021.datum147.prime⟩
noncomputable def split : SplitData 299363 where
  t0 := Elkies28.K28Q021.datum147.translatedRoot
  t1 := Elkies28.K28Q021.datum148.translatedRoot
  t2 := Elkies28.K28Q021.datum149.translatedRoot
  exponent := Elkies28.K28Q021.datum147.exponent
  root0 := Elkies28.K28Q021.datum147.root
  root1 := Elkies28.K28Q021.datum148.root
  root2 := Elkies28.K28Q021.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25964, by decide⟩ ⟨25965, by decide⟩ ⟨25966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137982) = [(25964, 2), (25965, 2), (25966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum147 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum148 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum149 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum147 (mem129 Elkies28.K28Q021.datum147 hm0) ⟨25964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum148 (mem129 Elkies28.K28Q021.datum148 hm1) ⟨25965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum149 (mem129 Elkies28.K28Q021.datum149 hm2) ⟨25966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137982

namespace Row137983
local instance : Fact (Nat.Prime 299393) := ⟨Elkies28.K28Q021.datum151.prime⟩
noncomputable def split : SplitData 299393 where
  t0 := Elkies28.K28Q021.datum151.translatedRoot
  t1 := Elkies28.K28Q021.datum152.translatedRoot
  t2 := Elkies28.K28Q021.datum153.translatedRoot
  exponent := Elkies28.K28Q021.datum151.exponent
  root0 := Elkies28.K28Q021.datum151.root
  root1 := Elkies28.K28Q021.datum152.root
  root2 := Elkies28.K28Q021.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25968, by decide⟩ ⟨25969, by decide⟩ ⟨25970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137983) = [(25968, 2), (25969, 2), (25970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum151 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum152 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum153 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum151 (mem129 Elkies28.K28Q021.datum151 hm0) ⟨25968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum152 (mem129 Elkies28.K28Q021.datum152 hm1) ⟨25969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum153 (mem129 Elkies28.K28Q021.datum153 hm2) ⟨25970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137983

namespace Row137984
local instance : Fact (Nat.Prime 299471) := ⟨Elkies28.K28Q021.datum155.prime⟩
noncomputable def split : SplitData 299471 where
  t0 := Elkies28.K28Q021.datum155.translatedRoot
  t1 := Elkies28.K28Q021.datum156.translatedRoot
  t2 := Elkies28.K28Q021.datum157.translatedRoot
  exponent := Elkies28.K28Q021.datum155.exponent
  root0 := Elkies28.K28Q021.datum155.root
  root1 := Elkies28.K28Q021.datum156.root
  root2 := Elkies28.K28Q021.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25972, by decide⟩ ⟨25973, by decide⟩ ⟨25974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137984) = [(25972, 2), (25973, 2), (25974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum155 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum156 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum157 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum155 (mem129 Elkies28.K28Q021.datum155 hm0) ⟨25972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum156 (mem129 Elkies28.K28Q021.datum156 hm1) ⟨25973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum157 (mem129 Elkies28.K28Q021.datum157 hm2) ⟨25974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137984

namespace Row137985
local instance : Fact (Nat.Prime 299513) := ⟨Elkies28.K28Q021.datum160.prime⟩
noncomputable def split : SplitData 299513 where
  t0 := Elkies28.K28Q021.datum160.translatedRoot
  t1 := Elkies28.K28Q021.datum161.translatedRoot
  t2 := Elkies28.K28Q021.datum162.translatedRoot
  exponent := Elkies28.K28Q021.datum160.exponent
  root0 := Elkies28.K28Q021.datum160.root
  root1 := Elkies28.K28Q021.datum161.root
  root2 := Elkies28.K28Q021.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25977, by decide⟩ ⟨25978, by decide⟩ ⟨25979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137985) = [(25977, 2), (25978, 2), (25979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum160 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum161 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum162 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum160 (mem129 Elkies28.K28Q021.datum160 hm0) ⟨25977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum161 (mem129 Elkies28.K28Q021.datum161 hm1) ⟨25978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum162 (mem129 Elkies28.K28Q021.datum162 hm2) ⟨25979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137985

namespace Row137986
local instance : Fact (Nat.Prime 299723) := ⟨Elkies28.K28Q021.datum168.prime⟩
noncomputable def split : SplitData 299723 where
  t0 := Elkies28.K28Q021.datum168.translatedRoot
  t1 := Elkies28.K28Q021.datum169.translatedRoot
  t2 := Elkies28.K28Q021.datum170.translatedRoot
  exponent := Elkies28.K28Q021.datum168.exponent
  root0 := Elkies28.K28Q021.datum168.root
  root1 := Elkies28.K28Q021.datum169.root
  root2 := Elkies28.K28Q021.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25985, by decide⟩ ⟨25986, by decide⟩ ⟨25987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137986) = [(25985, 2), (25986, 2), (25987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum168 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum169 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum170 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum168 (mem129 Elkies28.K28Q021.datum168 hm0) ⟨25985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum169 (mem129 Elkies28.K28Q021.datum169 hm1) ⟨25986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum170 (mem129 Elkies28.K28Q021.datum170 hm2) ⟨25987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137986

namespace Row137987
local instance : Fact (Nat.Prime 299731) := ⟨Elkies28.K28Q021.datum171.prime⟩
noncomputable def split : SplitData 299731 where
  t0 := Elkies28.K28Q021.datum171.translatedRoot
  t1 := Elkies28.K28Q021.datum172.translatedRoot
  t2 := Elkies28.K28Q021.datum173.translatedRoot
  exponent := Elkies28.K28Q021.datum171.exponent
  root0 := Elkies28.K28Q021.datum171.root
  root1 := Elkies28.K28Q021.datum172.root
  root2 := Elkies28.K28Q021.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25988, by decide⟩ ⟨25989, by decide⟩ ⟨25990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137987) = [(25988, 2), (25989, 2), (25990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum171 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum172 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum173 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum171 (mem129 Elkies28.K28Q021.datum171 hm0) ⟨25988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum172 (mem129 Elkies28.K28Q021.datum172 hm1) ⟨25989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum173 (mem129 Elkies28.K28Q021.datum173 hm2) ⟨25990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137987

namespace Row137988
local instance : Fact (Nat.Prime 299743) := ⟨Elkies28.K28Q021.datum174.prime⟩
noncomputable def split : SplitData 299743 where
  t0 := Elkies28.K28Q021.datum174.translatedRoot
  t1 := Elkies28.K28Q021.datum175.translatedRoot
  t2 := Elkies28.K28Q021.datum176.translatedRoot
  exponent := Elkies28.K28Q021.datum174.exponent
  root0 := Elkies28.K28Q021.datum174.root
  root1 := Elkies28.K28Q021.datum175.root
  root2 := Elkies28.K28Q021.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25991, by decide⟩ ⟨25992, by decide⟩ ⟨25993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137988) = [(25991, 2), (25992, 2), (25993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum174 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum175 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum176 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum174 (mem129 Elkies28.K28Q021.datum174 hm0) ⟨25991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum175 (mem129 Elkies28.K28Q021.datum175 hm1) ⟨25992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum176 (mem129 Elkies28.K28Q021.datum176 hm2) ⟨25993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137988

namespace Row137989
local instance : Fact (Nat.Prime 299777) := ⟨Elkies28.K28Q021.datum177.prime⟩
noncomputable def split : SplitData 299777 where
  t0 := Elkies28.K28Q021.datum177.translatedRoot
  t1 := Elkies28.K28Q021.datum178.translatedRoot
  t2 := Elkies28.K28Q021.datum179.translatedRoot
  exponent := Elkies28.K28Q021.datum177.exponent
  root0 := Elkies28.K28Q021.datum177.root
  root1 := Elkies28.K28Q021.datum178.root
  root2 := Elkies28.K28Q021.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25994, by decide⟩ ⟨25995, by decide⟩ ⟨25996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137989) = [(25994, 2), (25995, 2), (25996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum177 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum178 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum179 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum177 (mem129 Elkies28.K28Q021.datum177 hm0) ⟨25994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum178 (mem129 Elkies28.K28Q021.datum178 hm1) ⟨25995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum179 (mem129 Elkies28.K28Q021.datum179 hm2) ⟨25996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137989

namespace Row137990
local instance : Fact (Nat.Prime 299807) := ⟨Elkies28.K28Q021.datum180.prime⟩
noncomputable def split : SplitData 299807 where
  t0 := Elkies28.K28Q021.datum180.translatedRoot
  t1 := Elkies28.K28Q021.datum181.translatedRoot
  t2 := Elkies28.K28Q021.datum182.translatedRoot
  exponent := Elkies28.K28Q021.datum180.exponent
  root0 := Elkies28.K28Q021.datum180.root
  root1 := Elkies28.K28Q021.datum181.root
  root2 := Elkies28.K28Q021.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25997, by decide⟩ ⟨25998, by decide⟩ ⟨25999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137990) = [(25997, 2), (25998, 2), (25999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum180 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum181 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum182 ∈ Elkies28.K28C129.rawData := by simp [Elkies28.K28C129.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum180 (mem129 Elkies28.K28Q021.datum180 hm0) ⟨25997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum181 (mem129 Elkies28.K28Q021.datum181 hm1) ⟨25998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum182 (mem129 Elkies28.K28Q021.datum182 hm2) ⟨25999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137990

namespace Row137991
local instance : Fact (Nat.Prime 299857) := ⟨Elkies28.K28Q021.datum184.prime⟩
noncomputable def split : SplitData 299857 where
  t0 := Elkies28.K28Q021.datum184.translatedRoot
  t1 := Elkies28.K28Q021.datum185.translatedRoot
  t2 := Elkies28.K28Q021.datum186.translatedRoot
  exponent := Elkies28.K28Q021.datum184.exponent
  root0 := Elkies28.K28Q021.datum184.root
  root1 := Elkies28.K28Q021.datum185.root
  root2 := Elkies28.K28Q021.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26001, by decide⟩ ⟨26002, by decide⟩ ⟨26003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137991) = [(26001, 2), (26002, 2), (26003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum184 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum185 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum186 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum184 (mem130 Elkies28.K28Q021.datum184 hm0) ⟨26001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum185 (mem130 Elkies28.K28Q021.datum185 hm1) ⟨26002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum186 (mem130 Elkies28.K28Q021.datum186 hm2) ⟨26003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137991

namespace Row137992
local instance : Fact (Nat.Prime 299941) := ⟨Elkies28.K28Q021.datum190.prime⟩
noncomputable def split : SplitData 299941 where
  t0 := Elkies28.K28Q021.datum190.translatedRoot
  t1 := Elkies28.K28Q021.datum191.translatedRoot
  t2 := Elkies28.K28Q021.datum192.translatedRoot
  exponent := Elkies28.K28Q021.datum190.exponent
  root0 := Elkies28.K28Q021.datum190.root
  root1 := Elkies28.K28Q021.datum191.root
  root2 := Elkies28.K28Q021.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26007, by decide⟩ ⟨26008, by decide⟩ ⟨26009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137992) = [(26007, 2), (26008, 2), (26009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum190 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum191 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum192 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum190 (mem130 Elkies28.K28Q021.datum190 hm0) ⟨26007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum191 (mem130 Elkies28.K28Q021.datum191 hm1) ⟨26008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum192 (mem130 Elkies28.K28Q021.datum192 hm2) ⟨26009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137992

namespace Row137993
local instance : Fact (Nat.Prime 300017) := ⟨Elkies28.K28Q021.datum194.prime⟩
noncomputable def split : SplitData 300017 where
  t0 := Elkies28.K28Q021.datum194.translatedRoot
  t1 := Elkies28.K28Q021.datum195.translatedRoot
  t2 := Elkies28.K28Q021.datum196.translatedRoot
  exponent := Elkies28.K28Q021.datum194.exponent
  root0 := Elkies28.K28Q021.datum194.root
  root1 := Elkies28.K28Q021.datum195.root
  root2 := Elkies28.K28Q021.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26011, by decide⟩ ⟨26012, by decide⟩ ⟨26013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137993) = [(26011, 2), (26012, 2), (26013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum194 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum195 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum196 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum194 (mem130 Elkies28.K28Q021.datum194 hm0) ⟨26011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum195 (mem130 Elkies28.K28Q021.datum195 hm1) ⟨26012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum196 (mem130 Elkies28.K28Q021.datum196 hm2) ⟨26013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137993

namespace Row137994
local instance : Fact (Nat.Prime 300073) := ⟨Elkies28.K28Q021.datum199.prime⟩
noncomputable def split : SplitData 300073 where
  t0 := Elkies28.K28Q021.datum199.translatedRoot
  t1 := Elkies28.K28Q021.datum200.translatedRoot
  t2 := Elkies28.K28Q021.datum201.translatedRoot
  exponent := Elkies28.K28Q021.datum199.exponent
  root0 := Elkies28.K28Q021.datum199.root
  root1 := Elkies28.K28Q021.datum200.root
  root2 := Elkies28.K28Q021.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26016, by decide⟩ ⟨26017, by decide⟩ ⟨26018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137994) = [(26016, 2), (26017, 2), (26018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum199 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum200 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum201 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum199 (mem130 Elkies28.K28Q021.datum199 hm0) ⟨26016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum200 (mem130 Elkies28.K28Q021.datum200 hm1) ⟨26017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum201 (mem130 Elkies28.K28Q021.datum201 hm2) ⟨26018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137994

namespace Row137995
local instance : Fact (Nat.Prime 300109) := ⟨Elkies28.K28Q021.datum203.prime⟩
noncomputable def split : SplitData 300109 where
  t0 := Elkies28.K28Q021.datum203.translatedRoot
  t1 := Elkies28.K28Q021.datum204.translatedRoot
  t2 := Elkies28.K28Q021.datum205.translatedRoot
  exponent := Elkies28.K28Q021.datum203.exponent
  root0 := Elkies28.K28Q021.datum203.root
  root1 := Elkies28.K28Q021.datum204.root
  root2 := Elkies28.K28Q021.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26020, by decide⟩ ⟨26021, by decide⟩ ⟨26022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137995) = [(26020, 2), (26021, 2), (26022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum203 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum204 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum205 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum203 (mem130 Elkies28.K28Q021.datum203 hm0) ⟨26020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum204 (mem130 Elkies28.K28Q021.datum204 hm1) ⟨26021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum205 (mem130 Elkies28.K28Q021.datum205 hm2) ⟨26022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137995

namespace Row137996
local instance : Fact (Nat.Prime 300119) := ⟨Elkies28.K28Q021.datum206.prime⟩
noncomputable def split : SplitData 300119 where
  t0 := Elkies28.K28Q021.datum206.translatedRoot
  t1 := Elkies28.K28Q021.datum207.translatedRoot
  t2 := Elkies28.K28Q021.datum208.translatedRoot
  exponent := Elkies28.K28Q021.datum206.exponent
  root0 := Elkies28.K28Q021.datum206.root
  root1 := Elkies28.K28Q021.datum207.root
  root2 := Elkies28.K28Q021.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26023, by decide⟩ ⟨26024, by decide⟩ ⟨26025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137996) = [(26023, 2), (26024, 2), (26025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum206 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum207 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum208 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum206 (mem130 Elkies28.K28Q021.datum206 hm0) ⟨26023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum207 (mem130 Elkies28.K28Q021.datum207 hm1) ⟨26024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum208 (mem130 Elkies28.K28Q021.datum208 hm2) ⟨26025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137996

namespace Row137997
local instance : Fact (Nat.Prime 300649) := ⟨Elkies28.K28Q021.datum235.prime⟩
noncomputable def split : SplitData 300649 where
  t0 := Elkies28.K28Q021.datum235.translatedRoot
  t1 := Elkies28.K28Q021.datum236.translatedRoot
  t2 := Elkies28.K28Q021.datum237.translatedRoot
  exponent := Elkies28.K28Q021.datum235.exponent
  root0 := Elkies28.K28Q021.datum235.root
  root1 := Elkies28.K28Q021.datum236.root
  root2 := Elkies28.K28Q021.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26052, by decide⟩ ⟨26053, by decide⟩ ⟨26054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137997) = [(26052, 2), (26053, 2), (26054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum235 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum236 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum237 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum235 (mem130 Elkies28.K28Q021.datum235 hm0) ⟨26052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum236 (mem130 Elkies28.K28Q021.datum236 hm1) ⟨26053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum237 (mem130 Elkies28.K28Q021.datum237 hm2) ⟨26054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137997

namespace Row137998
local instance : Fact (Nat.Prime 300661) := ⟨Elkies28.K28Q021.datum238.prime⟩
noncomputable def split : SplitData 300661 where
  t0 := Elkies28.K28Q021.datum238.translatedRoot
  t1 := Elkies28.K28Q021.datum239.translatedRoot
  t2 := Elkies28.K28Q021.datum240.translatedRoot
  exponent := Elkies28.K28Q021.datum238.exponent
  root0 := Elkies28.K28Q021.datum238.root
  root1 := Elkies28.K28Q021.datum239.root
  root2 := Elkies28.K28Q021.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26055, by decide⟩ ⟨26056, by decide⟩ ⟨26057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137998) = [(26055, 2), (26056, 2), (26057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum238 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum239 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum240 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum238 (mem130 Elkies28.K28Q021.datum238 hm0) ⟨26055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum239 (mem130 Elkies28.K28Q021.datum239 hm1) ⟨26056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum240 (mem130 Elkies28.K28Q021.datum240 hm2) ⟨26057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137998

namespace Row137999
local instance : Fact (Nat.Prime 300721) := ⟨Elkies28.K28Q021.datum243.prime⟩
noncomputable def split : SplitData 300721 where
  t0 := Elkies28.K28Q021.datum243.translatedRoot
  t1 := Elkies28.K28Q021.datum244.translatedRoot
  t2 := Elkies28.K28Q021.datum245.translatedRoot
  exponent := Elkies28.K28Q021.datum243.exponent
  root0 := Elkies28.K28Q021.datum243.root
  root1 := Elkies28.K28Q021.datum244.root
  root2 := Elkies28.K28Q021.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26060, by decide⟩ ⟨26061, by decide⟩ ⟨26062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137999) = [(26060, 2), (26061, 2), (26062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum243 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum244 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum245 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum243 (mem130 Elkies28.K28Q021.datum243 hm0) ⟨26060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum244 (mem130 Elkies28.K28Q021.datum244 hm1) ⟨26061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum245 (mem130 Elkies28.K28Q021.datum245 hm2) ⟨26062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137999

namespace Row138000
local instance : Fact (Nat.Prime 300967) := ⟨Elkies28.K28Q021.datum260.prime⟩
noncomputable def split : SplitData 300967 where
  t0 := Elkies28.K28Q021.datum260.translatedRoot
  t1 := Elkies28.K28Q021.datum261.translatedRoot
  t2 := Elkies28.K28Q021.datum262.translatedRoot
  exponent := Elkies28.K28Q021.datum260.exponent
  root0 := Elkies28.K28Q021.datum260.root
  root1 := Elkies28.K28Q021.datum261.root
  root2 := Elkies28.K28Q021.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26077, by decide⟩ ⟨26078, by decide⟩ ⟨26079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138000) = [(26077, 2), (26078, 2), (26079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum260 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum261 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum262 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum260 (mem130 Elkies28.K28Q021.datum260 hm0) ⟨26077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum261 (mem130 Elkies28.K28Q021.datum261 hm1) ⟨26078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum262 (mem130 Elkies28.K28Q021.datum262 hm2) ⟨26079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138000

namespace Row138001
local instance : Fact (Nat.Prime 300973) := ⟨Elkies28.K28Q021.datum263.prime⟩
noncomputable def split : SplitData 300973 where
  t0 := Elkies28.K28Q021.datum263.translatedRoot
  t1 := Elkies28.K28Q021.datum264.translatedRoot
  t2 := Elkies28.K28Q021.datum265.translatedRoot
  exponent := Elkies28.K28Q021.datum263.exponent
  root0 := Elkies28.K28Q021.datum263.root
  root1 := Elkies28.K28Q021.datum264.root
  root2 := Elkies28.K28Q021.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26080, by decide⟩ ⟨26081, by decide⟩ ⟨26082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138001) = [(26080, 2), (26081, 2), (26082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum263 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum264 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum265 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum263 (mem130 Elkies28.K28Q021.datum263 hm0) ⟨26080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum264 (mem130 Elkies28.K28Q021.datum264 hm1) ⟨26081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum265 (mem130 Elkies28.K28Q021.datum265 hm2) ⟨26082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138001

namespace Row138002
local instance : Fact (Nat.Prime 300997) := ⟨Elkies28.K28Q021.datum266.prime⟩
noncomputable def split : SplitData 300997 where
  t0 := Elkies28.K28Q021.datum266.translatedRoot
  t1 := Elkies28.K28Q021.datum267.translatedRoot
  t2 := Elkies28.K28Q021.datum268.translatedRoot
  exponent := Elkies28.K28Q021.datum266.exponent
  root0 := Elkies28.K28Q021.datum266.root
  root1 := Elkies28.K28Q021.datum267.root
  root2 := Elkies28.K28Q021.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26083, by decide⟩ ⟨26084, by decide⟩ ⟨26085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138002) = [(26083, 2), (26084, 2), (26085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum266 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum267 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum268 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum266 (mem130 Elkies28.K28Q021.datum266 hm0) ⟨26083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum267 (mem130 Elkies28.K28Q021.datum267 hm1) ⟨26084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum268 (mem130 Elkies28.K28Q021.datum268 hm2) ⟨26085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138002

namespace Row138003
local instance : Fact (Nat.Prime 301013) := ⟨Elkies28.K28Q021.datum269.prime⟩
noncomputable def split : SplitData 301013 where
  t0 := Elkies28.K28Q021.datum269.translatedRoot
  t1 := Elkies28.K28Q021.datum270.translatedRoot
  t2 := Elkies28.K28Q021.datum271.translatedRoot
  exponent := Elkies28.K28Q021.datum269.exponent
  root0 := Elkies28.K28Q021.datum269.root
  root1 := Elkies28.K28Q021.datum270.root
  root2 := Elkies28.K28Q021.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26086, by decide⟩ ⟨26087, by decide⟩ ⟨26088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138003) = [(26086, 2), (26087, 2), (26088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum269 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum270 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum271 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum269 (mem130 Elkies28.K28Q021.datum269 hm0) ⟨26086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum270 (mem130 Elkies28.K28Q021.datum270 hm1) ⟨26087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum271 (mem130 Elkies28.K28Q021.datum271 hm2) ⟨26088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138003

namespace Row138004
local instance : Fact (Nat.Prime 301141) := ⟨Elkies28.K28Q021.datum277.prime⟩
noncomputable def split : SplitData 301141 where
  t0 := Elkies28.K28Q021.datum277.translatedRoot
  t1 := Elkies28.K28Q021.datum278.translatedRoot
  t2 := Elkies28.K28Q021.datum279.translatedRoot
  exponent := Elkies28.K28Q021.datum277.exponent
  root0 := Elkies28.K28Q021.datum277.root
  root1 := Elkies28.K28Q021.datum278.root
  root2 := Elkies28.K28Q021.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26094, by decide⟩ ⟨26095, by decide⟩ ⟨26096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138004) = [(26094, 2), (26095, 2), (26096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum277 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum278 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum279 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum277 (mem130 Elkies28.K28Q021.datum277 hm0) ⟨26094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum278 (mem130 Elkies28.K28Q021.datum278 hm1) ⟨26095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum279 (mem130 Elkies28.K28Q021.datum279 hm2) ⟨26096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138004

namespace Row138005
local instance : Fact (Nat.Prime 301153) := ⟨Elkies28.K28Q021.datum280.prime⟩
noncomputable def split : SplitData 301153 where
  t0 := Elkies28.K28Q021.datum280.translatedRoot
  t1 := Elkies28.K28Q021.datum281.translatedRoot
  t2 := Elkies28.K28Q021.datum282.translatedRoot
  exponent := Elkies28.K28Q021.datum280.exponent
  root0 := Elkies28.K28Q021.datum280.root
  root1 := Elkies28.K28Q021.datum281.root
  root2 := Elkies28.K28Q021.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26097, by decide⟩ ⟨26098, by decide⟩ ⟨26099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138005) = [(26097, 2), (26098, 2), (26099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum280 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum281 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum282 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum280 (mem130 Elkies28.K28Q021.datum280 hm0) ⟨26097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum281 (mem130 Elkies28.K28Q021.datum281 hm1) ⟨26098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum282 (mem130 Elkies28.K28Q021.datum282 hm2) ⟨26099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138005

namespace Row138006
local instance : Fact (Nat.Prime 301159) := ⟨Elkies28.K28Q021.datum283.prime⟩
noncomputable def split : SplitData 301159 where
  t0 := Elkies28.K28Q021.datum283.translatedRoot
  t1 := Elkies28.K28Q021.datum284.translatedRoot
  t2 := Elkies28.K28Q021.datum285.translatedRoot
  exponent := Elkies28.K28Q021.datum283.exponent
  root0 := Elkies28.K28Q021.datum283.root
  root1 := Elkies28.K28Q021.datum284.root
  root2 := Elkies28.K28Q021.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26100, by decide⟩ ⟨26101, by decide⟩ ⟨26102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138006) = [(26100, 2), (26101, 2), (26102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum283 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum284 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum285 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum283 (mem130 Elkies28.K28Q021.datum283 hm0) ⟨26100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum284 (mem130 Elkies28.K28Q021.datum284 hm1) ⟨26101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum285 (mem130 Elkies28.K28Q021.datum285 hm2) ⟨26102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138006

namespace Row138007
local instance : Fact (Nat.Prime 301267) := ⟨Elkies28.K28Q021.datum292.prime⟩
noncomputable def split : SplitData 301267 where
  t0 := Elkies28.K28Q021.datum292.translatedRoot
  t1 := Elkies28.K28Q021.datum293.translatedRoot
  t2 := Elkies28.K28Q021.datum294.translatedRoot
  exponent := Elkies28.K28Q021.datum292.exponent
  root0 := Elkies28.K28Q021.datum292.root
  root1 := Elkies28.K28Q021.datum293.root
  root2 := Elkies28.K28Q021.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26109, by decide⟩ ⟨26110, by decide⟩ ⟨26111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138007) = [(26109, 2), (26110, 2), (26111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum292 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum293 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum294 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum292 (mem130 Elkies28.K28Q021.datum292 hm0) ⟨26109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum293 (mem130 Elkies28.K28Q021.datum293 hm1) ⟨26110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum294 (mem130 Elkies28.K28Q021.datum294 hm2) ⟨26111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138007

namespace Row138008
local instance : Fact (Nat.Prime 301319) := ⟨Elkies28.K28Q021.datum295.prime⟩
noncomputable def split : SplitData 301319 where
  t0 := Elkies28.K28Q021.datum295.translatedRoot
  t1 := Elkies28.K28Q021.datum296.translatedRoot
  t2 := Elkies28.K28Q021.datum297.translatedRoot
  exponent := Elkies28.K28Q021.datum295.exponent
  root0 := Elkies28.K28Q021.datum295.root
  root1 := Elkies28.K28Q021.datum296.root
  root2 := Elkies28.K28Q021.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26112, by decide⟩ ⟨26113, by decide⟩ ⟨26114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138008) = [(26112, 2), (26113, 2), (26114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum295 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum296 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum297 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum295 (mem130 Elkies28.K28Q021.datum295 hm0) ⟨26112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum296 (mem130 Elkies28.K28Q021.datum296 hm1) ⟨26113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum297 (mem130 Elkies28.K28Q021.datum297 hm2) ⟨26114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138008

namespace Row138009
local instance : Fact (Nat.Prime 301361) := ⟨Elkies28.K28Q021.datum300.prime⟩
noncomputable def split : SplitData 301361 where
  t0 := Elkies28.K28Q021.datum300.translatedRoot
  t1 := Elkies28.K28Q021.datum301.translatedRoot
  t2 := Elkies28.K28Q021.datum302.translatedRoot
  exponent := Elkies28.K28Q021.datum300.exponent
  root0 := Elkies28.K28Q021.datum300.root
  root1 := Elkies28.K28Q021.datum301.root
  root2 := Elkies28.K28Q021.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26117, by decide⟩ ⟨26118, by decide⟩ ⟨26119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138009) = [(26117, 2), (26118, 2), (26119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum300 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum301 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum302 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum300 (mem130 Elkies28.K28Q021.datum300 hm0) ⟨26117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum301 (mem130 Elkies28.K28Q021.datum301 hm1) ⟨26118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum302 (mem130 Elkies28.K28Q021.datum302 hm2) ⟨26119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138009

namespace Row138010
local instance : Fact (Nat.Prime 301423) := ⟨Elkies28.K28Q021.datum305.prime⟩
noncomputable def split : SplitData 301423 where
  t0 := Elkies28.K28Q021.datum305.translatedRoot
  t1 := Elkies28.K28Q021.datum306.translatedRoot
  t2 := Elkies28.K28Q021.datum307.translatedRoot
  exponent := Elkies28.K28Q021.datum305.exponent
  root0 := Elkies28.K28Q021.datum305.root
  root1 := Elkies28.K28Q021.datum306.root
  root2 := Elkies28.K28Q021.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26122, by decide⟩ ⟨26123, by decide⟩ ⟨26124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138010) = [(26122, 2), (26123, 2), (26124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum305 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum306 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum307 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum305 (mem130 Elkies28.K28Q021.datum305 hm0) ⟨26122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum306 (mem130 Elkies28.K28Q021.datum306 hm1) ⟨26123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum307 (mem130 Elkies28.K28Q021.datum307 hm2) ⟨26124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138010

namespace Row138011
local instance : Fact (Nat.Prime 301577) := ⟨Elkies28.K28Q021.datum313.prime⟩
noncomputable def split : SplitData 301577 where
  t0 := Elkies28.K28Q021.datum313.translatedRoot
  t1 := Elkies28.K28Q021.datum314.translatedRoot
  t2 := Elkies28.K28Q021.datum315.translatedRoot
  exponent := Elkies28.K28Q021.datum313.exponent
  root0 := Elkies28.K28Q021.datum313.root
  root1 := Elkies28.K28Q021.datum314.root
  root2 := Elkies28.K28Q021.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26130, by decide⟩ ⟨26131, by decide⟩ ⟨26132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138011) = [(26130, 2), (26131, 2), (26132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum313 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum314 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum315 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum313 (mem130 Elkies28.K28Q021.datum313 hm0) ⟨26130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum314 (mem130 Elkies28.K28Q021.datum314 hm1) ⟨26131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum315 (mem130 Elkies28.K28Q021.datum315 hm2) ⟨26132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138011

namespace Row138012
local instance : Fact (Nat.Prime 301753) := ⟨Elkies28.K28Q021.datum329.prime⟩
noncomputable def split : SplitData 301753 where
  t0 := Elkies28.K28Q021.datum329.translatedRoot
  t1 := Elkies28.K28Q021.datum330.translatedRoot
  t2 := Elkies28.K28Q021.datum331.translatedRoot
  exponent := Elkies28.K28Q021.datum329.exponent
  root0 := Elkies28.K28Q021.datum329.root
  root1 := Elkies28.K28Q021.datum330.root
  root2 := Elkies28.K28Q021.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26146, by decide⟩ ⟨26147, by decide⟩ ⟨26148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138012) = [(26146, 2), (26147, 2), (26148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum329 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum330 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum331 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum329 (mem130 Elkies28.K28Q021.datum329 hm0) ⟨26146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum330 (mem130 Elkies28.K28Q021.datum330 hm1) ⟨26147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum331 (mem130 Elkies28.K28Q021.datum331 hm2) ⟨26148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138012

namespace Row138013
local instance : Fact (Nat.Prime 301813) := ⟨Elkies28.K28Q021.datum334.prime⟩
noncomputable def split : SplitData 301813 where
  t0 := Elkies28.K28Q021.datum334.translatedRoot
  t1 := Elkies28.K28Q021.datum335.translatedRoot
  t2 := Elkies28.K28Q021.datum336.translatedRoot
  exponent := Elkies28.K28Q021.datum334.exponent
  root0 := Elkies28.K28Q021.datum334.root
  root1 := Elkies28.K28Q021.datum335.root
  root2 := Elkies28.K28Q021.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26151, by decide⟩ ⟨26152, by decide⟩ ⟨26153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138013) = [(26151, 2), (26152, 2), (26153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum334 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum335 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum336 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum334 (mem130 Elkies28.K28Q021.datum334 hm0) ⟨26151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum335 (mem130 Elkies28.K28Q021.datum335 hm1) ⟨26152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum336 (mem130 Elkies28.K28Q021.datum336 hm2) ⟨26153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138013

namespace Row138014
local instance : Fact (Nat.Prime 301843) := ⟨Elkies28.K28Q021.datum338.prime⟩
noncomputable def split : SplitData 301843 where
  t0 := Elkies28.K28Q021.datum338.translatedRoot
  t1 := Elkies28.K28Q021.datum339.translatedRoot
  t2 := Elkies28.K28Q021.datum340.translatedRoot
  exponent := Elkies28.K28Q021.datum338.exponent
  root0 := Elkies28.K28Q021.datum338.root
  root1 := Elkies28.K28Q021.datum339.root
  root2 := Elkies28.K28Q021.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26155, by decide⟩ ⟨26156, by decide⟩ ⟨26157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138014) = [(26155, 2), (26156, 2), (26157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum338 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum339 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum340 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum338 (mem130 Elkies28.K28Q021.datum338 hm0) ⟨26155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum339 (mem130 Elkies28.K28Q021.datum339 hm1) ⟨26156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum340 (mem130 Elkies28.K28Q021.datum340 hm2) ⟨26157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138014

namespace Row138015
local instance : Fact (Nat.Prime 301877) := ⟨Elkies28.K28Q021.datum341.prime⟩
noncomputable def split : SplitData 301877 where
  t0 := Elkies28.K28Q021.datum341.translatedRoot
  t1 := Elkies28.K28Q021.datum342.translatedRoot
  t2 := Elkies28.K28Q021.datum343.translatedRoot
  exponent := Elkies28.K28Q021.datum341.exponent
  root0 := Elkies28.K28Q021.datum341.root
  root1 := Elkies28.K28Q021.datum342.root
  root2 := Elkies28.K28Q021.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26158, by decide⟩ ⟨26159, by decide⟩ ⟨26160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138015) = [(26158, 2), (26159, 2), (26160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum341 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum342 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum343 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum341 (mem130 Elkies28.K28Q021.datum341 hm0) ⟨26158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum342 (mem130 Elkies28.K28Q021.datum342 hm1) ⟨26159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum343 (mem130 Elkies28.K28Q021.datum343 hm2) ⟨26160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138015

namespace Row138016
local instance : Fact (Nat.Prime 301907) := ⟨Elkies28.K28Q021.datum344.prime⟩
noncomputable def split : SplitData 301907 where
  t0 := Elkies28.K28Q021.datum344.translatedRoot
  t1 := Elkies28.K28Q021.datum345.translatedRoot
  t2 := Elkies28.K28Q021.datum346.translatedRoot
  exponent := Elkies28.K28Q021.datum344.exponent
  root0 := Elkies28.K28Q021.datum344.root
  root1 := Elkies28.K28Q021.datum345.root
  root2 := Elkies28.K28Q021.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26161, by decide⟩ ⟨26162, by decide⟩ ⟨26163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138016) = [(26161, 2), (26162, 2), (26163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum344 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum345 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum346 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum344 (mem130 Elkies28.K28Q021.datum344 hm0) ⟨26161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum345 (mem130 Elkies28.K28Q021.datum345 hm1) ⟨26162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum346 (mem130 Elkies28.K28Q021.datum346 hm2) ⟨26163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138016

namespace Row138017
local instance : Fact (Nat.Prime 301949) := ⟨Elkies28.K28Q021.datum350.prime⟩
noncomputable def split : SplitData 301949 where
  t0 := Elkies28.K28Q021.datum350.translatedRoot
  t1 := Elkies28.K28Q021.datum351.translatedRoot
  t2 := Elkies28.K28Q021.datum352.translatedRoot
  exponent := Elkies28.K28Q021.datum350.exponent
  root0 := Elkies28.K28Q021.datum350.root
  root1 := Elkies28.K28Q021.datum351.root
  root2 := Elkies28.K28Q021.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26167, by decide⟩ ⟨26168, by decide⟩ ⟨26169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138017) = [(26167, 2), (26168, 2), (26169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum350 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum351 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum352 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum350 (mem130 Elkies28.K28Q021.datum350 hm0) ⟨26167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum351 (mem130 Elkies28.K28Q021.datum351 hm1) ⟨26168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum352 (mem130 Elkies28.K28Q021.datum352 hm2) ⟨26169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138017

namespace Row138018
local instance : Fact (Nat.Prime 301993) := ⟨Elkies28.K28Q021.datum354.prime⟩
noncomputable def split : SplitData 301993 where
  t0 := Elkies28.K28Q021.datum354.translatedRoot
  t1 := Elkies28.K28Q021.datum355.translatedRoot
  t2 := Elkies28.K28Q021.datum356.translatedRoot
  exponent := Elkies28.K28Q021.datum354.exponent
  root0 := Elkies28.K28Q021.datum354.root
  root1 := Elkies28.K28Q021.datum355.root
  root2 := Elkies28.K28Q021.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26171, by decide⟩ ⟨26172, by decide⟩ ⟨26173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138018) = [(26171, 2), (26172, 2), (26173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum354 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum355 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum356 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum354 (mem130 Elkies28.K28Q021.datum354 hm0) ⟨26171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum355 (mem130 Elkies28.K28Q021.datum355 hm1) ⟨26172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum356 (mem130 Elkies28.K28Q021.datum356 hm2) ⟨26173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138018

namespace Row138019
local instance : Fact (Nat.Prime 302261) := ⟨Elkies28.K28Q021.datum368.prime⟩
noncomputable def split : SplitData 302261 where
  t0 := Elkies28.K28Q021.datum368.translatedRoot
  t1 := Elkies28.K28Q021.datum369.translatedRoot
  t2 := Elkies28.K28Q021.datum370.translatedRoot
  exponent := Elkies28.K28Q021.datum368.exponent
  root0 := Elkies28.K28Q021.datum368.root
  root1 := Elkies28.K28Q021.datum369.root
  root2 := Elkies28.K28Q021.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26185, by decide⟩ ⟨26186, by decide⟩ ⟨26187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138019) = [(26185, 2), (26186, 2), (26187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum368 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum369 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum370 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum368 (mem130 Elkies28.K28Q021.datum368 hm0) ⟨26185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum369 (mem130 Elkies28.K28Q021.datum369 hm1) ⟨26186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum370 (mem130 Elkies28.K28Q021.datum370 hm2) ⟨26187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138019

namespace Row138020
local instance : Fact (Nat.Prime 302297) := ⟨Elkies28.K28Q021.datum371.prime⟩
noncomputable def split : SplitData 302297 where
  t0 := Elkies28.K28Q021.datum371.translatedRoot
  t1 := Elkies28.K28Q021.datum372.translatedRoot
  t2 := Elkies28.K28Q021.datum373.translatedRoot
  exponent := Elkies28.K28Q021.datum371.exponent
  root0 := Elkies28.K28Q021.datum371.root
  root1 := Elkies28.K28Q021.datum372.root
  root2 := Elkies28.K28Q021.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26188, by decide⟩ ⟨26189, by decide⟩ ⟨26190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138020) = [(26188, 2), (26189, 2), (26190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum371 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum372 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum373 ∈ Elkies28.K28C130.rawData := by simp [Elkies28.K28C130.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum371 (mem130 Elkies28.K28Q021.datum371 hm0) ⟨26188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum372 (mem130 Elkies28.K28Q021.datum372 hm1) ⟨26189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum373 (mem130 Elkies28.K28Q021.datum373 hm2) ⟨26190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138020

namespace Row138021
local instance : Fact (Nat.Prime 302587) := ⟨Elkies28.K28Q021.datum386.prime⟩
noncomputable def split : SplitData 302587 where
  t0 := Elkies28.K28Q021.datum386.translatedRoot
  t1 := Elkies28.K28Q021.datum387.translatedRoot
  t2 := Elkies28.K28Q021.datum388.translatedRoot
  exponent := Elkies28.K28Q021.datum386.exponent
  root0 := Elkies28.K28Q021.datum386.root
  root1 := Elkies28.K28Q021.datum387.root
  root2 := Elkies28.K28Q021.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26203, by decide⟩ ⟨26204, by decide⟩ ⟨26205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138021) = [(26203, 2), (26204, 2), (26205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum386 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum387 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum388 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum386 (mem131 Elkies28.K28Q021.datum386 hm0) ⟨26203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum387 (mem131 Elkies28.K28Q021.datum387 hm1) ⟨26204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q021.datum388 (mem131 Elkies28.K28Q021.datum388 hm2) ⟨26205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138021

namespace Row138022
local instance : Fact (Nat.Prime 302837) := ⟨Elkies28.K28Q021.datum399.prime⟩
noncomputable def split : SplitData 302837 where
  t0 := Elkies28.K28Q021.datum399.translatedRoot
  t1 := Elkies28.K28Q022.datum000.translatedRoot
  t2 := Elkies28.K28Q022.datum001.translatedRoot
  exponent := Elkies28.K28Q021.datum399.exponent
  root0 := Elkies28.K28Q021.datum399.root
  root1 := Elkies28.K28Q022.datum000.root
  root2 := Elkies28.K28Q022.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26216, by decide⟩ ⟨26217, by decide⟩ ⟨26218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138022) = [(26216, 2), (26217, 2), (26218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q021.datum399 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum000 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum001 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q021.datum399 (mem131 Elkies28.K28Q021.datum399 hm0) ⟨26216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum000 (mem131 Elkies28.K28Q022.datum000 hm1) ⟨26217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum001 (mem131 Elkies28.K28Q022.datum001 hm2) ⟨26218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138022

namespace Row138023
local instance : Fact (Nat.Prime 302843) := ⟨Elkies28.K28Q022.datum002.prime⟩
noncomputable def split : SplitData 302843 where
  t0 := Elkies28.K28Q022.datum002.translatedRoot
  t1 := Elkies28.K28Q022.datum003.translatedRoot
  t2 := Elkies28.K28Q022.datum004.translatedRoot
  exponent := Elkies28.K28Q022.datum002.exponent
  root0 := Elkies28.K28Q022.datum002.root
  root1 := Elkies28.K28Q022.datum003.root
  root2 := Elkies28.K28Q022.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26219, by decide⟩ ⟨26220, by decide⟩ ⟨26221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138023) = [(26219, 2), (26220, 2), (26221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum002 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum003 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum004 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum002 (mem131 Elkies28.K28Q022.datum002 hm0) ⟨26219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum003 (mem131 Elkies28.K28Q022.datum003 hm1) ⟨26220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum004 (mem131 Elkies28.K28Q022.datum004 hm2) ⟨26221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138023

namespace Row138024
local instance : Fact (Nat.Prime 302977) := ⟨Elkies28.K28Q022.datum012.prime⟩
noncomputable def split : SplitData 302977 where
  t0 := Elkies28.K28Q022.datum012.translatedRoot
  t1 := Elkies28.K28Q022.datum013.translatedRoot
  t2 := Elkies28.K28Q022.datum014.translatedRoot
  exponent := Elkies28.K28Q022.datum012.exponent
  root0 := Elkies28.K28Q022.datum012.root
  root1 := Elkies28.K28Q022.datum013.root
  root2 := Elkies28.K28Q022.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26229, by decide⟩ ⟨26230, by decide⟩ ⟨26231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138024) = [(26229, 2), (26230, 2), (26231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum012 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum013 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum014 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum012 (mem131 Elkies28.K28Q022.datum012 hm0) ⟨26229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum013 (mem131 Elkies28.K28Q022.datum013 hm1) ⟨26230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum014 (mem131 Elkies28.K28Q022.datum014 hm2) ⟨26231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138024

namespace Row138025
local instance : Fact (Nat.Prime 302989) := ⟨Elkies28.K28Q022.datum016.prime⟩
noncomputable def split : SplitData 302989 where
  t0 := Elkies28.K28Q022.datum016.translatedRoot
  t1 := Elkies28.K28Q022.datum017.translatedRoot
  t2 := Elkies28.K28Q022.datum018.translatedRoot
  exponent := Elkies28.K28Q022.datum016.exponent
  root0 := Elkies28.K28Q022.datum016.root
  root1 := Elkies28.K28Q022.datum017.root
  root2 := Elkies28.K28Q022.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26233, by decide⟩ ⟨26234, by decide⟩ ⟨26235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138025) = [(26233, 2), (26234, 2), (26235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum016 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum017 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum018 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum016 (mem131 Elkies28.K28Q022.datum016 hm0) ⟨26233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum017 (mem131 Elkies28.K28Q022.datum017 hm1) ⟨26234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum018 (mem131 Elkies28.K28Q022.datum018 hm2) ⟨26235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138025

namespace Row138026
local instance : Fact (Nat.Prime 303011) := ⟨Elkies28.K28Q022.datum021.prime⟩
noncomputable def split : SplitData 303011 where
  t0 := Elkies28.K28Q022.datum021.translatedRoot
  t1 := Elkies28.K28Q022.datum022.translatedRoot
  t2 := Elkies28.K28Q022.datum023.translatedRoot
  exponent := Elkies28.K28Q022.datum021.exponent
  root0 := Elkies28.K28Q022.datum021.root
  root1 := Elkies28.K28Q022.datum022.root
  root2 := Elkies28.K28Q022.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26238, by decide⟩ ⟨26239, by decide⟩ ⟨26240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138026) = [(26238, 2), (26239, 2), (26240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum021 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum022 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum023 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum021 (mem131 Elkies28.K28Q022.datum021 hm0) ⟨26238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum022 (mem131 Elkies28.K28Q022.datum022 hm1) ⟨26239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum023 (mem131 Elkies28.K28Q022.datum023 hm2) ⟨26240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138026

namespace Row138027
local instance : Fact (Nat.Prime 303029) := ⟨Elkies28.K28Q022.datum024.prime⟩
noncomputable def split : SplitData 303029 where
  t0 := Elkies28.K28Q022.datum024.translatedRoot
  t1 := Elkies28.K28Q022.datum025.translatedRoot
  t2 := Elkies28.K28Q022.datum026.translatedRoot
  exponent := Elkies28.K28Q022.datum024.exponent
  root0 := Elkies28.K28Q022.datum024.root
  root1 := Elkies28.K28Q022.datum025.root
  root2 := Elkies28.K28Q022.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26241, by decide⟩ ⟨26242, by decide⟩ ⟨26243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138027) = [(26241, 2), (26242, 2), (26243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum024 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum025 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum026 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum024 (mem131 Elkies28.K28Q022.datum024 hm0) ⟨26241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum025 (mem131 Elkies28.K28Q022.datum025 hm1) ⟨26242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum026 (mem131 Elkies28.K28Q022.datum026 hm2) ⟨26243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138027

namespace Row138028
local instance : Fact (Nat.Prime 303371) := ⟨Elkies28.K28Q022.datum039.prime⟩
noncomputable def split : SplitData 303371 where
  t0 := Elkies28.K28Q022.datum039.translatedRoot
  t1 := Elkies28.K28Q022.datum040.translatedRoot
  t2 := Elkies28.K28Q022.datum041.translatedRoot
  exponent := Elkies28.K28Q022.datum039.exponent
  root0 := Elkies28.K28Q022.datum039.root
  root1 := Elkies28.K28Q022.datum040.root
  root2 := Elkies28.K28Q022.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26256, by decide⟩ ⟨26257, by decide⟩ ⟨26258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138028) = [(26256, 2), (26257, 2), (26258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum039 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum040 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum041 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum039 (mem131 Elkies28.K28Q022.datum039 hm0) ⟨26256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum040 (mem131 Elkies28.K28Q022.datum040 hm1) ⟨26257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum041 (mem131 Elkies28.K28Q022.datum041 hm2) ⟨26258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138028

namespace Row138029
local instance : Fact (Nat.Prime 303389) := ⟨Elkies28.K28Q022.datum044.prime⟩
noncomputable def split : SplitData 303389 where
  t0 := Elkies28.K28Q022.datum044.translatedRoot
  t1 := Elkies28.K28Q022.datum045.translatedRoot
  t2 := Elkies28.K28Q022.datum046.translatedRoot
  exponent := Elkies28.K28Q022.datum044.exponent
  root0 := Elkies28.K28Q022.datum044.root
  root1 := Elkies28.K28Q022.datum045.root
  root2 := Elkies28.K28Q022.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26261, by decide⟩ ⟨26262, by decide⟩ ⟨26263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138029) = [(26261, 2), (26262, 2), (26263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum044 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum045 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum046 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum044 (mem131 Elkies28.K28Q022.datum044 hm0) ⟨26261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum045 (mem131 Elkies28.K28Q022.datum045 hm1) ⟨26262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum046 (mem131 Elkies28.K28Q022.datum046 hm2) ⟨26263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138029

namespace Row138030
local instance : Fact (Nat.Prime 303431) := ⟨Elkies28.K28Q022.datum049.prime⟩
noncomputable def split : SplitData 303431 where
  t0 := Elkies28.K28Q022.datum049.translatedRoot
  t1 := Elkies28.K28Q022.datum050.translatedRoot
  t2 := Elkies28.K28Q022.datum051.translatedRoot
  exponent := Elkies28.K28Q022.datum049.exponent
  root0 := Elkies28.K28Q022.datum049.root
  root1 := Elkies28.K28Q022.datum050.root
  root2 := Elkies28.K28Q022.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26266, by decide⟩ ⟨26267, by decide⟩ ⟨26268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138030) = [(26266, 2), (26267, 2), (26268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum049 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum050 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum051 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum049 (mem131 Elkies28.K28Q022.datum049 hm0) ⟨26266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum050 (mem131 Elkies28.K28Q022.datum050 hm1) ⟨26267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum051 (mem131 Elkies28.K28Q022.datum051 hm2) ⟨26268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138030

namespace Row138031
local instance : Fact (Nat.Prime 303473) := ⟨Elkies28.K28Q022.datum054.prime⟩
noncomputable def split : SplitData 303473 where
  t0 := Elkies28.K28Q022.datum054.translatedRoot
  t1 := Elkies28.K28Q022.datum055.translatedRoot
  t2 := Elkies28.K28Q022.datum056.translatedRoot
  exponent := Elkies28.K28Q022.datum054.exponent
  root0 := Elkies28.K28Q022.datum054.root
  root1 := Elkies28.K28Q022.datum055.root
  root2 := Elkies28.K28Q022.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26271, by decide⟩ ⟨26272, by decide⟩ ⟨26273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138031) = [(26271, 2), (26272, 2), (26273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum054 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum055 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum056 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum054 (mem131 Elkies28.K28Q022.datum054 hm0) ⟨26271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum055 (mem131 Elkies28.K28Q022.datum055 hm1) ⟨26272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum056 (mem131 Elkies28.K28Q022.datum056 hm2) ⟨26273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138031

namespace Row138032
local instance : Fact (Nat.Prime 303553) := ⟨Elkies28.K28Q022.datum063.prime⟩
noncomputable def split : SplitData 303553 where
  t0 := Elkies28.K28Q022.datum063.translatedRoot
  t1 := Elkies28.K28Q022.datum064.translatedRoot
  t2 := Elkies28.K28Q022.datum065.translatedRoot
  exponent := Elkies28.K28Q022.datum063.exponent
  root0 := Elkies28.K28Q022.datum063.root
  root1 := Elkies28.K28Q022.datum064.root
  root2 := Elkies28.K28Q022.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26280, by decide⟩ ⟨26281, by decide⟩ ⟨26282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138032) = [(26280, 2), (26281, 2), (26282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum063 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum064 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum065 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum063 (mem131 Elkies28.K28Q022.datum063 hm0) ⟨26280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum064 (mem131 Elkies28.K28Q022.datum064 hm1) ⟨26281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum065 (mem131 Elkies28.K28Q022.datum065 hm2) ⟨26282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138032

namespace Row138033
local instance : Fact (Nat.Prime 303587) := ⟨Elkies28.K28Q022.datum067.prime⟩
noncomputable def split : SplitData 303587 where
  t0 := Elkies28.K28Q022.datum067.translatedRoot
  t1 := Elkies28.K28Q022.datum068.translatedRoot
  t2 := Elkies28.K28Q022.datum069.translatedRoot
  exponent := Elkies28.K28Q022.datum067.exponent
  root0 := Elkies28.K28Q022.datum067.root
  root1 := Elkies28.K28Q022.datum068.root
  root2 := Elkies28.K28Q022.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26284, by decide⟩ ⟨26285, by decide⟩ ⟨26286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138033) = [(26284, 2), (26285, 2), (26286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum067 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum068 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum069 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum067 (mem131 Elkies28.K28Q022.datum067 hm0) ⟨26284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum068 (mem131 Elkies28.K28Q022.datum068 hm1) ⟨26285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum069 (mem131 Elkies28.K28Q022.datum069 hm2) ⟨26286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138033

namespace Row138034
local instance : Fact (Nat.Prime 303593) := ⟨Elkies28.K28Q022.datum070.prime⟩
noncomputable def split : SplitData 303593 where
  t0 := Elkies28.K28Q022.datum070.translatedRoot
  t1 := Elkies28.K28Q022.datum071.translatedRoot
  t2 := Elkies28.K28Q022.datum072.translatedRoot
  exponent := Elkies28.K28Q022.datum070.exponent
  root0 := Elkies28.K28Q022.datum070.root
  root1 := Elkies28.K28Q022.datum071.root
  root2 := Elkies28.K28Q022.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26287, by decide⟩ ⟨26288, by decide⟩ ⟨26289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138034) = [(26287, 2), (26288, 2), (26289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum070 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum071 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum072 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum070 (mem131 Elkies28.K28Q022.datum070 hm0) ⟨26287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum071 (mem131 Elkies28.K28Q022.datum071 hm1) ⟨26288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum072 (mem131 Elkies28.K28Q022.datum072 hm2) ⟨26289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138034

namespace Row138035
local instance : Fact (Nat.Prime 303727) := ⟨Elkies28.K28Q022.datum079.prime⟩
noncomputable def split : SplitData 303727 where
  t0 := Elkies28.K28Q022.datum079.translatedRoot
  t1 := Elkies28.K28Q022.datum080.translatedRoot
  t2 := Elkies28.K28Q022.datum081.translatedRoot
  exponent := Elkies28.K28Q022.datum079.exponent
  root0 := Elkies28.K28Q022.datum079.root
  root1 := Elkies28.K28Q022.datum080.root
  root2 := Elkies28.K28Q022.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26296, by decide⟩ ⟨26297, by decide⟩ ⟨26298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138035) = [(26296, 2), (26297, 2), (26298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum079 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum080 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum081 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum079 (mem131 Elkies28.K28Q022.datum079 hm0) ⟨26296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum080 (mem131 Elkies28.K28Q022.datum080 hm1) ⟨26297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum081 (mem131 Elkies28.K28Q022.datum081 hm2) ⟨26298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138035

namespace Row138036
local instance : Fact (Nat.Prime 303859) := ⟨Elkies28.K28Q022.datum085.prime⟩
noncomputable def split : SplitData 303859 where
  t0 := Elkies28.K28Q022.datum085.translatedRoot
  t1 := Elkies28.K28Q022.datum086.translatedRoot
  t2 := Elkies28.K28Q022.datum087.translatedRoot
  exponent := Elkies28.K28Q022.datum085.exponent
  root0 := Elkies28.K28Q022.datum085.root
  root1 := Elkies28.K28Q022.datum086.root
  root2 := Elkies28.K28Q022.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26302, by decide⟩ ⟨26303, by decide⟩ ⟨26304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138036) = [(26302, 2), (26303, 2), (26304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum085 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum086 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum087 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum085 (mem131 Elkies28.K28Q022.datum085 hm0) ⟨26302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum086 (mem131 Elkies28.K28Q022.datum086 hm1) ⟨26303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum087 (mem131 Elkies28.K28Q022.datum087 hm2) ⟨26304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138036

namespace Row138037
local instance : Fact (Nat.Prime 303959) := ⟨Elkies28.K28Q022.datum091.prime⟩
noncomputable def split : SplitData 303959 where
  t0 := Elkies28.K28Q022.datum091.translatedRoot
  t1 := Elkies28.K28Q022.datum092.translatedRoot
  t2 := Elkies28.K28Q022.datum093.translatedRoot
  exponent := Elkies28.K28Q022.datum091.exponent
  root0 := Elkies28.K28Q022.datum091.root
  root1 := Elkies28.K28Q022.datum092.root
  root2 := Elkies28.K28Q022.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26308, by decide⟩ ⟨26309, by decide⟩ ⟨26310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138037) = [(26308, 2), (26309, 2), (26310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum091 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum092 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum093 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum091 (mem131 Elkies28.K28Q022.datum091 hm0) ⟨26308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum092 (mem131 Elkies28.K28Q022.datum092 hm1) ⟨26309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum093 (mem131 Elkies28.K28Q022.datum093 hm2) ⟨26310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138037

namespace Row138038
local instance : Fact (Nat.Prime 304021) := ⟨Elkies28.K28Q022.datum098.prime⟩
noncomputable def split : SplitData 304021 where
  t0 := Elkies28.K28Q022.datum098.translatedRoot
  t1 := Elkies28.K28Q022.datum099.translatedRoot
  t2 := Elkies28.K28Q022.datum100.translatedRoot
  exponent := Elkies28.K28Q022.datum098.exponent
  root0 := Elkies28.K28Q022.datum098.root
  root1 := Elkies28.K28Q022.datum099.root
  root2 := Elkies28.K28Q022.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26315, by decide⟩ ⟨26316, by decide⟩ ⟨26317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138038) = [(26315, 2), (26316, 2), (26317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum098 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum099 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum100 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum098 (mem131 Elkies28.K28Q022.datum098 hm0) ⟨26315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum099 (mem131 Elkies28.K28Q022.datum099 hm1) ⟨26316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum100 (mem131 Elkies28.K28Q022.datum100 hm2) ⟨26317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138038

namespace Row138039
local instance : Fact (Nat.Prime 304049) := ⟨Elkies28.K28Q022.datum103.prime⟩
noncomputable def split : SplitData 304049 where
  t0 := Elkies28.K28Q022.datum103.translatedRoot
  t1 := Elkies28.K28Q022.datum104.translatedRoot
  t2 := Elkies28.K28Q022.datum105.translatedRoot
  exponent := Elkies28.K28Q022.datum103.exponent
  root0 := Elkies28.K28Q022.datum103.root
  root1 := Elkies28.K28Q022.datum104.root
  root2 := Elkies28.K28Q022.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26320, by decide⟩ ⟨26321, by decide⟩ ⟨26322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138039) = [(26320, 2), (26321, 2), (26322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum103 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum104 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum105 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum103 (mem131 Elkies28.K28Q022.datum103 hm0) ⟨26320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum104 (mem131 Elkies28.K28Q022.datum104 hm1) ⟨26321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum105 (mem131 Elkies28.K28Q022.datum105 hm2) ⟨26322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138039

namespace Row138040
local instance : Fact (Nat.Prime 304081) := ⟨Elkies28.K28Q022.datum107.prime⟩
noncomputable def split : SplitData 304081 where
  t0 := Elkies28.K28Q022.datum107.translatedRoot
  t1 := Elkies28.K28Q022.datum108.translatedRoot
  t2 := Elkies28.K28Q022.datum109.translatedRoot
  exponent := Elkies28.K28Q022.datum107.exponent
  root0 := Elkies28.K28Q022.datum107.root
  root1 := Elkies28.K28Q022.datum108.root
  root2 := Elkies28.K28Q022.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26324, by decide⟩ ⟨26325, by decide⟩ ⟨26326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138040) = [(26324, 2), (26325, 2), (26326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum107 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum108 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum109 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum107 (mem131 Elkies28.K28Q022.datum107 hm0) ⟨26324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum108 (mem131 Elkies28.K28Q022.datum108 hm1) ⟨26325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum109 (mem131 Elkies28.K28Q022.datum109 hm2) ⟨26326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138040

namespace Row138041
local instance : Fact (Nat.Prime 304331) := ⟨Elkies28.K28Q022.datum123.prime⟩
noncomputable def split : SplitData 304331 where
  t0 := Elkies28.K28Q022.datum123.translatedRoot
  t1 := Elkies28.K28Q022.datum124.translatedRoot
  t2 := Elkies28.K28Q022.datum125.translatedRoot
  exponent := Elkies28.K28Q022.datum123.exponent
  root0 := Elkies28.K28Q022.datum123.root
  root1 := Elkies28.K28Q022.datum124.root
  root2 := Elkies28.K28Q022.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26340, by decide⟩ ⟨26341, by decide⟩ ⟨26342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138041) = [(26340, 2), (26341, 2), (26342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum123 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum124 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum125 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum123 (mem131 Elkies28.K28Q022.datum123 hm0) ⟨26340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum124 (mem131 Elkies28.K28Q022.datum124 hm1) ⟨26341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum125 (mem131 Elkies28.K28Q022.datum125 hm2) ⟨26342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138041

namespace Row138042
local instance : Fact (Nat.Prime 304357) := ⟨Elkies28.K28Q022.datum127.prime⟩
noncomputable def split : SplitData 304357 where
  t0 := Elkies28.K28Q022.datum127.translatedRoot
  t1 := Elkies28.K28Q022.datum128.translatedRoot
  t2 := Elkies28.K28Q022.datum129.translatedRoot
  exponent := Elkies28.K28Q022.datum127.exponent
  root0 := Elkies28.K28Q022.datum127.root
  root1 := Elkies28.K28Q022.datum128.root
  root2 := Elkies28.K28Q022.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26344, by decide⟩ ⟨26345, by decide⟩ ⟨26346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138042) = [(26344, 2), (26345, 2), (26346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum127 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum128 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum129 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum127 (mem131 Elkies28.K28Q022.datum127 hm0) ⟨26344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum128 (mem131 Elkies28.K28Q022.datum128 hm1) ⟨26345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum129 (mem131 Elkies28.K28Q022.datum129 hm2) ⟨26346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138042

namespace Row138043
local instance : Fact (Nat.Prime 304411) := ⟨Elkies28.K28Q022.datum132.prime⟩
noncomputable def split : SplitData 304411 where
  t0 := Elkies28.K28Q022.datum132.translatedRoot
  t1 := Elkies28.K28Q022.datum133.translatedRoot
  t2 := Elkies28.K28Q022.datum134.translatedRoot
  exponent := Elkies28.K28Q022.datum132.exponent
  root0 := Elkies28.K28Q022.datum132.root
  root1 := Elkies28.K28Q022.datum133.root
  root2 := Elkies28.K28Q022.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26349, by decide⟩ ⟨26350, by decide⟩ ⟨26351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138043) = [(26349, 2), (26350, 2), (26351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum132 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum133 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum134 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum132 (mem131 Elkies28.K28Q022.datum132 hm0) ⟨26349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum133 (mem131 Elkies28.K28Q022.datum133 hm1) ⟨26350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum134 (mem131 Elkies28.K28Q022.datum134 hm2) ⟨26351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138043

namespace Row138044
local instance : Fact (Nat.Prime 304429) := ⟨Elkies28.K28Q022.datum136.prime⟩
noncomputable def split : SplitData 304429 where
  t0 := Elkies28.K28Q022.datum136.translatedRoot
  t1 := Elkies28.K28Q022.datum137.translatedRoot
  t2 := Elkies28.K28Q022.datum138.translatedRoot
  exponent := Elkies28.K28Q022.datum136.exponent
  root0 := Elkies28.K28Q022.datum136.root
  root1 := Elkies28.K28Q022.datum137.root
  root2 := Elkies28.K28Q022.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26353, by decide⟩ ⟨26354, by decide⟩ ⟨26355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138044) = [(26353, 2), (26354, 2), (26355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum136 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum137 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum138 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum136 (mem131 Elkies28.K28Q022.datum136 hm0) ⟨26353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum137 (mem131 Elkies28.K28Q022.datum137 hm1) ⟨26354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum138 (mem131 Elkies28.K28Q022.datum138 hm2) ⟨26355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138044

namespace Row138045
local instance : Fact (Nat.Prime 304501) := ⟨Elkies28.K28Q022.datum140.prime⟩
noncomputable def split : SplitData 304501 where
  t0 := Elkies28.K28Q022.datum140.translatedRoot
  t1 := Elkies28.K28Q022.datum141.translatedRoot
  t2 := Elkies28.K28Q022.datum142.translatedRoot
  exponent := Elkies28.K28Q022.datum140.exponent
  root0 := Elkies28.K28Q022.datum140.root
  root1 := Elkies28.K28Q022.datum141.root
  root2 := Elkies28.K28Q022.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26357, by decide⟩ ⟨26358, by decide⟩ ⟨26359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138045) = [(26357, 2), (26358, 2), (26359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum140 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum141 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum142 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum140 (mem131 Elkies28.K28Q022.datum140 hm0) ⟨26357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum141 (mem131 Elkies28.K28Q022.datum141 hm1) ⟨26358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum142 (mem131 Elkies28.K28Q022.datum142 hm2) ⟨26359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138045

namespace Row138046
local instance : Fact (Nat.Prime 304541) := ⟨Elkies28.K28Q022.datum145.prime⟩
noncomputable def split : SplitData 304541 where
  t0 := Elkies28.K28Q022.datum145.translatedRoot
  t1 := Elkies28.K28Q022.datum146.translatedRoot
  t2 := Elkies28.K28Q022.datum147.translatedRoot
  exponent := Elkies28.K28Q022.datum145.exponent
  root0 := Elkies28.K28Q022.datum145.root
  root1 := Elkies28.K28Q022.datum146.root
  root2 := Elkies28.K28Q022.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26362, by decide⟩ ⟨26363, by decide⟩ ⟨26364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138046) = [(26362, 2), (26363, 2), (26364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum145 (mem131 Elkies28.K28Q022.datum145 hm0) ⟨26362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum146 (mem131 Elkies28.K28Q022.datum146 hm1) ⟨26363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum147 (mem131 Elkies28.K28Q022.datum147 hm2) ⟨26364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138046

namespace Row138047
local instance : Fact (Nat.Prime 304651) := ⟨Elkies28.K28Q022.datum152.prime⟩
noncomputable def split : SplitData 304651 where
  t0 := Elkies28.K28Q022.datum152.translatedRoot
  t1 := Elkies28.K28Q022.datum153.translatedRoot
  t2 := Elkies28.K28Q022.datum154.translatedRoot
  exponent := Elkies28.K28Q022.datum152.exponent
  root0 := Elkies28.K28Q022.datum152.root
  root1 := Elkies28.K28Q022.datum153.root
  root2 := Elkies28.K28Q022.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26369, by decide⟩ ⟨26370, by decide⟩ ⟨26371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138047) = [(26369, 2), (26370, 2), (26371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum152 (mem131 Elkies28.K28Q022.datum152 hm0) ⟨26369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum153 (mem131 Elkies28.K28Q022.datum153 hm1) ⟨26370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum154 (mem131 Elkies28.K28Q022.datum154 hm2) ⟨26371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138047

def part000 : List (Fin 149155) := [rowFin 137948, rowFin 137949, rowFin 137950, rowFin 137951, rowFin 137952, rowFin 137953, rowFin 137954, rowFin 137955, rowFin 137956, rowFin 137957]

def part001 : List (Fin 149155) := [rowFin 137958, rowFin 137959, rowFin 137960, rowFin 137961, rowFin 137962, rowFin 137963, rowFin 137964, rowFin 137965, rowFin 137966, rowFin 137967]

def part002 : List (Fin 149155) := [rowFin 137968, rowFin 137969, rowFin 137970, rowFin 137971, rowFin 137972, rowFin 137973, rowFin 137974, rowFin 137975, rowFin 137976, rowFin 137977]

def part003 : List (Fin 149155) := [rowFin 137978, rowFin 137979, rowFin 137980, rowFin 137981, rowFin 137982, rowFin 137983, rowFin 137984, rowFin 137985, rowFin 137986, rowFin 137987]

def part004 : List (Fin 149155) := [rowFin 137988, rowFin 137989, rowFin 137990, rowFin 137991, rowFin 137992, rowFin 137993, rowFin 137994, rowFin 137995, rowFin 137996, rowFin 137997]

def part005 : List (Fin 149155) := [rowFin 137998, rowFin 137999, rowFin 138000, rowFin 138001, rowFin 138002, rowFin 138003, rowFin 138004, rowFin 138005, rowFin 138006, rowFin 138007]

def part006 : List (Fin 149155) := [rowFin 138008, rowFin 138009, rowFin 138010, rowFin 138011, rowFin 138012, rowFin 138013, rowFin 138014, rowFin 138015, rowFin 138016, rowFin 138017]

def part007 : List (Fin 149155) := [rowFin 138018, rowFin 138019, rowFin 138020, rowFin 138021, rowFin 138022, rowFin 138023, rowFin 138024, rowFin 138025, rowFin 138026, rowFin 138027]

def part008 : List (Fin 149155) := [rowFin 138028, rowFin 138029, rowFin 138030, rowFin 138031, rowFin 138032, rowFin 138033, rowFin 138034, rowFin 138035, rowFin 138036, rowFin 138037]

def part009 : List (Fin 149155) := [rowFin 138038, rowFin 138039, rowFin 138040, rowFin 138041, rowFin 138042, rowFin 138043, rowFin 138044, rowFin 138045, rowFin 138046, rowFin 138047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137948.done (And.intro Row137949.done (And.intro Row137950.done (And.intro Row137951.done (And.intro Row137952.done (And.intro Row137953.done (And.intro Row137954.done (And.intro Row137955.done (And.intro Row137956.done (Row137957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137958.done (And.intro Row137959.done (And.intro Row137960.done (And.intro Row137961.done (And.intro Row137962.done (And.intro Row137963.done (And.intro Row137964.done (And.intro Row137965.done (And.intro Row137966.done (Row137967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137968.done (And.intro Row137969.done (And.intro Row137970.done (And.intro Row137971.done (And.intro Row137972.done (And.intro Row137973.done (And.intro Row137974.done (And.intro Row137975.done (And.intro Row137976.done (Row137977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137978.done (And.intro Row137979.done (And.intro Row137980.done (And.intro Row137981.done (And.intro Row137982.done (And.intro Row137983.done (And.intro Row137984.done (And.intro Row137985.done (And.intro Row137986.done (Row137987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137988.done (And.intro Row137989.done (And.intro Row137990.done (And.intro Row137991.done (And.intro Row137992.done (And.intro Row137993.done (And.intro Row137994.done (And.intro Row137995.done (And.intro Row137996.done (Row137997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137998.done (And.intro Row137999.done (And.intro Row138000.done (And.intro Row138001.done (And.intro Row138002.done (And.intro Row138003.done (And.intro Row138004.done (And.intro Row138005.done (And.intro Row138006.done (Row138007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138008.done (And.intro Row138009.done (And.intro Row138010.done (And.intro Row138011.done (And.intro Row138012.done (And.intro Row138013.done (And.intro Row138014.done (And.intro Row138015.done (And.intro Row138016.done (Row138017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138018.done (And.intro Row138019.done (And.intro Row138020.done (And.intro Row138021.done (And.intro Row138022.done (And.intro Row138023.done (And.intro Row138024.done (And.intro Row138025.done (And.intro Row138026.done (Row138027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138028.done (And.intro Row138029.done (And.intro Row138030.done (And.intro Row138031.done (And.intro Row138032.done (And.intro Row138033.done (And.intro Row138034.done (And.intro Row138035.done (And.intro Row138036.done (Row138037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138038.done (And.intro Row138039.done (And.intro Row138040.done (And.intro Row138041.done (And.intro Row138042.done (And.intro Row138043.done (And.intro Row138044.done (And.intro Row138045.done (And.intro Row138046.done (Row138047.done)))))))))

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
end Elkies28.ScalarShards.G044
