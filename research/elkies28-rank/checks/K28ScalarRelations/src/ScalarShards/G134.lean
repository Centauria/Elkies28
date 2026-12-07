import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z032

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G134
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem398 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C398.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem399 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C399.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem400 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C400.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem401 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C401.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row146948
local instance : Fact (Nat.Prime 1016527) := ⟨Elkies28.K28Z032.datum220.prime⟩
noncomputable def split : SplitData 1016527 where
  t0 := Elkies28.K28Z032.datum220.translatedRoot
  t1 := Elkies28.K28Z032.datum221.translatedRoot
  t2 := Elkies28.K28Z032.datum222.translatedRoot
  exponent := Elkies28.K28Z032.datum220.exponent
  root0 := Elkies28.K28Z032.datum220.root
  root1 := Elkies28.K28Z032.datum221.root
  root2 := Elkies28.K28Z032.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79637, by decide⟩ ⟨79638, by decide⟩ ⟨79639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146948) = [(79637, 2), (79638, 2), (79639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum220 (mem398 Elkies28.K28Z032.datum220 hm0) ⟨79637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum221 (mem398 Elkies28.K28Z032.datum221 hm1) ⟨79638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum222 (mem398 Elkies28.K28Z032.datum222 hm2) ⟨79639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146948

namespace Row146949
local instance : Fact (Nat.Prime 1016611) := ⟨Elkies28.K28Z032.datum227.prime⟩
noncomputable def split : SplitData 1016611 where
  t0 := Elkies28.K28Z032.datum227.translatedRoot
  t1 := Elkies28.K28Z032.datum228.translatedRoot
  t2 := Elkies28.K28Z032.datum229.translatedRoot
  exponent := Elkies28.K28Z032.datum227.exponent
  root0 := Elkies28.K28Z032.datum227.root
  root1 := Elkies28.K28Z032.datum228.root
  root2 := Elkies28.K28Z032.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79644, by decide⟩ ⟨79645, by decide⟩ ⟨79646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146949) = [(79644, 2), (79645, 2), (79646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum227 (mem398 Elkies28.K28Z032.datum227 hm0) ⟨79644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum228 (mem398 Elkies28.K28Z032.datum228 hm1) ⟨79645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum229 (mem398 Elkies28.K28Z032.datum229 hm2) ⟨79646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146949

namespace Row146950
local instance : Fact (Nat.Prime 1016689) := ⟨Elkies28.K28Z032.datum233.prime⟩
noncomputable def split : SplitData 1016689 where
  t0 := Elkies28.K28Z032.datum233.translatedRoot
  t1 := Elkies28.K28Z032.datum234.translatedRoot
  t2 := Elkies28.K28Z032.datum235.translatedRoot
  exponent := Elkies28.K28Z032.datum233.exponent
  root0 := Elkies28.K28Z032.datum233.root
  root1 := Elkies28.K28Z032.datum234.root
  root2 := Elkies28.K28Z032.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79650, by decide⟩ ⟨79651, by decide⟩ ⟨79652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146950) = [(79650, 2), (79651, 2), (79652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum233 (mem398 Elkies28.K28Z032.datum233 hm0) ⟨79650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum234 (mem398 Elkies28.K28Z032.datum234 hm1) ⟨79651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum235 (mem398 Elkies28.K28Z032.datum235 hm2) ⟨79652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146950

namespace Row146951
local instance : Fact (Nat.Prime 1016749) := ⟨Elkies28.K28Z032.datum237.prime⟩
noncomputable def split : SplitData 1016749 where
  t0 := Elkies28.K28Z032.datum237.translatedRoot
  t1 := Elkies28.K28Z032.datum238.translatedRoot
  t2 := Elkies28.K28Z032.datum239.translatedRoot
  exponent := Elkies28.K28Z032.datum237.exponent
  root0 := Elkies28.K28Z032.datum237.root
  root1 := Elkies28.K28Z032.datum238.root
  root2 := Elkies28.K28Z032.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79654, by decide⟩ ⟨79655, by decide⟩ ⟨79656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146951) = [(79654, 2), (79655, 2), (79656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum237 (mem398 Elkies28.K28Z032.datum237 hm0) ⟨79654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum238 (mem398 Elkies28.K28Z032.datum238 hm1) ⟨79655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum239 (mem398 Elkies28.K28Z032.datum239 hm2) ⟨79656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146951

namespace Row146952
local instance : Fact (Nat.Prime 1016839) := ⟨Elkies28.K28Z032.datum241.prime⟩
noncomputable def split : SplitData 1016839 where
  t0 := Elkies28.K28Z032.datum241.translatedRoot
  t1 := Elkies28.K28Z032.datum242.translatedRoot
  t2 := Elkies28.K28Z032.datum243.translatedRoot
  exponent := Elkies28.K28Z032.datum241.exponent
  root0 := Elkies28.K28Z032.datum241.root
  root1 := Elkies28.K28Z032.datum242.root
  root2 := Elkies28.K28Z032.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79658, by decide⟩ ⟨79659, by decide⟩ ⟨79660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146952) = [(79658, 2), (79659, 2), (79660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum241 (mem398 Elkies28.K28Z032.datum241 hm0) ⟨79658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum242 (mem398 Elkies28.K28Z032.datum242 hm1) ⟨79659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum243 (mem398 Elkies28.K28Z032.datum243 hm2) ⟨79660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146952

namespace Row146953
local instance : Fact (Nat.Prime 1016881) := ⟨Elkies28.K28Z032.datum247.prime⟩
noncomputable def split : SplitData 1016881 where
  t0 := Elkies28.K28Z032.datum247.translatedRoot
  t1 := Elkies28.K28Z032.datum248.translatedRoot
  t2 := Elkies28.K28Z032.datum249.translatedRoot
  exponent := Elkies28.K28Z032.datum247.exponent
  root0 := Elkies28.K28Z032.datum247.root
  root1 := Elkies28.K28Z032.datum248.root
  root2 := Elkies28.K28Z032.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79664, by decide⟩ ⟨79665, by decide⟩ ⟨79666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146953) = [(79664, 2), (79665, 2), (79666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum247 (mem398 Elkies28.K28Z032.datum247 hm0) ⟨79664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum248 (mem398 Elkies28.K28Z032.datum248 hm1) ⟨79665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum249 (mem398 Elkies28.K28Z032.datum249 hm2) ⟨79666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146953

namespace Row146954
local instance : Fact (Nat.Prime 1016929) := ⟨Elkies28.K28Z032.datum251.prime⟩
noncomputable def split : SplitData 1016929 where
  t0 := Elkies28.K28Z032.datum251.translatedRoot
  t1 := Elkies28.K28Z032.datum252.translatedRoot
  t2 := Elkies28.K28Z032.datum253.translatedRoot
  exponent := Elkies28.K28Z032.datum251.exponent
  root0 := Elkies28.K28Z032.datum251.root
  root1 := Elkies28.K28Z032.datum252.root
  root2 := Elkies28.K28Z032.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79668, by decide⟩ ⟨79669, by decide⟩ ⟨79670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146954) = [(79668, 2), (79669, 2), (79670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum251 (mem398 Elkies28.K28Z032.datum251 hm0) ⟨79668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum252 (mem398 Elkies28.K28Z032.datum252 hm1) ⟨79669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum253 (mem398 Elkies28.K28Z032.datum253 hm2) ⟨79670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146954

namespace Row146955
local instance : Fact (Nat.Prime 1016971) := ⟨Elkies28.K28Z032.datum254.prime⟩
noncomputable def split : SplitData 1016971 where
  t0 := Elkies28.K28Z032.datum254.translatedRoot
  t1 := Elkies28.K28Z032.datum255.translatedRoot
  t2 := Elkies28.K28Z032.datum256.translatedRoot
  exponent := Elkies28.K28Z032.datum254.exponent
  root0 := Elkies28.K28Z032.datum254.root
  root1 := Elkies28.K28Z032.datum255.root
  root2 := Elkies28.K28Z032.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79671, by decide⟩ ⟨79672, by decide⟩ ⟨79673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146955) = [(79671, 2), (79672, 2), (79673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum254 (mem398 Elkies28.K28Z032.datum254 hm0) ⟨79671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum255 (mem398 Elkies28.K28Z032.datum255 hm1) ⟨79672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum256 (mem398 Elkies28.K28Z032.datum256 hm2) ⟨79673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146955

namespace Row146956
local instance : Fact (Nat.Prime 1017077) := ⟨Elkies28.K28Z032.datum260.prime⟩
noncomputable def split : SplitData 1017077 where
  t0 := Elkies28.K28Z032.datum260.translatedRoot
  t1 := Elkies28.K28Z032.datum261.translatedRoot
  t2 := Elkies28.K28Z032.datum262.translatedRoot
  exponent := Elkies28.K28Z032.datum260.exponent
  root0 := Elkies28.K28Z032.datum260.root
  root1 := Elkies28.K28Z032.datum261.root
  root2 := Elkies28.K28Z032.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79677, by decide⟩ ⟨79678, by decide⟩ ⟨79679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146956) = [(79677, 2), (79678, 2), (79679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum260 (mem398 Elkies28.K28Z032.datum260 hm0) ⟨79677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum261 (mem398 Elkies28.K28Z032.datum261 hm1) ⟨79678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum262 (mem398 Elkies28.K28Z032.datum262 hm2) ⟨79679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146956

namespace Row146957
local instance : Fact (Nat.Prime 1017209) := ⟨Elkies28.K28Z032.datum267.prime⟩
noncomputable def split : SplitData 1017209 where
  t0 := Elkies28.K28Z032.datum267.translatedRoot
  t1 := Elkies28.K28Z032.datum268.translatedRoot
  t2 := Elkies28.K28Z032.datum269.translatedRoot
  exponent := Elkies28.K28Z032.datum267.exponent
  root0 := Elkies28.K28Z032.datum267.root
  root1 := Elkies28.K28Z032.datum268.root
  root2 := Elkies28.K28Z032.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79684, by decide⟩ ⟨79685, by decide⟩ ⟨79686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146957) = [(79684, 2), (79685, 2), (79686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum267 (mem398 Elkies28.K28Z032.datum267 hm0) ⟨79684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum268 (mem398 Elkies28.K28Z032.datum268 hm1) ⟨79685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum269 (mem398 Elkies28.K28Z032.datum269 hm2) ⟨79686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146957

namespace Row146958
local instance : Fact (Nat.Prime 1017311) := ⟨Elkies28.K28Z032.datum274.prime⟩
noncomputable def split : SplitData 1017311 where
  t0 := Elkies28.K28Z032.datum274.translatedRoot
  t1 := Elkies28.K28Z032.datum275.translatedRoot
  t2 := Elkies28.K28Z032.datum276.translatedRoot
  exponent := Elkies28.K28Z032.datum274.exponent
  root0 := Elkies28.K28Z032.datum274.root
  root1 := Elkies28.K28Z032.datum275.root
  root2 := Elkies28.K28Z032.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79691, by decide⟩ ⟨79692, by decide⟩ ⟨79693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146958) = [(79691, 2), (79692, 2), (79693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum274 (mem398 Elkies28.K28Z032.datum274 hm0) ⟨79691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum275 (mem398 Elkies28.K28Z032.datum275 hm1) ⟨79692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum276 (mem398 Elkies28.K28Z032.datum276 hm2) ⟨79693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146958

namespace Row146959
local instance : Fact (Nat.Prime 1017353) := ⟨Elkies28.K28Z032.datum279.prime⟩
noncomputable def split : SplitData 1017353 where
  t0 := Elkies28.K28Z032.datum279.translatedRoot
  t1 := Elkies28.K28Z032.datum280.translatedRoot
  t2 := Elkies28.K28Z032.datum281.translatedRoot
  exponent := Elkies28.K28Z032.datum279.exponent
  root0 := Elkies28.K28Z032.datum279.root
  root1 := Elkies28.K28Z032.datum280.root
  root2 := Elkies28.K28Z032.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79696, by decide⟩ ⟨79697, by decide⟩ ⟨79698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146959) = [(79696, 2), (79697, 2), (79698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum279 (mem398 Elkies28.K28Z032.datum279 hm0) ⟨79696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum280 (mem398 Elkies28.K28Z032.datum280 hm1) ⟨79697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum281 (mem398 Elkies28.K28Z032.datum281 hm2) ⟨79698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146959

namespace Row146960
local instance : Fact (Nat.Prime 1017607) := ⟨Elkies28.K28Z032.datum292.prime⟩
noncomputable def split : SplitData 1017607 where
  t0 := Elkies28.K28Z032.datum292.translatedRoot
  t1 := Elkies28.K28Z032.datum293.translatedRoot
  t2 := Elkies28.K28Z032.datum294.translatedRoot
  exponent := Elkies28.K28Z032.datum292.exponent
  root0 := Elkies28.K28Z032.datum292.root
  root1 := Elkies28.K28Z032.datum293.root
  root2 := Elkies28.K28Z032.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79709, by decide⟩ ⟨79710, by decide⟩ ⟨79711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146960) = [(79709, 2), (79710, 2), (79711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum292 (mem398 Elkies28.K28Z032.datum292 hm0) ⟨79709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum293 (mem398 Elkies28.K28Z032.datum293 hm1) ⟨79710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum294 (mem398 Elkies28.K28Z032.datum294 hm2) ⟨79711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146960

namespace Row146961
local instance : Fact (Nat.Prime 1017719) := ⟨Elkies28.K28Z032.datum298.prime⟩
noncomputable def split : SplitData 1017719 where
  t0 := Elkies28.K28Z032.datum298.translatedRoot
  t1 := Elkies28.K28Z032.datum299.translatedRoot
  t2 := Elkies28.K28Z032.datum300.translatedRoot
  exponent := Elkies28.K28Z032.datum298.exponent
  root0 := Elkies28.K28Z032.datum298.root
  root1 := Elkies28.K28Z032.datum299.root
  root2 := Elkies28.K28Z032.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79715, by decide⟩ ⟨79716, by decide⟩ ⟨79717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146961) = [(79715, 2), (79716, 2), (79717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum298 (mem398 Elkies28.K28Z032.datum298 hm0) ⟨79715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum299 (mem398 Elkies28.K28Z032.datum299 hm1) ⟨79716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum300 (mem398 Elkies28.K28Z032.datum300 hm2) ⟨79717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146961

namespace Row146962
local instance : Fact (Nat.Prime 1017721) := ⟨Elkies28.K28Z032.datum301.prime⟩
noncomputable def split : SplitData 1017721 where
  t0 := Elkies28.K28Z032.datum301.translatedRoot
  t1 := Elkies28.K28Z032.datum302.translatedRoot
  t2 := Elkies28.K28Z032.datum303.translatedRoot
  exponent := Elkies28.K28Z032.datum301.exponent
  root0 := Elkies28.K28Z032.datum301.root
  root1 := Elkies28.K28Z032.datum302.root
  root2 := Elkies28.K28Z032.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79718, by decide⟩ ⟨79719, by decide⟩ ⟨79720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146962) = [(79718, 2), (79719, 2), (79720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum301 (mem398 Elkies28.K28Z032.datum301 hm0) ⟨79718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum302 (mem398 Elkies28.K28Z032.datum302 hm1) ⟨79719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum303 (mem398 Elkies28.K28Z032.datum303 hm2) ⟨79720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146962

namespace Row146963
local instance : Fact (Nat.Prime 1017787) := ⟨Elkies28.K28Z032.datum306.prime⟩
noncomputable def split : SplitData 1017787 where
  t0 := Elkies28.K28Z032.datum306.translatedRoot
  t1 := Elkies28.K28Z032.datum307.translatedRoot
  t2 := Elkies28.K28Z032.datum308.translatedRoot
  exponent := Elkies28.K28Z032.datum306.exponent
  root0 := Elkies28.K28Z032.datum306.root
  root1 := Elkies28.K28Z032.datum307.root
  root2 := Elkies28.K28Z032.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79723, by decide⟩ ⟨79724, by decide⟩ ⟨79725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146963) = [(79723, 2), (79724, 2), (79725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum306 (mem398 Elkies28.K28Z032.datum306 hm0) ⟨79723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum307 (mem398 Elkies28.K28Z032.datum307 hm1) ⟨79724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum308 (mem398 Elkies28.K28Z032.datum308 hm2) ⟨79725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146963

namespace Row146964
local instance : Fact (Nat.Prime 1017827) := ⟨Elkies28.K28Z032.datum310.prime⟩
noncomputable def split : SplitData 1017827 where
  t0 := Elkies28.K28Z032.datum310.translatedRoot
  t1 := Elkies28.K28Z032.datum311.translatedRoot
  t2 := Elkies28.K28Z032.datum312.translatedRoot
  exponent := Elkies28.K28Z032.datum310.exponent
  root0 := Elkies28.K28Z032.datum310.root
  root1 := Elkies28.K28Z032.datum311.root
  root2 := Elkies28.K28Z032.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79727, by decide⟩ ⟨79728, by decide⟩ ⟨79729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146964) = [(79727, 2), (79728, 2), (79729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum310 (mem398 Elkies28.K28Z032.datum310 hm0) ⟨79727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum311 (mem398 Elkies28.K28Z032.datum311 hm1) ⟨79728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum312 (mem398 Elkies28.K28Z032.datum312 hm2) ⟨79729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146964

namespace Row146965
local instance : Fact (Nat.Prime 1017953) := ⟨Elkies28.K28Z032.datum318.prime⟩
noncomputable def split : SplitData 1017953 where
  t0 := Elkies28.K28Z032.datum318.translatedRoot
  t1 := Elkies28.K28Z032.datum319.translatedRoot
  t2 := Elkies28.K28Z032.datum320.translatedRoot
  exponent := Elkies28.K28Z032.datum318.exponent
  root0 := Elkies28.K28Z032.datum318.root
  root1 := Elkies28.K28Z032.datum319.root
  root2 := Elkies28.K28Z032.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79735, by decide⟩ ⟨79736, by decide⟩ ⟨79737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146965) = [(79735, 2), (79736, 2), (79737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum318 (mem398 Elkies28.K28Z032.datum318 hm0) ⟨79735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum319 (mem398 Elkies28.K28Z032.datum319 hm1) ⟨79736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum320 (mem398 Elkies28.K28Z032.datum320 hm2) ⟨79737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146965

namespace Row146966
local instance : Fact (Nat.Prime 1018123) := ⟨Elkies28.K28Z032.datum326.prime⟩
noncomputable def split : SplitData 1018123 where
  t0 := Elkies28.K28Z032.datum326.translatedRoot
  t1 := Elkies28.K28Z032.datum327.translatedRoot
  t2 := Elkies28.K28Z032.datum328.translatedRoot
  exponent := Elkies28.K28Z032.datum326.exponent
  root0 := Elkies28.K28Z032.datum326.root
  root1 := Elkies28.K28Z032.datum327.root
  root2 := Elkies28.K28Z032.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79743, by decide⟩ ⟨79744, by decide⟩ ⟨79745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146966) = [(79743, 2), (79744, 2), (79745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum326 (mem398 Elkies28.K28Z032.datum326 hm0) ⟨79743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum327 (mem398 Elkies28.K28Z032.datum327 hm1) ⟨79744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum328 (mem398 Elkies28.K28Z032.datum328 hm2) ⟨79745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146966

namespace Row146967
local instance : Fact (Nat.Prime 1018301) := ⟨Elkies28.K28Z032.datum331.prime⟩
noncomputable def split : SplitData 1018301 where
  t0 := Elkies28.K28Z032.datum331.translatedRoot
  t1 := Elkies28.K28Z032.datum332.translatedRoot
  t2 := Elkies28.K28Z032.datum333.translatedRoot
  exponent := Elkies28.K28Z032.datum331.exponent
  root0 := Elkies28.K28Z032.datum331.root
  root1 := Elkies28.K28Z032.datum332.root
  root2 := Elkies28.K28Z032.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79748, by decide⟩ ⟨79749, by decide⟩ ⟨79750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146967) = [(79748, 2), (79749, 2), (79750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum331 (mem398 Elkies28.K28Z032.datum331 hm0) ⟨79748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum332 (mem398 Elkies28.K28Z032.datum332 hm1) ⟨79749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum333 (mem398 Elkies28.K28Z032.datum333 hm2) ⟨79750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146967

namespace Row146968
local instance : Fact (Nat.Prime 1018439) := ⟨Elkies28.K28Z032.datum337.prime⟩
noncomputable def split : SplitData 1018439 where
  t0 := Elkies28.K28Z032.datum337.translatedRoot
  t1 := Elkies28.K28Z032.datum338.translatedRoot
  t2 := Elkies28.K28Z032.datum339.translatedRoot
  exponent := Elkies28.K28Z032.datum337.exponent
  root0 := Elkies28.K28Z032.datum337.root
  root1 := Elkies28.K28Z032.datum338.root
  root2 := Elkies28.K28Z032.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79754, by decide⟩ ⟨79755, by decide⟩ ⟨79756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146968) = [(79754, 2), (79755, 2), (79756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum337 (mem398 Elkies28.K28Z032.datum337 hm0) ⟨79754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum338 (mem398 Elkies28.K28Z032.datum338 hm1) ⟨79755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum339 (mem398 Elkies28.K28Z032.datum339 hm2) ⟨79756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146968

namespace Row146969
local instance : Fact (Nat.Prime 1018447) := ⟨Elkies28.K28Z032.datum340.prime⟩
noncomputable def split : SplitData 1018447 where
  t0 := Elkies28.K28Z032.datum340.translatedRoot
  t1 := Elkies28.K28Z032.datum341.translatedRoot
  t2 := Elkies28.K28Z032.datum342.translatedRoot
  exponent := Elkies28.K28Z032.datum340.exponent
  root0 := Elkies28.K28Z032.datum340.root
  root1 := Elkies28.K28Z032.datum341.root
  root2 := Elkies28.K28Z032.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79757, by decide⟩ ⟨79758, by decide⟩ ⟨79759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146969) = [(79757, 2), (79758, 2), (79759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum340 (mem398 Elkies28.K28Z032.datum340 hm0) ⟨79757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum341 (mem398 Elkies28.K28Z032.datum341 hm1) ⟨79758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum342 (mem398 Elkies28.K28Z032.datum342 hm2) ⟨79759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146969

namespace Row146970
local instance : Fact (Nat.Prime 1018763) := ⟨Elkies28.K28Z032.datum355.prime⟩
noncomputable def split : SplitData 1018763 where
  t0 := Elkies28.K28Z032.datum355.translatedRoot
  t1 := Elkies28.K28Z032.datum356.translatedRoot
  t2 := Elkies28.K28Z032.datum357.translatedRoot
  exponent := Elkies28.K28Z032.datum355.exponent
  root0 := Elkies28.K28Z032.datum355.root
  root1 := Elkies28.K28Z032.datum356.root
  root2 := Elkies28.K28Z032.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79772, by decide⟩ ⟨79773, by decide⟩ ⟨79774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146970) = [(79772, 2), (79773, 2), (79774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum355 (mem398 Elkies28.K28Z032.datum355 hm0) ⟨79772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum356 (mem398 Elkies28.K28Z032.datum356 hm1) ⟨79773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum357 (mem398 Elkies28.K28Z032.datum357 hm2) ⟨79774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146970

namespace Row146971
local instance : Fact (Nat.Prime 1018789) := ⟨Elkies28.K28Z032.datum360.prime⟩
noncomputable def split : SplitData 1018789 where
  t0 := Elkies28.K28Z032.datum360.translatedRoot
  t1 := Elkies28.K28Z032.datum361.translatedRoot
  t2 := Elkies28.K28Z032.datum362.translatedRoot
  exponent := Elkies28.K28Z032.datum360.exponent
  root0 := Elkies28.K28Z032.datum360.root
  root1 := Elkies28.K28Z032.datum361.root
  root2 := Elkies28.K28Z032.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79777, by decide⟩ ⟨79778, by decide⟩ ⟨79779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146971) = [(79777, 2), (79778, 2), (79779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum360 (mem398 Elkies28.K28Z032.datum360 hm0) ⟨79777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum361 (mem398 Elkies28.K28Z032.datum361 hm1) ⟨79778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum362 (mem398 Elkies28.K28Z032.datum362 hm2) ⟨79779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146971

namespace Row146972
local instance : Fact (Nat.Prime 1018811) := ⟨Elkies28.K28Z032.datum363.prime⟩
noncomputable def split : SplitData 1018811 where
  t0 := Elkies28.K28Z032.datum363.translatedRoot
  t1 := Elkies28.K28Z032.datum364.translatedRoot
  t2 := Elkies28.K28Z032.datum365.translatedRoot
  exponent := Elkies28.K28Z032.datum363.exponent
  root0 := Elkies28.K28Z032.datum363.root
  root1 := Elkies28.K28Z032.datum364.root
  root2 := Elkies28.K28Z032.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79780, by decide⟩ ⟨79781, by decide⟩ ⟨79782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146972) = [(79780, 2), (79781, 2), (79782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum363 (mem398 Elkies28.K28Z032.datum363 hm0) ⟨79780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum364 (mem398 Elkies28.K28Z032.datum364 hm1) ⟨79781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum365 (mem398 Elkies28.K28Z032.datum365 hm2) ⟨79782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146972

namespace Row146973
local instance : Fact (Nat.Prime 1018957) := ⟨Elkies28.K28Z032.datum370.prime⟩
noncomputable def split : SplitData 1018957 where
  t0 := Elkies28.K28Z032.datum370.translatedRoot
  t1 := Elkies28.K28Z032.datum371.translatedRoot
  t2 := Elkies28.K28Z032.datum372.translatedRoot
  exponent := Elkies28.K28Z032.datum370.exponent
  root0 := Elkies28.K28Z032.datum370.root
  root1 := Elkies28.K28Z032.datum371.root
  root2 := Elkies28.K28Z032.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79787, by decide⟩ ⟨79788, by decide⟩ ⟨79789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146973) = [(79787, 2), (79788, 2), (79789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum370 (mem398 Elkies28.K28Z032.datum370 hm0) ⟨79787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum371 (mem398 Elkies28.K28Z032.datum371 hm1) ⟨79788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum372 (mem398 Elkies28.K28Z032.datum372 hm2) ⟨79789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146973

namespace Row146974
local instance : Fact (Nat.Prime 1018967) := ⟨Elkies28.K28Z032.datum373.prime⟩
noncomputable def split : SplitData 1018967 where
  t0 := Elkies28.K28Z032.datum373.translatedRoot
  t1 := Elkies28.K28Z032.datum374.translatedRoot
  t2 := Elkies28.K28Z032.datum375.translatedRoot
  exponent := Elkies28.K28Z032.datum373.exponent
  root0 := Elkies28.K28Z032.datum373.root
  root1 := Elkies28.K28Z032.datum374.root
  root2 := Elkies28.K28Z032.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79790, by decide⟩ ⟨79791, by decide⟩ ⟨79792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146974) = [(79790, 2), (79791, 2), (79792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum373 (mem398 Elkies28.K28Z032.datum373 hm0) ⟨79790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum374 (mem398 Elkies28.K28Z032.datum374 hm1) ⟨79791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum375 (mem398 Elkies28.K28Z032.datum375 hm2) ⟨79792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146974

namespace Row146975
local instance : Fact (Nat.Prime 1019033) := ⟨Elkies28.K28Z032.datum381.prime⟩
noncomputable def split : SplitData 1019033 where
  t0 := Elkies28.K28Z032.datum381.translatedRoot
  t1 := Elkies28.K28Z032.datum382.translatedRoot
  t2 := Elkies28.K28Z032.datum383.translatedRoot
  exponent := Elkies28.K28Z032.datum381.exponent
  root0 := Elkies28.K28Z032.datum381.root
  root1 := Elkies28.K28Z032.datum382.root
  root2 := Elkies28.K28Z032.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79798, by decide⟩ ⟨79799, by decide⟩ ⟨79800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146975) = [(79798, 2), (79799, 2), (79800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum381 (mem398 Elkies28.K28Z032.datum381 hm0) ⟨79798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum382 (mem398 Elkies28.K28Z032.datum382 hm1) ⟨79799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum383 (mem399 Elkies28.K28Z032.datum383 hm2) ⟨79800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146975

namespace Row146976
local instance : Fact (Nat.Prime 1019177) := ⟨Elkies28.K28Z032.datum389.prime⟩
noncomputable def split : SplitData 1019177 where
  t0 := Elkies28.K28Z032.datum389.translatedRoot
  t1 := Elkies28.K28Z032.datum390.translatedRoot
  t2 := Elkies28.K28Z032.datum391.translatedRoot
  exponent := Elkies28.K28Z032.datum389.exponent
  root0 := Elkies28.K28Z032.datum389.root
  root1 := Elkies28.K28Z032.datum390.root
  root2 := Elkies28.K28Z032.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79806, by decide⟩ ⟨79807, by decide⟩ ⟨79808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146976) = [(79806, 2), (79807, 2), (79808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum389 (mem399 Elkies28.K28Z032.datum389 hm0) ⟨79806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum390 (mem399 Elkies28.K28Z032.datum390 hm1) ⟨79807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum391 (mem399 Elkies28.K28Z032.datum391 hm2) ⟨79808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146976

namespace Row146977
local instance : Fact (Nat.Prime 1019353) := ⟨Elkies28.K28Z032.datum399.prime⟩
noncomputable def split : SplitData 1019353 where
  t0 := Elkies28.K28Z032.datum399.translatedRoot
  t1 := Elkies28.K28Z032.datum400.translatedRoot
  t2 := Elkies28.K28Z032.datum401.translatedRoot
  exponent := Elkies28.K28Z032.datum399.exponent
  root0 := Elkies28.K28Z032.datum399.root
  root1 := Elkies28.K28Z032.datum400.root
  root2 := Elkies28.K28Z032.datum401.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79816, by decide⟩ ⟨79817, by decide⟩ ⟨79818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146977) = [(79816, 2), (79817, 2), (79818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum399 (mem399 Elkies28.K28Z032.datum399 hm0) ⟨79816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum400 (mem399 Elkies28.K28Z032.datum400 hm1) ⟨79817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum401 (mem399 Elkies28.K28Z032.datum401 hm2) ⟨79818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146977

namespace Row146978
local instance : Fact (Nat.Prime 1019471) := ⟨Elkies28.K28Z032.datum405.prime⟩
noncomputable def split : SplitData 1019471 where
  t0 := Elkies28.K28Z032.datum405.translatedRoot
  t1 := Elkies28.K28Z032.datum406.translatedRoot
  t2 := Elkies28.K28Z032.datum407.translatedRoot
  exponent := Elkies28.K28Z032.datum405.exponent
  root0 := Elkies28.K28Z032.datum405.root
  root1 := Elkies28.K28Z032.datum406.root
  root2 := Elkies28.K28Z032.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79822, by decide⟩ ⟨79823, by decide⟩ ⟨79824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146978) = [(79822, 2), (79823, 2), (79824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum405 (mem399 Elkies28.K28Z032.datum405 hm0) ⟨79822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum406 (mem399 Elkies28.K28Z032.datum406 hm1) ⟨79823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum407 (mem399 Elkies28.K28Z032.datum407 hm2) ⟨79824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146978

namespace Row146979
local instance : Fact (Nat.Prime 1019533) := ⟨Elkies28.K28Z032.datum411.prime⟩
noncomputable def split : SplitData 1019533 where
  t0 := Elkies28.K28Z032.datum411.translatedRoot
  t1 := Elkies28.K28Z032.datum412.translatedRoot
  t2 := Elkies28.K28Z032.datum413.translatedRoot
  exponent := Elkies28.K28Z032.datum411.exponent
  root0 := Elkies28.K28Z032.datum411.root
  root1 := Elkies28.K28Z032.datum412.root
  root2 := Elkies28.K28Z032.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79828, by decide⟩ ⟨79829, by decide⟩ ⟨79830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146979) = [(79828, 2), (79829, 2), (79830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum411 (mem399 Elkies28.K28Z032.datum411 hm0) ⟨79828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum412 (mem399 Elkies28.K28Z032.datum412 hm1) ⟨79829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum413 (mem399 Elkies28.K28Z032.datum413 hm2) ⟨79830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146979

namespace Row146980
local instance : Fact (Nat.Prime 1019639) := ⟨Elkies28.K28Z032.datum415.prime⟩
noncomputable def split : SplitData 1019639 where
  t0 := Elkies28.K28Z032.datum415.translatedRoot
  t1 := Elkies28.K28Z032.datum416.translatedRoot
  t2 := Elkies28.K28Z032.datum417.translatedRoot
  exponent := Elkies28.K28Z032.datum415.exponent
  root0 := Elkies28.K28Z032.datum415.root
  root1 := Elkies28.K28Z032.datum416.root
  root2 := Elkies28.K28Z032.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79832, by decide⟩ ⟨79833, by decide⟩ ⟨79834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146980) = [(79832, 2), (79833, 2), (79834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum415 (mem399 Elkies28.K28Z032.datum415 hm0) ⟨79832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum416 (mem399 Elkies28.K28Z032.datum416 hm1) ⟨79833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum417 (mem399 Elkies28.K28Z032.datum417 hm2) ⟨79834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146980

namespace Row146981
local instance : Fact (Nat.Prime 1019663) := ⟨Elkies28.K28Z032.datum419.prime⟩
noncomputable def split : SplitData 1019663 where
  t0 := Elkies28.K28Z032.datum419.translatedRoot
  t1 := Elkies28.K28Z032.datum420.translatedRoot
  t2 := Elkies28.K28Z032.datum421.translatedRoot
  exponent := Elkies28.K28Z032.datum419.exponent
  root0 := Elkies28.K28Z032.datum419.root
  root1 := Elkies28.K28Z032.datum420.root
  root2 := Elkies28.K28Z032.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79836, by decide⟩ ⟨79837, by decide⟩ ⟨79838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146981) = [(79836, 2), (79837, 2), (79838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum419 (mem399 Elkies28.K28Z032.datum419 hm0) ⟨79836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum420 (mem399 Elkies28.K28Z032.datum420 hm1) ⟨79837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum421 (mem399 Elkies28.K28Z032.datum421 hm2) ⟨79838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146981

namespace Row146982
local instance : Fact (Nat.Prime 1019687) := ⟨Elkies28.K28Z032.datum422.prime⟩
noncomputable def split : SplitData 1019687 where
  t0 := Elkies28.K28Z032.datum422.translatedRoot
  t1 := Elkies28.K28Z032.datum423.translatedRoot
  t2 := Elkies28.K28Z032.datum424.translatedRoot
  exponent := Elkies28.K28Z032.datum422.exponent
  root0 := Elkies28.K28Z032.datum422.root
  root1 := Elkies28.K28Z032.datum423.root
  root2 := Elkies28.K28Z032.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79839, by decide⟩ ⟨79840, by decide⟩ ⟨79841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146982) = [(79839, 2), (79840, 2), (79841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum422 (mem399 Elkies28.K28Z032.datum422 hm0) ⟨79839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum423 (mem399 Elkies28.K28Z032.datum423 hm1) ⟨79840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum424 (mem399 Elkies28.K28Z032.datum424 hm2) ⟨79841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146982

namespace Row146983
local instance : Fact (Nat.Prime 1019717) := ⟨Elkies28.K28Z032.datum427.prime⟩
noncomputable def split : SplitData 1019717 where
  t0 := Elkies28.K28Z032.datum427.translatedRoot
  t1 := Elkies28.K28Z032.datum428.translatedRoot
  t2 := Elkies28.K28Z032.datum429.translatedRoot
  exponent := Elkies28.K28Z032.datum427.exponent
  root0 := Elkies28.K28Z032.datum427.root
  root1 := Elkies28.K28Z032.datum428.root
  root2 := Elkies28.K28Z032.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79844, by decide⟩ ⟨79845, by decide⟩ ⟨79846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146983) = [(79844, 2), (79845, 2), (79846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum427 (mem399 Elkies28.K28Z032.datum427 hm0) ⟨79844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum428 (mem399 Elkies28.K28Z032.datum428 hm1) ⟨79845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum429 (mem399 Elkies28.K28Z032.datum429 hm2) ⟨79846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146983

namespace Row146984
local instance : Fact (Nat.Prime 1019731) := ⟨Elkies28.K28Z032.datum430.prime⟩
noncomputable def split : SplitData 1019731 where
  t0 := Elkies28.K28Z032.datum430.translatedRoot
  t1 := Elkies28.K28Z032.datum431.translatedRoot
  t2 := Elkies28.K28Z032.datum432.translatedRoot
  exponent := Elkies28.K28Z032.datum430.exponent
  root0 := Elkies28.K28Z032.datum430.root
  root1 := Elkies28.K28Z032.datum431.root
  root2 := Elkies28.K28Z032.datum432.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79847, by decide⟩ ⟨79848, by decide⟩ ⟨79849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146984) = [(79847, 2), (79848, 2), (79849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum430 (mem399 Elkies28.K28Z032.datum430 hm0) ⟨79847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum431 (mem399 Elkies28.K28Z032.datum431 hm1) ⟨79848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum432 (mem399 Elkies28.K28Z032.datum432 hm2) ⟨79849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146984

namespace Row146985
local instance : Fact (Nat.Prime 1019861) := ⟨Elkies28.K28Z032.datum441.prime⟩
noncomputable def split : SplitData 1019861 where
  t0 := Elkies28.K28Z032.datum441.translatedRoot
  t1 := Elkies28.K28Z032.datum442.translatedRoot
  t2 := Elkies28.K28Z032.datum443.translatedRoot
  exponent := Elkies28.K28Z032.datum441.exponent
  root0 := Elkies28.K28Z032.datum441.root
  root1 := Elkies28.K28Z032.datum442.root
  root2 := Elkies28.K28Z032.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79858, by decide⟩ ⟨79859, by decide⟩ ⟨79860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146985) = [(79858, 2), (79859, 2), (79860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum441 (mem399 Elkies28.K28Z032.datum441 hm0) ⟨79858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum442 (mem399 Elkies28.K28Z032.datum442 hm1) ⟨79859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum443 (mem399 Elkies28.K28Z032.datum443 hm2) ⟨79860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146985

namespace Row146986
local instance : Fact (Nat.Prime 1020079) := ⟨Elkies28.K28Z032.datum454.prime⟩
noncomputable def split : SplitData 1020079 where
  t0 := Elkies28.K28Z032.datum454.translatedRoot
  t1 := Elkies28.K28Z032.datum455.translatedRoot
  t2 := Elkies28.K28Z032.datum456.translatedRoot
  exponent := Elkies28.K28Z032.datum454.exponent
  root0 := Elkies28.K28Z032.datum454.root
  root1 := Elkies28.K28Z032.datum455.root
  root2 := Elkies28.K28Z032.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79871, by decide⟩ ⟨79872, by decide⟩ ⟨79873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146986) = [(79871, 2), (79872, 2), (79873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum454 (mem399 Elkies28.K28Z032.datum454 hm0) ⟨79871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum455 (mem399 Elkies28.K28Z032.datum455 hm1) ⟨79872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum456 (mem399 Elkies28.K28Z032.datum456 hm2) ⟨79873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146986

namespace Row146987
local instance : Fact (Nat.Prime 1020101) := ⟨Elkies28.K28Z032.datum457.prime⟩
noncomputable def split : SplitData 1020101 where
  t0 := Elkies28.K28Z032.datum457.translatedRoot
  t1 := Elkies28.K28Z032.datum458.translatedRoot
  t2 := Elkies28.K28Z032.datum459.translatedRoot
  exponent := Elkies28.K28Z032.datum457.exponent
  root0 := Elkies28.K28Z032.datum457.root
  root1 := Elkies28.K28Z032.datum458.root
  root2 := Elkies28.K28Z032.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79874, by decide⟩ ⟨79875, by decide⟩ ⟨79876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146987) = [(79874, 2), (79875, 2), (79876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum457 (mem399 Elkies28.K28Z032.datum457 hm0) ⟨79874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum458 (mem399 Elkies28.K28Z032.datum458 hm1) ⟨79875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum459 (mem399 Elkies28.K28Z032.datum459 hm2) ⟨79876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146987

namespace Row146988
local instance : Fact (Nat.Prime 1020113) := ⟨Elkies28.K28Z032.datum461.prime⟩
noncomputable def split : SplitData 1020113 where
  t0 := Elkies28.K28Z032.datum461.translatedRoot
  t1 := Elkies28.K28Z032.datum462.translatedRoot
  t2 := Elkies28.K28Z032.datum463.translatedRoot
  exponent := Elkies28.K28Z032.datum461.exponent
  root0 := Elkies28.K28Z032.datum461.root
  root1 := Elkies28.K28Z032.datum462.root
  root2 := Elkies28.K28Z032.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79878, by decide⟩ ⟨79879, by decide⟩ ⟨79880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146988) = [(79878, 2), (79879, 2), (79880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum461 (mem399 Elkies28.K28Z032.datum461 hm0) ⟨79878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum462 (mem399 Elkies28.K28Z032.datum462 hm1) ⟨79879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum463 (mem399 Elkies28.K28Z032.datum463 hm2) ⟨79880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146988

namespace Row146989
local instance : Fact (Nat.Prime 1020233) := ⟨Elkies28.K28Z032.datum467.prime⟩
noncomputable def split : SplitData 1020233 where
  t0 := Elkies28.K28Z032.datum467.translatedRoot
  t1 := Elkies28.K28Z032.datum468.translatedRoot
  t2 := Elkies28.K28Z032.datum469.translatedRoot
  exponent := Elkies28.K28Z032.datum467.exponent
  root0 := Elkies28.K28Z032.datum467.root
  root1 := Elkies28.K28Z032.datum468.root
  root2 := Elkies28.K28Z032.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79884, by decide⟩ ⟨79885, by decide⟩ ⟨79886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146989) = [(79884, 2), (79885, 2), (79886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum467 (mem399 Elkies28.K28Z032.datum467 hm0) ⟨79884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum468 (mem399 Elkies28.K28Z032.datum468 hm1) ⟨79885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum469 (mem399 Elkies28.K28Z032.datum469 hm2) ⟨79886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146989

namespace Row146990
local instance : Fact (Nat.Prime 1020353) := ⟨Elkies28.K28Z032.datum472.prime⟩
noncomputable def split : SplitData 1020353 where
  t0 := Elkies28.K28Z032.datum472.translatedRoot
  t1 := Elkies28.K28Z032.datum473.translatedRoot
  t2 := Elkies28.K28Z032.datum474.translatedRoot
  exponent := Elkies28.K28Z032.datum472.exponent
  root0 := Elkies28.K28Z032.datum472.root
  root1 := Elkies28.K28Z032.datum473.root
  root2 := Elkies28.K28Z032.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79889, by decide⟩ ⟨79890, by decide⟩ ⟨79891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146990) = [(79889, 2), (79890, 2), (79891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum472 (mem399 Elkies28.K28Z032.datum472 hm0) ⟨79889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum473 (mem399 Elkies28.K28Z032.datum473 hm1) ⟨79890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum474 (mem399 Elkies28.K28Z032.datum474 hm2) ⟨79891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146990

namespace Row146991
local instance : Fact (Nat.Prime 1020389) := ⟨Elkies28.K28Z032.datum475.prime⟩
noncomputable def split : SplitData 1020389 where
  t0 := Elkies28.K28Z032.datum475.translatedRoot
  t1 := Elkies28.K28Z032.datum476.translatedRoot
  t2 := Elkies28.K28Z032.datum477.translatedRoot
  exponent := Elkies28.K28Z032.datum475.exponent
  root0 := Elkies28.K28Z032.datum475.root
  root1 := Elkies28.K28Z032.datum476.root
  root2 := Elkies28.K28Z032.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79892, by decide⟩ ⟨79893, by decide⟩ ⟨79894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146991) = [(79892, 2), (79893, 2), (79894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum475 (mem399 Elkies28.K28Z032.datum475 hm0) ⟨79892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum476 (mem399 Elkies28.K28Z032.datum476 hm1) ⟨79893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum477 (mem399 Elkies28.K28Z032.datum477 hm2) ⟨79894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146991

namespace Row146992
local instance : Fact (Nat.Prime 1020451) := ⟨Elkies28.K28Z032.datum481.prime⟩
noncomputable def split : SplitData 1020451 where
  t0 := Elkies28.K28Z032.datum481.translatedRoot
  t1 := Elkies28.K28Z032.datum482.translatedRoot
  t2 := Elkies28.K28Z032.datum483.translatedRoot
  exponent := Elkies28.K28Z032.datum481.exponent
  root0 := Elkies28.K28Z032.datum481.root
  root1 := Elkies28.K28Z032.datum482.root
  root2 := Elkies28.K28Z032.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79898, by decide⟩ ⟨79899, by decide⟩ ⟨79900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146992) = [(79898, 2), (79899, 2), (79900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum481 (mem399 Elkies28.K28Z032.datum481 hm0) ⟨79898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum482 (mem399 Elkies28.K28Z032.datum482 hm1) ⟨79899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum483 (mem399 Elkies28.K28Z032.datum483 hm2) ⟨79900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146992

namespace Row146993
local instance : Fact (Nat.Prime 1020823) := ⟨Elkies28.K28Z032.datum500.prime⟩
noncomputable def split : SplitData 1020823 where
  t0 := Elkies28.K28Z032.datum500.translatedRoot
  t1 := Elkies28.K28Z032.datum501.translatedRoot
  t2 := Elkies28.K28Z032.datum502.translatedRoot
  exponent := Elkies28.K28Z032.datum500.exponent
  root0 := Elkies28.K28Z032.datum500.root
  root1 := Elkies28.K28Z032.datum501.root
  root2 := Elkies28.K28Z032.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79917, by decide⟩ ⟨79918, by decide⟩ ⟨79919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146993) = [(79917, 2), (79918, 2), (79919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum500 (mem399 Elkies28.K28Z032.datum500 hm0) ⟨79917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum501 (mem399 Elkies28.K28Z032.datum501 hm1) ⟨79918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum502 (mem399 Elkies28.K28Z032.datum502 hm2) ⟨79919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146993

namespace Row146994
local instance : Fact (Nat.Prime 1020841) := ⟨Elkies28.K28Z032.datum505.prime⟩
noncomputable def split : SplitData 1020841 where
  t0 := Elkies28.K28Z032.datum505.translatedRoot
  t1 := Elkies28.K28Z032.datum506.translatedRoot
  t2 := Elkies28.K28Z032.datum507.translatedRoot
  exponent := Elkies28.K28Z032.datum505.exponent
  root0 := Elkies28.K28Z032.datum505.root
  root1 := Elkies28.K28Z032.datum506.root
  root2 := Elkies28.K28Z032.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79922, by decide⟩ ⟨79923, by decide⟩ ⟨79924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146994) = [(79922, 2), (79923, 2), (79924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum505 (mem399 Elkies28.K28Z032.datum505 hm0) ⟨79922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum506 (mem399 Elkies28.K28Z032.datum506 hm1) ⟨79923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum507 (mem399 Elkies28.K28Z032.datum507 hm2) ⟨79924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146994

namespace Row146995
local instance : Fact (Nat.Prime 1020853) := ⟨Elkies28.K28Z032.datum509.prime⟩
noncomputable def split : SplitData 1020853 where
  t0 := Elkies28.K28Z032.datum509.translatedRoot
  t1 := Elkies28.K28Z032.datum510.translatedRoot
  t2 := Elkies28.K28Z032.datum511.translatedRoot
  exponent := Elkies28.K28Z032.datum509.exponent
  root0 := Elkies28.K28Z032.datum509.root
  root1 := Elkies28.K28Z032.datum510.root
  root2 := Elkies28.K28Z032.datum511.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79926, by decide⟩ ⟨79927, by decide⟩ ⟨79928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146995) = [(79926, 2), (79927, 2), (79928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum509 (mem399 Elkies28.K28Z032.datum509 hm0) ⟨79926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum510 (mem399 Elkies28.K28Z032.datum510 hm1) ⟨79927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum511 (mem399 Elkies28.K28Z032.datum511 hm2) ⟨79928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146995

namespace Row146996
local instance : Fact (Nat.Prime 1020881) := ⟨Elkies28.K28Z032.datum512.prime⟩
noncomputable def split : SplitData 1020881 where
  t0 := Elkies28.K28Z032.datum512.translatedRoot
  t1 := Elkies28.K28Z032.datum513.translatedRoot
  t2 := Elkies28.K28Z032.datum514.translatedRoot
  exponent := Elkies28.K28Z032.datum512.exponent
  root0 := Elkies28.K28Z032.datum512.root
  root1 := Elkies28.K28Z032.datum513.root
  root2 := Elkies28.K28Z032.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79929, by decide⟩ ⟨79930, by decide⟩ ⟨79931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146996) = [(79929, 2), (79930, 2), (79931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum512 (mem399 Elkies28.K28Z032.datum512 hm0) ⟨79929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum513 (mem399 Elkies28.K28Z032.datum513 hm1) ⟨79930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum514 (mem399 Elkies28.K28Z032.datum514 hm2) ⟨79931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146996

namespace Row146997
local instance : Fact (Nat.Prime 1020973) := ⟨Elkies28.K28Z032.datum519.prime⟩
noncomputable def split : SplitData 1020973 where
  t0 := Elkies28.K28Z032.datum519.translatedRoot
  t1 := Elkies28.K28Z032.datum520.translatedRoot
  t2 := Elkies28.K28Z032.datum521.translatedRoot
  exponent := Elkies28.K28Z032.datum519.exponent
  root0 := Elkies28.K28Z032.datum519.root
  root1 := Elkies28.K28Z032.datum520.root
  root2 := Elkies28.K28Z032.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79936, by decide⟩ ⟨79937, by decide⟩ ⟨79938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146997) = [(79936, 2), (79937, 2), (79938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum519 (mem399 Elkies28.K28Z032.datum519 hm0) ⟨79936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum520 (mem399 Elkies28.K28Z032.datum520 hm1) ⟨79937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum521 (mem399 Elkies28.K28Z032.datum521 hm2) ⟨79938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146997

namespace Row146998
local instance : Fact (Nat.Prime 1020977) := ⟨Elkies28.K28Z032.datum522.prime⟩
noncomputable def split : SplitData 1020977 where
  t0 := Elkies28.K28Z032.datum522.translatedRoot
  t1 := Elkies28.K28Z032.datum523.translatedRoot
  t2 := Elkies28.K28Z032.datum524.translatedRoot
  exponent := Elkies28.K28Z032.datum522.exponent
  root0 := Elkies28.K28Z032.datum522.root
  root1 := Elkies28.K28Z032.datum523.root
  root2 := Elkies28.K28Z032.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79939, by decide⟩ ⟨79940, by decide⟩ ⟨79941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146998) = [(79939, 2), (79940, 2), (79941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum522 (mem399 Elkies28.K28Z032.datum522 hm0) ⟨79939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum523 (mem399 Elkies28.K28Z032.datum523 hm1) ⟨79940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum524 (mem399 Elkies28.K28Z032.datum524 hm2) ⟨79941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146998

namespace Row146999
local instance : Fact (Nat.Prime 1020979) := ⟨Elkies28.K28Z032.datum525.prime⟩
noncomputable def split : SplitData 1020979 where
  t0 := Elkies28.K28Z032.datum525.translatedRoot
  t1 := Elkies28.K28Z032.datum526.translatedRoot
  t2 := Elkies28.K28Z032.datum527.translatedRoot
  exponent := Elkies28.K28Z032.datum525.exponent
  root0 := Elkies28.K28Z032.datum525.root
  root1 := Elkies28.K28Z032.datum526.root
  root2 := Elkies28.K28Z032.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79942, by decide⟩ ⟨79943, by decide⟩ ⟨79944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146999) = [(79942, 2), (79943, 2), (79944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum525 (mem399 Elkies28.K28Z032.datum525 hm0) ⟨79942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum526 (mem399 Elkies28.K28Z032.datum526 hm1) ⟨79943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum527 (mem399 Elkies28.K28Z032.datum527 hm2) ⟨79944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146999

namespace Row147000
local instance : Fact (Nat.Prime 1021001) := ⟨Elkies28.K28Z032.datum531.prime⟩
noncomputable def split : SplitData 1021001 where
  t0 := Elkies28.K28Z032.datum531.translatedRoot
  t1 := Elkies28.K28Z032.datum532.translatedRoot
  t2 := Elkies28.K28Z032.datum533.translatedRoot
  exponent := Elkies28.K28Z032.datum531.exponent
  root0 := Elkies28.K28Z032.datum531.root
  root1 := Elkies28.K28Z032.datum532.root
  root2 := Elkies28.K28Z032.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79948, by decide⟩ ⟨79949, by decide⟩ ⟨79950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147000) = [(79948, 2), (79949, 2), (79950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum531 (mem399 Elkies28.K28Z032.datum531 hm0) ⟨79948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum532 (mem399 Elkies28.K28Z032.datum532 hm1) ⟨79949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum533 (mem399 Elkies28.K28Z032.datum533 hm2) ⟨79950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147000

namespace Row147001
local instance : Fact (Nat.Prime 1021159) := ⟨Elkies28.K28Z032.datum540.prime⟩
noncomputable def split : SplitData 1021159 where
  t0 := Elkies28.K28Z032.datum540.translatedRoot
  t1 := Elkies28.K28Z032.datum541.translatedRoot
  t2 := Elkies28.K28Z032.datum542.translatedRoot
  exponent := Elkies28.K28Z032.datum540.exponent
  root0 := Elkies28.K28Z032.datum540.root
  root1 := Elkies28.K28Z032.datum541.root
  root2 := Elkies28.K28Z032.datum542.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79957, by decide⟩ ⟨79958, by decide⟩ ⟨79959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147001) = [(79957, 2), (79958, 2), (79959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum540 (mem399 Elkies28.K28Z032.datum540 hm0) ⟨79957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum541 (mem399 Elkies28.K28Z032.datum541 hm1) ⟨79958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum542 (mem399 Elkies28.K28Z032.datum542 hm2) ⟨79959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147001

namespace Row147002
local instance : Fact (Nat.Prime 1021183) := ⟨Elkies28.K28Z032.datum543.prime⟩
noncomputable def split : SplitData 1021183 where
  t0 := Elkies28.K28Z032.datum543.translatedRoot
  t1 := Elkies28.K28Z032.datum544.translatedRoot
  t2 := Elkies28.K28Z032.datum545.translatedRoot
  exponent := Elkies28.K28Z032.datum543.exponent
  root0 := Elkies28.K28Z032.datum543.root
  root1 := Elkies28.K28Z032.datum544.root
  root2 := Elkies28.K28Z032.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79960, by decide⟩ ⟨79961, by decide⟩ ⟨79962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147002) = [(79960, 2), (79961, 2), (79962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum543 (mem399 Elkies28.K28Z032.datum543 hm0) ⟨79960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum544 (mem399 Elkies28.K28Z032.datum544 hm1) ⟨79961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum545 (mem399 Elkies28.K28Z032.datum545 hm2) ⟨79962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147002

namespace Row147003
local instance : Fact (Nat.Prime 1021199) := ⟨Elkies28.K28Z032.datum546.prime⟩
noncomputable def split : SplitData 1021199 where
  t0 := Elkies28.K28Z032.datum546.translatedRoot
  t1 := Elkies28.K28Z032.datum547.translatedRoot
  t2 := Elkies28.K28Z032.datum548.translatedRoot
  exponent := Elkies28.K28Z032.datum546.exponent
  root0 := Elkies28.K28Z032.datum546.root
  root1 := Elkies28.K28Z032.datum547.root
  root2 := Elkies28.K28Z032.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79963, by decide⟩ ⟨79964, by decide⟩ ⟨79965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147003) = [(79963, 2), (79964, 2), (79965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum546 (mem399 Elkies28.K28Z032.datum546 hm0) ⟨79963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum547 (mem399 Elkies28.K28Z032.datum547 hm1) ⟨79964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum548 (mem399 Elkies28.K28Z032.datum548 hm2) ⟨79965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147003

namespace Row147004
local instance : Fact (Nat.Prime 1021253) := ⟨Elkies28.K28Z032.datum550.prime⟩
noncomputable def split : SplitData 1021253 where
  t0 := Elkies28.K28Z032.datum550.translatedRoot
  t1 := Elkies28.K28Z032.datum551.translatedRoot
  t2 := Elkies28.K28Z032.datum552.translatedRoot
  exponent := Elkies28.K28Z032.datum550.exponent
  root0 := Elkies28.K28Z032.datum550.root
  root1 := Elkies28.K28Z032.datum551.root
  root2 := Elkies28.K28Z032.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79967, by decide⟩ ⟨79968, by decide⟩ ⟨79969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147004) = [(79967, 2), (79968, 2), (79969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum550 (mem399 Elkies28.K28Z032.datum550 hm0) ⟨79967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum551 (mem399 Elkies28.K28Z032.datum551 hm1) ⟨79968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum552 (mem399 Elkies28.K28Z032.datum552 hm2) ⟨79969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147004

namespace Row147005
local instance : Fact (Nat.Prime 1021259) := ⟨Elkies28.K28Z032.datum553.prime⟩
noncomputable def split : SplitData 1021259 where
  t0 := Elkies28.K28Z032.datum553.translatedRoot
  t1 := Elkies28.K28Z032.datum554.translatedRoot
  t2 := Elkies28.K28Z032.datum555.translatedRoot
  exponent := Elkies28.K28Z032.datum553.exponent
  root0 := Elkies28.K28Z032.datum553.root
  root1 := Elkies28.K28Z032.datum554.root
  root2 := Elkies28.K28Z032.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79970, by decide⟩ ⟨79971, by decide⟩ ⟨79972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147005) = [(79970, 2), (79971, 2), (79972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum553 (mem399 Elkies28.K28Z032.datum553 hm0) ⟨79970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum554 (mem399 Elkies28.K28Z032.datum554 hm1) ⟨79971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum555 (mem399 Elkies28.K28Z032.datum555 hm2) ⟨79972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147005

namespace Row147006
local instance : Fact (Nat.Prime 1021291) := ⟨Elkies28.K28Z032.datum558.prime⟩
noncomputable def split : SplitData 1021291 where
  t0 := Elkies28.K28Z032.datum558.translatedRoot
  t1 := Elkies28.K28Z032.datum559.translatedRoot
  t2 := Elkies28.K28Z032.datum560.translatedRoot
  exponent := Elkies28.K28Z032.datum558.exponent
  root0 := Elkies28.K28Z032.datum558.root
  root1 := Elkies28.K28Z032.datum559.root
  root2 := Elkies28.K28Z032.datum560.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79975, by decide⟩ ⟨79976, by decide⟩ ⟨79977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147006) = [(79975, 2), (79976, 2), (79977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum558 (mem399 Elkies28.K28Z032.datum558 hm0) ⟨79975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum559 (mem399 Elkies28.K28Z032.datum559 hm1) ⟨79976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum560 (mem399 Elkies28.K28Z032.datum560 hm2) ⟨79977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147006

namespace Row147007
local instance : Fact (Nat.Prime 1021303) := ⟨Elkies28.K28Z032.datum562.prime⟩
noncomputable def split : SplitData 1021303 where
  t0 := Elkies28.K28Z032.datum562.translatedRoot
  t1 := Elkies28.K28Z032.datum563.translatedRoot
  t2 := Elkies28.K28Z032.datum564.translatedRoot
  exponent := Elkies28.K28Z032.datum562.exponent
  root0 := Elkies28.K28Z032.datum562.root
  root1 := Elkies28.K28Z032.datum563.root
  root2 := Elkies28.K28Z032.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79979, by decide⟩ ⟨79980, by decide⟩ ⟨79981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147007) = [(79979, 2), (79980, 2), (79981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum562 (mem399 Elkies28.K28Z032.datum562 hm0) ⟨79979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum563 (mem399 Elkies28.K28Z032.datum563 hm1) ⟨79980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum564 (mem399 Elkies28.K28Z032.datum564 hm2) ⟨79981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147007

namespace Row147008
local instance : Fact (Nat.Prime 1021457) := ⟨Elkies28.K28Z032.datum570.prime⟩
noncomputable def split : SplitData 1021457 where
  t0 := Elkies28.K28Z032.datum570.translatedRoot
  t1 := Elkies28.K28Z032.datum571.translatedRoot
  t2 := Elkies28.K28Z032.datum572.translatedRoot
  exponent := Elkies28.K28Z032.datum570.exponent
  root0 := Elkies28.K28Z032.datum570.root
  root1 := Elkies28.K28Z032.datum571.root
  root2 := Elkies28.K28Z032.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79987, by decide⟩ ⟨79988, by decide⟩ ⟨79989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147008) = [(79987, 2), (79988, 2), (79989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum570 (mem399 Elkies28.K28Z032.datum570 hm0) ⟨79987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum571 (mem399 Elkies28.K28Z032.datum571 hm1) ⟨79988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum572 (mem399 Elkies28.K28Z032.datum572 hm2) ⟨79989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147008

namespace Row147009
local instance : Fact (Nat.Prime 1021577) := ⟨Elkies28.K28Z032.datum577.prime⟩
noncomputable def split : SplitData 1021577 where
  t0 := Elkies28.K28Z032.datum577.translatedRoot
  t1 := Elkies28.K28Z032.datum578.translatedRoot
  t2 := Elkies28.K28Z032.datum579.translatedRoot
  exponent := Elkies28.K28Z032.datum577.exponent
  root0 := Elkies28.K28Z032.datum577.root
  root1 := Elkies28.K28Z032.datum578.root
  root2 := Elkies28.K28Z032.datum579.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79994, by decide⟩ ⟨79995, by decide⟩ ⟨79996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147009) = [(79994, 2), (79995, 2), (79996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum577 (mem399 Elkies28.K28Z032.datum577 hm0) ⟨79994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum578 (mem399 Elkies28.K28Z032.datum578 hm1) ⟨79995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum579 (mem399 Elkies28.K28Z032.datum579 hm2) ⟨79996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147009

namespace Row147010
local instance : Fact (Nat.Prime 1021627) := ⟨Elkies28.K28Z032.datum580.prime⟩
noncomputable def split : SplitData 1021627 where
  t0 := Elkies28.K28Z032.datum580.translatedRoot
  t1 := Elkies28.K28Z032.datum581.translatedRoot
  t2 := Elkies28.K28Z032.datum582.translatedRoot
  exponent := Elkies28.K28Z032.datum580.exponent
  root0 := Elkies28.K28Z032.datum580.root
  root1 := Elkies28.K28Z032.datum581.root
  root2 := Elkies28.K28Z032.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79997, by decide⟩ ⟨79998, by decide⟩ ⟨79999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147010) = [(79997, 2), (79998, 2), (79999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ Elkies28.K28C399.rawData := by simp [Elkies28.K28C399.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum580 (mem399 Elkies28.K28Z032.datum580 hm0) ⟨79997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum581 (mem399 Elkies28.K28Z032.datum581 hm1) ⟨79998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum582 (mem399 Elkies28.K28Z032.datum582 hm2) ⟨79999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147010

namespace Row147011
local instance : Fact (Nat.Prime 1021747) := ⟨Elkies28.K28Z032.datum587.prime⟩
noncomputable def split : SplitData 1021747 where
  t0 := Elkies28.K28Z032.datum587.translatedRoot
  t1 := Elkies28.K28Z032.datum588.translatedRoot
  t2 := Elkies28.K28Z032.datum589.translatedRoot
  exponent := Elkies28.K28Z032.datum587.exponent
  root0 := Elkies28.K28Z032.datum587.root
  root1 := Elkies28.K28Z032.datum588.root
  root2 := Elkies28.K28Z032.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80004, by decide⟩ ⟨80005, by decide⟩ ⟨80006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147011) = [(80004, 2), (80005, 2), (80006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum587 (mem400 Elkies28.K28Z032.datum587 hm0) ⟨80004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum588 (mem400 Elkies28.K28Z032.datum588 hm1) ⟨80005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum589 (mem400 Elkies28.K28Z032.datum589 hm2) ⟨80006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147011

namespace Row147012
local instance : Fact (Nat.Prime 1021777) := ⟨Elkies28.K28Z032.datum592.prime⟩
noncomputable def split : SplitData 1021777 where
  t0 := Elkies28.K28Z032.datum592.translatedRoot
  t1 := Elkies28.K28Z032.datum593.translatedRoot
  t2 := Elkies28.K28Z032.datum594.translatedRoot
  exponent := Elkies28.K28Z032.datum592.exponent
  root0 := Elkies28.K28Z032.datum592.root
  root1 := Elkies28.K28Z032.datum593.root
  root2 := Elkies28.K28Z032.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80009, by decide⟩ ⟨80010, by decide⟩ ⟨80011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147012) = [(80009, 2), (80010, 2), (80011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum592 (mem400 Elkies28.K28Z032.datum592 hm0) ⟨80009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum593 (mem400 Elkies28.K28Z032.datum593 hm1) ⟨80010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum594 (mem400 Elkies28.K28Z032.datum594 hm2) ⟨80011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147012

namespace Row147013
local instance : Fact (Nat.Prime 1021793) := ⟨Elkies28.K28Z032.datum595.prime⟩
noncomputable def split : SplitData 1021793 where
  t0 := Elkies28.K28Z032.datum595.translatedRoot
  t1 := Elkies28.K28Z032.datum596.translatedRoot
  t2 := Elkies28.K28Z032.datum597.translatedRoot
  exponent := Elkies28.K28Z032.datum595.exponent
  root0 := Elkies28.K28Z032.datum595.root
  root1 := Elkies28.K28Z032.datum596.root
  root2 := Elkies28.K28Z032.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80012, by decide⟩ ⟨80013, by decide⟩ ⟨80014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147013) = [(80012, 2), (80013, 2), (80014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum595 (mem400 Elkies28.K28Z032.datum595 hm0) ⟨80012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum596 (mem400 Elkies28.K28Z032.datum596 hm1) ⟨80013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum597 (mem400 Elkies28.K28Z032.datum597 hm2) ⟨80014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147013

namespace Row147014
local instance : Fact (Nat.Prime 1021907) := ⟨Elkies28.K28Z032.datum601.prime⟩
noncomputable def split : SplitData 1021907 where
  t0 := Elkies28.K28Z032.datum601.translatedRoot
  t1 := Elkies28.K28Z032.datum602.translatedRoot
  t2 := Elkies28.K28Z032.datum603.translatedRoot
  exponent := Elkies28.K28Z032.datum601.exponent
  root0 := Elkies28.K28Z032.datum601.root
  root1 := Elkies28.K28Z032.datum602.root
  root2 := Elkies28.K28Z032.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80018, by decide⟩ ⟨80019, by decide⟩ ⟨80020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147014) = [(80018, 2), (80019, 2), (80020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum601 (mem400 Elkies28.K28Z032.datum601 hm0) ⟨80018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum602 (mem400 Elkies28.K28Z032.datum602 hm1) ⟨80019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum603 (mem400 Elkies28.K28Z032.datum603 hm2) ⟨80020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147014

namespace Row147015
local instance : Fact (Nat.Prime 1022059) := ⟨Elkies28.K28Z032.datum610.prime⟩
noncomputable def split : SplitData 1022059 where
  t0 := Elkies28.K28Z032.datum610.translatedRoot
  t1 := Elkies28.K28Z032.datum611.translatedRoot
  t2 := Elkies28.K28Z032.datum612.translatedRoot
  exponent := Elkies28.K28Z032.datum610.exponent
  root0 := Elkies28.K28Z032.datum610.root
  root1 := Elkies28.K28Z032.datum611.root
  root2 := Elkies28.K28Z032.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80027, by decide⟩ ⟨80028, by decide⟩ ⟨80029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147015) = [(80027, 2), (80028, 2), (80029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum610 (mem400 Elkies28.K28Z032.datum610 hm0) ⟨80027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum611 (mem400 Elkies28.K28Z032.datum611 hm1) ⟨80028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum612 (mem400 Elkies28.K28Z032.datum612 hm2) ⟨80029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147015

namespace Row147016
local instance : Fact (Nat.Prime 1022179) := ⟨Elkies28.K28Z032.datum619.prime⟩
noncomputable def split : SplitData 1022179 where
  t0 := Elkies28.K28Z032.datum619.translatedRoot
  t1 := Elkies28.K28Z032.datum620.translatedRoot
  t2 := Elkies28.K28Z032.datum621.translatedRoot
  exponent := Elkies28.K28Z032.datum619.exponent
  root0 := Elkies28.K28Z032.datum619.root
  root1 := Elkies28.K28Z032.datum620.root
  root2 := Elkies28.K28Z032.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80036, by decide⟩ ⟨80037, by decide⟩ ⟨80038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147016) = [(80036, 2), (80037, 2), (80038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum619 (mem400 Elkies28.K28Z032.datum619 hm0) ⟨80036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum620 (mem400 Elkies28.K28Z032.datum620 hm1) ⟨80037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum621 (mem400 Elkies28.K28Z032.datum621 hm2) ⟨80038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147016

namespace Row147017
local instance : Fact (Nat.Prime 1022303) := ⟨Elkies28.K28Z032.datum630.prime⟩
noncomputable def split : SplitData 1022303 where
  t0 := Elkies28.K28Z032.datum630.translatedRoot
  t1 := Elkies28.K28Z032.datum631.translatedRoot
  t2 := Elkies28.K28Z032.datum632.translatedRoot
  exponent := Elkies28.K28Z032.datum630.exponent
  root0 := Elkies28.K28Z032.datum630.root
  root1 := Elkies28.K28Z032.datum631.root
  root2 := Elkies28.K28Z032.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80047, by decide⟩ ⟨80048, by decide⟩ ⟨80049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147017) = [(80047, 2), (80048, 2), (80049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum630 (mem400 Elkies28.K28Z032.datum630 hm0) ⟨80047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum631 (mem400 Elkies28.K28Z032.datum631 hm1) ⟨80048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum632 (mem400 Elkies28.K28Z032.datum632 hm2) ⟨80049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147017

namespace Row147018
local instance : Fact (Nat.Prime 1022341) := ⟨Elkies28.K28Z032.datum633.prime⟩
noncomputable def split : SplitData 1022341 where
  t0 := Elkies28.K28Z032.datum633.translatedRoot
  t1 := Elkies28.K28Z032.datum634.translatedRoot
  t2 := Elkies28.K28Z032.datum635.translatedRoot
  exponent := Elkies28.K28Z032.datum633.exponent
  root0 := Elkies28.K28Z032.datum633.root
  root1 := Elkies28.K28Z032.datum634.root
  root2 := Elkies28.K28Z032.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80050, by decide⟩ ⟨80051, by decide⟩ ⟨80052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147018) = [(80050, 2), (80051, 2), (80052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum633 (mem400 Elkies28.K28Z032.datum633 hm0) ⟨80050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum634 (mem400 Elkies28.K28Z032.datum634 hm1) ⟨80051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum635 (mem400 Elkies28.K28Z032.datum635 hm2) ⟨80052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147018

namespace Row147019
local instance : Fact (Nat.Prime 1022507) := ⟨Elkies28.K28Z032.datum643.prime⟩
noncomputable def split : SplitData 1022507 where
  t0 := Elkies28.K28Z032.datum643.translatedRoot
  t1 := Elkies28.K28Z032.datum644.translatedRoot
  t2 := Elkies28.K28Z032.datum645.translatedRoot
  exponent := Elkies28.K28Z032.datum643.exponent
  root0 := Elkies28.K28Z032.datum643.root
  root1 := Elkies28.K28Z032.datum644.root
  root2 := Elkies28.K28Z032.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80060, by decide⟩ ⟨80061, by decide⟩ ⟨80062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147019) = [(80060, 2), (80061, 2), (80062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum643 (mem400 Elkies28.K28Z032.datum643 hm0) ⟨80060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum644 (mem400 Elkies28.K28Z032.datum644 hm1) ⟨80061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum645 (mem400 Elkies28.K28Z032.datum645 hm2) ⟨80062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147019

namespace Row147020
local instance : Fact (Nat.Prime 1022629) := ⟨Elkies28.K28Z032.datum650.prime⟩
noncomputable def split : SplitData 1022629 where
  t0 := Elkies28.K28Z032.datum650.translatedRoot
  t1 := Elkies28.K28Z032.datum651.translatedRoot
  t2 := Elkies28.K28Z032.datum652.translatedRoot
  exponent := Elkies28.K28Z032.datum650.exponent
  root0 := Elkies28.K28Z032.datum650.root
  root1 := Elkies28.K28Z032.datum651.root
  root2 := Elkies28.K28Z032.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80067, by decide⟩ ⟨80068, by decide⟩ ⟨80069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147020) = [(80067, 2), (80068, 2), (80069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum650 (mem400 Elkies28.K28Z032.datum650 hm0) ⟨80067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum651 (mem400 Elkies28.K28Z032.datum651 hm1) ⟨80068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum652 (mem400 Elkies28.K28Z032.datum652 hm2) ⟨80069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147020

namespace Row147021
local instance : Fact (Nat.Prime 1022677) := ⟨Elkies28.K28Z032.datum655.prime⟩
noncomputable def split : SplitData 1022677 where
  t0 := Elkies28.K28Z032.datum655.translatedRoot
  t1 := Elkies28.K28Z032.datum656.translatedRoot
  t2 := Elkies28.K28Z032.datum657.translatedRoot
  exponent := Elkies28.K28Z032.datum655.exponent
  root0 := Elkies28.K28Z032.datum655.root
  root1 := Elkies28.K28Z032.datum656.root
  root2 := Elkies28.K28Z032.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80072, by decide⟩ ⟨80073, by decide⟩ ⟨80074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147021) = [(80072, 2), (80073, 2), (80074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum655 (mem400 Elkies28.K28Z032.datum655 hm0) ⟨80072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum656 (mem400 Elkies28.K28Z032.datum656 hm1) ⟨80073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum657 (mem400 Elkies28.K28Z032.datum657 hm2) ⟨80074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147021

namespace Row147022
local instance : Fact (Nat.Prime 1022683) := ⟨Elkies28.K28Z032.datum658.prime⟩
noncomputable def split : SplitData 1022683 where
  t0 := Elkies28.K28Z032.datum658.translatedRoot
  t1 := Elkies28.K28Z032.datum659.translatedRoot
  t2 := Elkies28.K28Z032.datum660.translatedRoot
  exponent := Elkies28.K28Z032.datum658.exponent
  root0 := Elkies28.K28Z032.datum658.root
  root1 := Elkies28.K28Z032.datum659.root
  root2 := Elkies28.K28Z032.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80075, by decide⟩ ⟨80076, by decide⟩ ⟨80077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147022) = [(80075, 2), (80076, 2), (80077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum658 (mem400 Elkies28.K28Z032.datum658 hm0) ⟨80075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum659 (mem400 Elkies28.K28Z032.datum659 hm1) ⟨80076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum660 (mem400 Elkies28.K28Z032.datum660 hm2) ⟨80077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147022

namespace Row147023
local instance : Fact (Nat.Prime 1022797) := ⟨Elkies28.K28Z032.datum665.prime⟩
noncomputable def split : SplitData 1022797 where
  t0 := Elkies28.K28Z032.datum665.translatedRoot
  t1 := Elkies28.K28Z032.datum666.translatedRoot
  t2 := Elkies28.K28Z032.datum667.translatedRoot
  exponent := Elkies28.K28Z032.datum665.exponent
  root0 := Elkies28.K28Z032.datum665.root
  root1 := Elkies28.K28Z032.datum666.root
  root2 := Elkies28.K28Z032.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80082, by decide⟩ ⟨80083, by decide⟩ ⟨80084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147023) = [(80082, 2), (80083, 2), (80084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum665 (mem400 Elkies28.K28Z032.datum665 hm0) ⟨80082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum666 (mem400 Elkies28.K28Z032.datum666 hm1) ⟨80083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum667 (mem400 Elkies28.K28Z032.datum667 hm2) ⟨80084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147023

namespace Row147024
local instance : Fact (Nat.Prime 1022849) := ⟨Elkies28.K28Z032.datum670.prime⟩
noncomputable def split : SplitData 1022849 where
  t0 := Elkies28.K28Z032.datum670.translatedRoot
  t1 := Elkies28.K28Z032.datum671.translatedRoot
  t2 := Elkies28.K28Z032.datum672.translatedRoot
  exponent := Elkies28.K28Z032.datum670.exponent
  root0 := Elkies28.K28Z032.datum670.root
  root1 := Elkies28.K28Z032.datum671.root
  root2 := Elkies28.K28Z032.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80087, by decide⟩ ⟨80088, by decide⟩ ⟨80089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147024) = [(80087, 2), (80088, 2), (80089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum670 (mem400 Elkies28.K28Z032.datum670 hm0) ⟨80087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum671 (mem400 Elkies28.K28Z032.datum671 hm1) ⟨80088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum672 (mem400 Elkies28.K28Z032.datum672 hm2) ⟨80089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147024

namespace Row147025
local instance : Fact (Nat.Prime 1022869) := ⟨Elkies28.K28Z032.datum673.prime⟩
noncomputable def split : SplitData 1022869 where
  t0 := Elkies28.K28Z032.datum673.translatedRoot
  t1 := Elkies28.K28Z032.datum674.translatedRoot
  t2 := Elkies28.K28Z032.datum675.translatedRoot
  exponent := Elkies28.K28Z032.datum673.exponent
  root0 := Elkies28.K28Z032.datum673.root
  root1 := Elkies28.K28Z032.datum674.root
  root2 := Elkies28.K28Z032.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80090, by decide⟩ ⟨80091, by decide⟩ ⟨80092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147025) = [(80090, 2), (80091, 2), (80092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum673 (mem400 Elkies28.K28Z032.datum673 hm0) ⟨80090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum674 (mem400 Elkies28.K28Z032.datum674 hm1) ⟨80091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum675 (mem400 Elkies28.K28Z032.datum675 hm2) ⟨80092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147025

namespace Row147026
local instance : Fact (Nat.Prime 1022881) := ⟨Elkies28.K28Z032.datum676.prime⟩
noncomputable def split : SplitData 1022881 where
  t0 := Elkies28.K28Z032.datum676.translatedRoot
  t1 := Elkies28.K28Z032.datum677.translatedRoot
  t2 := Elkies28.K28Z032.datum678.translatedRoot
  exponent := Elkies28.K28Z032.datum676.exponent
  root0 := Elkies28.K28Z032.datum676.root
  root1 := Elkies28.K28Z032.datum677.root
  root2 := Elkies28.K28Z032.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80093, by decide⟩ ⟨80094, by decide⟩ ⟨80095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147026) = [(80093, 2), (80094, 2), (80095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum676 (mem400 Elkies28.K28Z032.datum676 hm0) ⟨80093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum677 (mem400 Elkies28.K28Z032.datum677 hm1) ⟨80094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum678 (mem400 Elkies28.K28Z032.datum678 hm2) ⟨80095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147026

namespace Row147027
local instance : Fact (Nat.Prime 1022963) := ⟨Elkies28.K28Z032.datum681.prime⟩
noncomputable def split : SplitData 1022963 where
  t0 := Elkies28.K28Z032.datum681.translatedRoot
  t1 := Elkies28.K28Z032.datum682.translatedRoot
  t2 := Elkies28.K28Z032.datum683.translatedRoot
  exponent := Elkies28.K28Z032.datum681.exponent
  root0 := Elkies28.K28Z032.datum681.root
  root1 := Elkies28.K28Z032.datum682.root
  root2 := Elkies28.K28Z032.datum683.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80098, by decide⟩ ⟨80099, by decide⟩ ⟨80100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147027) = [(80098, 2), (80099, 2), (80100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum681 (mem400 Elkies28.K28Z032.datum681 hm0) ⟨80098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum682 (mem400 Elkies28.K28Z032.datum682 hm1) ⟨80099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum683 (mem400 Elkies28.K28Z032.datum683 hm2) ⟨80100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147027

namespace Row147028
local instance : Fact (Nat.Prime 1022977) := ⟨Elkies28.K28Z032.datum684.prime⟩
noncomputable def split : SplitData 1022977 where
  t0 := Elkies28.K28Z032.datum684.translatedRoot
  t1 := Elkies28.K28Z032.datum685.translatedRoot
  t2 := Elkies28.K28Z032.datum686.translatedRoot
  exponent := Elkies28.K28Z032.datum684.exponent
  root0 := Elkies28.K28Z032.datum684.root
  root1 := Elkies28.K28Z032.datum685.root
  root2 := Elkies28.K28Z032.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80101, by decide⟩ ⟨80102, by decide⟩ ⟨80103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147028) = [(80101, 2), (80102, 2), (80103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum684 (mem400 Elkies28.K28Z032.datum684 hm0) ⟨80101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum685 (mem400 Elkies28.K28Z032.datum685 hm1) ⟨80102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum686 (mem400 Elkies28.K28Z032.datum686 hm2) ⟨80103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147028

namespace Row147029
local instance : Fact (Nat.Prime 1022981) := ⟨Elkies28.K28Z032.datum687.prime⟩
noncomputable def split : SplitData 1022981 where
  t0 := Elkies28.K28Z032.datum687.translatedRoot
  t1 := Elkies28.K28Z032.datum688.translatedRoot
  t2 := Elkies28.K28Z032.datum689.translatedRoot
  exponent := Elkies28.K28Z032.datum687.exponent
  root0 := Elkies28.K28Z032.datum687.root
  root1 := Elkies28.K28Z032.datum688.root
  root2 := Elkies28.K28Z032.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80104, by decide⟩ ⟨80105, by decide⟩ ⟨80106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147029) = [(80104, 2), (80105, 2), (80106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum687 (mem400 Elkies28.K28Z032.datum687 hm0) ⟨80104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum688 (mem400 Elkies28.K28Z032.datum688 hm1) ⟨80105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum689 (mem400 Elkies28.K28Z032.datum689 hm2) ⟨80106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147029

namespace Row147030
local instance : Fact (Nat.Prime 1023041) := ⟨Elkies28.K28Z032.datum691.prime⟩
noncomputable def split : SplitData 1023041 where
  t0 := Elkies28.K28Z032.datum691.translatedRoot
  t1 := Elkies28.K28Z032.datum692.translatedRoot
  t2 := Elkies28.K28Z032.datum693.translatedRoot
  exponent := Elkies28.K28Z032.datum691.exponent
  root0 := Elkies28.K28Z032.datum691.root
  root1 := Elkies28.K28Z032.datum692.root
  root2 := Elkies28.K28Z032.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80108, by decide⟩ ⟨80109, by decide⟩ ⟨80110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147030) = [(80108, 2), (80109, 2), (80110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum691 (mem400 Elkies28.K28Z032.datum691 hm0) ⟨80108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum692 (mem400 Elkies28.K28Z032.datum692 hm1) ⟨80109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum693 (mem400 Elkies28.K28Z032.datum693 hm2) ⟨80110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147030

namespace Row147031
local instance : Fact (Nat.Prime 1023101) := ⟨Elkies28.K28Z032.datum697.prime⟩
noncomputable def split : SplitData 1023101 where
  t0 := Elkies28.K28Z032.datum697.translatedRoot
  t1 := Elkies28.K28Z032.datum698.translatedRoot
  t2 := Elkies28.K28Z032.datum699.translatedRoot
  exponent := Elkies28.K28Z032.datum697.exponent
  root0 := Elkies28.K28Z032.datum697.root
  root1 := Elkies28.K28Z032.datum698.root
  root2 := Elkies28.K28Z032.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80114, by decide⟩ ⟨80115, by decide⟩ ⟨80116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147031) = [(80114, 2), (80115, 2), (80116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum697 (mem400 Elkies28.K28Z032.datum697 hm0) ⟨80114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum698 (mem400 Elkies28.K28Z032.datum698 hm1) ⟨80115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum699 (mem400 Elkies28.K28Z032.datum699 hm2) ⟨80116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147031

namespace Row147032
local instance : Fact (Nat.Prime 1023163) := ⟨Elkies28.K28Z032.datum701.prime⟩
noncomputable def split : SplitData 1023163 where
  t0 := Elkies28.K28Z032.datum701.translatedRoot
  t1 := Elkies28.K28Z032.datum702.translatedRoot
  t2 := Elkies28.K28Z032.datum703.translatedRoot
  exponent := Elkies28.K28Z032.datum701.exponent
  root0 := Elkies28.K28Z032.datum701.root
  root1 := Elkies28.K28Z032.datum702.root
  root2 := Elkies28.K28Z032.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80118, by decide⟩ ⟨80119, by decide⟩ ⟨80120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147032) = [(80118, 2), (80119, 2), (80120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum701 (mem400 Elkies28.K28Z032.datum701 hm0) ⟨80118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum702 (mem400 Elkies28.K28Z032.datum702 hm1) ⟨80119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum703 (mem400 Elkies28.K28Z032.datum703 hm2) ⟨80120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147032

namespace Row147033
local instance : Fact (Nat.Prime 1023173) := ⟨Elkies28.K28Z032.datum705.prime⟩
noncomputable def split : SplitData 1023173 where
  t0 := Elkies28.K28Z032.datum705.translatedRoot
  t1 := Elkies28.K28Z032.datum706.translatedRoot
  t2 := Elkies28.K28Z032.datum707.translatedRoot
  exponent := Elkies28.K28Z032.datum705.exponent
  root0 := Elkies28.K28Z032.datum705.root
  root1 := Elkies28.K28Z032.datum706.root
  root2 := Elkies28.K28Z032.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80122, by decide⟩ ⟨80123, by decide⟩ ⟨80124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147033) = [(80122, 2), (80123, 2), (80124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum705 (mem400 Elkies28.K28Z032.datum705 hm0) ⟨80122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum706 (mem400 Elkies28.K28Z032.datum706 hm1) ⟨80123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum707 (mem400 Elkies28.K28Z032.datum707 hm2) ⟨80124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147033

namespace Row147034
local instance : Fact (Nat.Prime 1023203) := ⟨Elkies28.K28Z032.datum709.prime⟩
noncomputable def split : SplitData 1023203 where
  t0 := Elkies28.K28Z032.datum709.translatedRoot
  t1 := Elkies28.K28Z032.datum710.translatedRoot
  t2 := Elkies28.K28Z032.datum711.translatedRoot
  exponent := Elkies28.K28Z032.datum709.exponent
  root0 := Elkies28.K28Z032.datum709.root
  root1 := Elkies28.K28Z032.datum710.root
  root2 := Elkies28.K28Z032.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80126, by decide⟩ ⟨80127, by decide⟩ ⟨80128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147034) = [(80126, 2), (80127, 2), (80128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum709 (mem400 Elkies28.K28Z032.datum709 hm0) ⟨80126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum710 (mem400 Elkies28.K28Z032.datum710 hm1) ⟨80127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum711 (mem400 Elkies28.K28Z032.datum711 hm2) ⟨80128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147034

namespace Row147035
local instance : Fact (Nat.Prime 1023257) := ⟨Elkies28.K28Z032.datum712.prime⟩
noncomputable def split : SplitData 1023257 where
  t0 := Elkies28.K28Z032.datum712.translatedRoot
  t1 := Elkies28.K28Z032.datum713.translatedRoot
  t2 := Elkies28.K28Z032.datum714.translatedRoot
  exponent := Elkies28.K28Z032.datum712.exponent
  root0 := Elkies28.K28Z032.datum712.root
  root1 := Elkies28.K28Z032.datum713.root
  root2 := Elkies28.K28Z032.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80129, by decide⟩ ⟨80130, by decide⟩ ⟨80131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147035) = [(80129, 2), (80130, 2), (80131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum712 (mem400 Elkies28.K28Z032.datum712 hm0) ⟨80129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum713 (mem400 Elkies28.K28Z032.datum713 hm1) ⟨80130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum714 (mem400 Elkies28.K28Z032.datum714 hm2) ⟨80131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147035

namespace Row147036
local instance : Fact (Nat.Prime 1023311) := ⟨Elkies28.K28Z032.datum719.prime⟩
noncomputable def split : SplitData 1023311 where
  t0 := Elkies28.K28Z032.datum719.translatedRoot
  t1 := Elkies28.K28Z032.datum720.translatedRoot
  t2 := Elkies28.K28Z032.datum721.translatedRoot
  exponent := Elkies28.K28Z032.datum719.exponent
  root0 := Elkies28.K28Z032.datum719.root
  root1 := Elkies28.K28Z032.datum720.root
  root2 := Elkies28.K28Z032.datum721.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80136, by decide⟩ ⟨80137, by decide⟩ ⟨80138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147036) = [(80136, 2), (80137, 2), (80138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum719 (mem400 Elkies28.K28Z032.datum719 hm0) ⟨80136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum720 (mem400 Elkies28.K28Z032.datum720 hm1) ⟨80137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum721 (mem400 Elkies28.K28Z032.datum721 hm2) ⟨80138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147036

namespace Row147037
local instance : Fact (Nat.Prime 1023353) := ⟨Elkies28.K28Z032.datum725.prime⟩
noncomputable def split : SplitData 1023353 where
  t0 := Elkies28.K28Z032.datum725.translatedRoot
  t1 := Elkies28.K28Z032.datum726.translatedRoot
  t2 := Elkies28.K28Z032.datum727.translatedRoot
  exponent := Elkies28.K28Z032.datum725.exponent
  root0 := Elkies28.K28Z032.datum725.root
  root1 := Elkies28.K28Z032.datum726.root
  root2 := Elkies28.K28Z032.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80142, by decide⟩ ⟨80143, by decide⟩ ⟨80144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147037) = [(80142, 2), (80143, 2), (80144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum725 (mem400 Elkies28.K28Z032.datum725 hm0) ⟨80142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum726 (mem400 Elkies28.K28Z032.datum726 hm1) ⟨80143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum727 (mem400 Elkies28.K28Z032.datum727 hm2) ⟨80144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147037

namespace Row147038
local instance : Fact (Nat.Prime 1023367) := ⟨Elkies28.K28Z032.datum728.prime⟩
noncomputable def split : SplitData 1023367 where
  t0 := Elkies28.K28Z032.datum728.translatedRoot
  t1 := Elkies28.K28Z032.datum729.translatedRoot
  t2 := Elkies28.K28Z032.datum730.translatedRoot
  exponent := Elkies28.K28Z032.datum728.exponent
  root0 := Elkies28.K28Z032.datum728.root
  root1 := Elkies28.K28Z032.datum729.root
  root2 := Elkies28.K28Z032.datum730.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80145, by decide⟩ ⟨80146, by decide⟩ ⟨80147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147038) = [(80145, 2), (80146, 2), (80147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum728 (mem400 Elkies28.K28Z032.datum728 hm0) ⟨80145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum729 (mem400 Elkies28.K28Z032.datum729 hm1) ⟨80146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum730 (mem400 Elkies28.K28Z032.datum730 hm2) ⟨80147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147038

namespace Row147039
local instance : Fact (Nat.Prime 1023731) := ⟨Elkies28.K28Z032.datum743.prime⟩
noncomputable def split : SplitData 1023731 where
  t0 := Elkies28.K28Z032.datum743.translatedRoot
  t1 := Elkies28.K28Z032.datum744.translatedRoot
  t2 := Elkies28.K28Z032.datum745.translatedRoot
  exponent := Elkies28.K28Z032.datum743.exponent
  root0 := Elkies28.K28Z032.datum743.root
  root1 := Elkies28.K28Z032.datum744.root
  root2 := Elkies28.K28Z032.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80160, by decide⟩ ⟨80161, by decide⟩ ⟨80162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147039) = [(80160, 2), (80161, 2), (80162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum743 (mem400 Elkies28.K28Z032.datum743 hm0) ⟨80160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum744 (mem400 Elkies28.K28Z032.datum744 hm1) ⟨80161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum745 (mem400 Elkies28.K28Z032.datum745 hm2) ⟨80162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147039

namespace Row147040
local instance : Fact (Nat.Prime 1023751) := ⟨Elkies28.K28Z032.datum747.prime⟩
noncomputable def split : SplitData 1023751 where
  t0 := Elkies28.K28Z032.datum747.translatedRoot
  t1 := Elkies28.K28Z032.datum748.translatedRoot
  t2 := Elkies28.K28Z032.datum749.translatedRoot
  exponent := Elkies28.K28Z032.datum747.exponent
  root0 := Elkies28.K28Z032.datum747.root
  root1 := Elkies28.K28Z032.datum748.root
  root2 := Elkies28.K28Z032.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80164, by decide⟩ ⟨80165, by decide⟩ ⟨80166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147040) = [(80164, 2), (80165, 2), (80166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum747 (mem400 Elkies28.K28Z032.datum747 hm0) ⟨80164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum748 (mem400 Elkies28.K28Z032.datum748 hm1) ⟨80165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum749 (mem400 Elkies28.K28Z032.datum749 hm2) ⟨80166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147040

namespace Row147041
local instance : Fact (Nat.Prime 1023949) := ⟨Elkies28.K28Z032.datum756.prime⟩
noncomputable def split : SplitData 1023949 where
  t0 := Elkies28.K28Z032.datum756.translatedRoot
  t1 := Elkies28.K28Z032.datum757.translatedRoot
  t2 := Elkies28.K28Z032.datum758.translatedRoot
  exponent := Elkies28.K28Z032.datum756.exponent
  root0 := Elkies28.K28Z032.datum756.root
  root1 := Elkies28.K28Z032.datum757.root
  root2 := Elkies28.K28Z032.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80173, by decide⟩ ⟨80174, by decide⟩ ⟨80175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147041) = [(80173, 2), (80174, 2), (80175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum756 (mem400 Elkies28.K28Z032.datum756 hm0) ⟨80173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum757 (mem400 Elkies28.K28Z032.datum757 hm1) ⟨80174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum758 (mem400 Elkies28.K28Z032.datum758 hm2) ⟨80175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147041

namespace Row147042
local instance : Fact (Nat.Prime 1024021) := ⟨Elkies28.K28Z032.datum761.prime⟩
noncomputable def split : SplitData 1024021 where
  t0 := Elkies28.K28Z032.datum761.translatedRoot
  t1 := Elkies28.K28Z032.datum762.translatedRoot
  t2 := Elkies28.K28Z032.datum763.translatedRoot
  exponent := Elkies28.K28Z032.datum761.exponent
  root0 := Elkies28.K28Z032.datum761.root
  root1 := Elkies28.K28Z032.datum762.root
  root2 := Elkies28.K28Z032.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80178, by decide⟩ ⟨80179, by decide⟩ ⟨80180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147042) = [(80178, 2), (80179, 2), (80180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum761 (mem400 Elkies28.K28Z032.datum761 hm0) ⟨80178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum762 (mem400 Elkies28.K28Z032.datum762 hm1) ⟨80179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum763 (mem400 Elkies28.K28Z032.datum763 hm2) ⟨80180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147042

namespace Row147043
local instance : Fact (Nat.Prime 1024103) := ⟨Elkies28.K28Z032.datum769.prime⟩
noncomputable def split : SplitData 1024103 where
  t0 := Elkies28.K28Z032.datum769.translatedRoot
  t1 := Elkies28.K28Z032.datum770.translatedRoot
  t2 := Elkies28.K28Z032.datum771.translatedRoot
  exponent := Elkies28.K28Z032.datum769.exponent
  root0 := Elkies28.K28Z032.datum769.root
  root1 := Elkies28.K28Z032.datum770.root
  root2 := Elkies28.K28Z032.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80186, by decide⟩ ⟨80187, by decide⟩ ⟨80188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147043) = [(80186, 2), (80187, 2), (80188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum769 (mem400 Elkies28.K28Z032.datum769 hm0) ⟨80186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum770 (mem400 Elkies28.K28Z032.datum770 hm1) ⟨80187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum771 (mem400 Elkies28.K28Z032.datum771 hm2) ⟨80188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147043

namespace Row147044
local instance : Fact (Nat.Prime 1024159) := ⟨Elkies28.K28Z032.datum773.prime⟩
noncomputable def split : SplitData 1024159 where
  t0 := Elkies28.K28Z032.datum773.translatedRoot
  t1 := Elkies28.K28Z032.datum774.translatedRoot
  t2 := Elkies28.K28Z032.datum775.translatedRoot
  exponent := Elkies28.K28Z032.datum773.exponent
  root0 := Elkies28.K28Z032.datum773.root
  root1 := Elkies28.K28Z032.datum774.root
  root2 := Elkies28.K28Z032.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80190, by decide⟩ ⟨80191, by decide⟩ ⟨80192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147044) = [(80190, 2), (80191, 2), (80192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum773 (mem400 Elkies28.K28Z032.datum773 hm0) ⟨80190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum774 (mem400 Elkies28.K28Z032.datum774 hm1) ⟨80191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum775 (mem400 Elkies28.K28Z032.datum775 hm2) ⟨80192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147044

namespace Row147045
local instance : Fact (Nat.Prime 1024277) := ⟨Elkies28.K28Z032.datum780.prime⟩
noncomputable def split : SplitData 1024277 where
  t0 := Elkies28.K28Z032.datum780.translatedRoot
  t1 := Elkies28.K28Z032.datum781.translatedRoot
  t2 := Elkies28.K28Z032.datum782.translatedRoot
  exponent := Elkies28.K28Z032.datum780.exponent
  root0 := Elkies28.K28Z032.datum780.root
  root1 := Elkies28.K28Z032.datum781.root
  root2 := Elkies28.K28Z032.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80197, by decide⟩ ⟨80198, by decide⟩ ⟨80199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147045) = [(80197, 2), (80198, 2), (80199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ Elkies28.K28C400.rawData := by simp [Elkies28.K28C400.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum780 (mem400 Elkies28.K28Z032.datum780 hm0) ⟨80197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum781 (mem400 Elkies28.K28Z032.datum781 hm1) ⟨80198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum782 (mem400 Elkies28.K28Z032.datum782 hm2) ⟨80199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147045

namespace Row147046
local instance : Fact (Nat.Prime 1024523) := ⟨Elkies28.K28Z032.datum792.prime⟩
noncomputable def split : SplitData 1024523 where
  t0 := Elkies28.K28Z032.datum792.translatedRoot
  t1 := Elkies28.K28Z032.datum793.translatedRoot
  t2 := Elkies28.K28Z032.datum794.translatedRoot
  exponent := Elkies28.K28Z032.datum792.exponent
  root0 := Elkies28.K28Z032.datum792.root
  root1 := Elkies28.K28Z032.datum793.root
  root2 := Elkies28.K28Z032.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80209, by decide⟩ ⟨80210, by decide⟩ ⟨80211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147046) = [(80209, 2), (80210, 2), (80211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum792 (mem401 Elkies28.K28Z032.datum792 hm0) ⟨80209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum793 (mem401 Elkies28.K28Z032.datum793 hm1) ⟨80210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum794 (mem401 Elkies28.K28Z032.datum794 hm2) ⟨80211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147046

namespace Row147047
local instance : Fact (Nat.Prime 1024559) := ⟨Elkies28.K28Z032.datum796.prime⟩
noncomputable def split : SplitData 1024559 where
  t0 := Elkies28.K28Z032.datum796.translatedRoot
  t1 := Elkies28.K28Z032.datum797.translatedRoot
  t2 := Elkies28.K28Z032.datum798.translatedRoot
  exponent := Elkies28.K28Z032.datum796.exponent
  root0 := Elkies28.K28Z032.datum796.root
  root1 := Elkies28.K28Z032.datum797.root
  root2 := Elkies28.K28Z032.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80213, by decide⟩ ⟨80214, by decide⟩ ⟨80215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147047) = [(80213, 2), (80214, 2), (80215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum796 (mem401 Elkies28.K28Z032.datum796 hm0) ⟨80213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum797 (mem401 Elkies28.K28Z032.datum797 hm1) ⟨80214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum798 (mem401 Elkies28.K28Z032.datum798 hm2) ⟨80215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147047

def part000 : List (Fin 149155) := [rowFin 146948, rowFin 146949, rowFin 146950, rowFin 146951, rowFin 146952, rowFin 146953, rowFin 146954, rowFin 146955, rowFin 146956, rowFin 146957]

def part001 : List (Fin 149155) := [rowFin 146958, rowFin 146959, rowFin 146960, rowFin 146961, rowFin 146962, rowFin 146963, rowFin 146964, rowFin 146965, rowFin 146966, rowFin 146967]

def part002 : List (Fin 149155) := [rowFin 146968, rowFin 146969, rowFin 146970, rowFin 146971, rowFin 146972, rowFin 146973, rowFin 146974, rowFin 146975, rowFin 146976, rowFin 146977]

def part003 : List (Fin 149155) := [rowFin 146978, rowFin 146979, rowFin 146980, rowFin 146981, rowFin 146982, rowFin 146983, rowFin 146984, rowFin 146985, rowFin 146986, rowFin 146987]

def part004 : List (Fin 149155) := [rowFin 146988, rowFin 146989, rowFin 146990, rowFin 146991, rowFin 146992, rowFin 146993, rowFin 146994, rowFin 146995, rowFin 146996, rowFin 146997]

def part005 : List (Fin 149155) := [rowFin 146998, rowFin 146999, rowFin 147000, rowFin 147001, rowFin 147002, rowFin 147003, rowFin 147004, rowFin 147005, rowFin 147006, rowFin 147007]

def part006 : List (Fin 149155) := [rowFin 147008, rowFin 147009, rowFin 147010, rowFin 147011, rowFin 147012, rowFin 147013, rowFin 147014, rowFin 147015, rowFin 147016, rowFin 147017]

def part007 : List (Fin 149155) := [rowFin 147018, rowFin 147019, rowFin 147020, rowFin 147021, rowFin 147022, rowFin 147023, rowFin 147024, rowFin 147025, rowFin 147026, rowFin 147027]

def part008 : List (Fin 149155) := [rowFin 147028, rowFin 147029, rowFin 147030, rowFin 147031, rowFin 147032, rowFin 147033, rowFin 147034, rowFin 147035, rowFin 147036, rowFin 147037]

def part009 : List (Fin 149155) := [rowFin 147038, rowFin 147039, rowFin 147040, rowFin 147041, rowFin 147042, rowFin 147043, rowFin 147044, rowFin 147045, rowFin 147046, rowFin 147047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146948.done (And.intro Row146949.done (And.intro Row146950.done (And.intro Row146951.done (And.intro Row146952.done (And.intro Row146953.done (And.intro Row146954.done (And.intro Row146955.done (And.intro Row146956.done (Row146957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146958.done (And.intro Row146959.done (And.intro Row146960.done (And.intro Row146961.done (And.intro Row146962.done (And.intro Row146963.done (And.intro Row146964.done (And.intro Row146965.done (And.intro Row146966.done (Row146967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146968.done (And.intro Row146969.done (And.intro Row146970.done (And.intro Row146971.done (And.intro Row146972.done (And.intro Row146973.done (And.intro Row146974.done (And.intro Row146975.done (And.intro Row146976.done (Row146977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146978.done (And.intro Row146979.done (And.intro Row146980.done (And.intro Row146981.done (And.intro Row146982.done (And.intro Row146983.done (And.intro Row146984.done (And.intro Row146985.done (And.intro Row146986.done (Row146987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146988.done (And.intro Row146989.done (And.intro Row146990.done (And.intro Row146991.done (And.intro Row146992.done (And.intro Row146993.done (And.intro Row146994.done (And.intro Row146995.done (And.intro Row146996.done (Row146997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146998.done (And.intro Row146999.done (And.intro Row147000.done (And.intro Row147001.done (And.intro Row147002.done (And.intro Row147003.done (And.intro Row147004.done (And.intro Row147005.done (And.intro Row147006.done (Row147007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147008.done (And.intro Row147009.done (And.intro Row147010.done (And.intro Row147011.done (And.intro Row147012.done (And.intro Row147013.done (And.intro Row147014.done (And.intro Row147015.done (And.intro Row147016.done (Row147017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147018.done (And.intro Row147019.done (And.intro Row147020.done (And.intro Row147021.done (And.intro Row147022.done (And.intro Row147023.done (And.intro Row147024.done (And.intro Row147025.done (And.intro Row147026.done (Row147027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147028.done (And.intro Row147029.done (And.intro Row147030.done (And.intro Row147031.done (And.intro Row147032.done (And.intro Row147033.done (And.intro Row147034.done (And.intro Row147035.done (And.intro Row147036.done (Row147037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147038.done (And.intro Row147039.done (And.intro Row147040.done (And.intro Row147041.done (And.intro Row147042.done (And.intro Row147043.done (And.intro Row147044.done (And.intro Row147045.done (And.intro Row147046.done (Row147047.done)))))))))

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
end Elkies28.ScalarShards.G134
