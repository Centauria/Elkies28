import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z030

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G131
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem388 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C388.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem389 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C389.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem390 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C390.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem391 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C391.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row146648
local instance : Fact (Nat.Prime 990323) := ⟨Elkies28.K28Z030.datum362.prime⟩
noncomputable def split : SplitData 990323 where
  t0 := Elkies28.K28Z030.datum362.translatedRoot
  t1 := Elkies28.K28Z030.datum363.translatedRoot
  t2 := Elkies28.K28Z030.datum364.translatedRoot
  exponent := Elkies28.K28Z030.datum362.exponent
  root0 := Elkies28.K28Z030.datum362.root
  root1 := Elkies28.K28Z030.datum363.root
  root2 := Elkies28.K28Z030.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77779, by decide⟩ ⟨77780, by decide⟩ ⟨77781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146648) = [(77779, 2), (77780, 2), (77781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum362 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum363 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum364 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum362 (mem388 Elkies28.K28Z030.datum362 hm0) ⟨77779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum363 (mem388 Elkies28.K28Z030.datum363 hm1) ⟨77780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum364 (mem388 Elkies28.K28Z030.datum364 hm2) ⟨77781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146648

namespace Row146649
local instance : Fact (Nat.Prime 990377) := ⟨Elkies28.K28Z030.datum368.prime⟩
noncomputable def split : SplitData 990377 where
  t0 := Elkies28.K28Z030.datum368.translatedRoot
  t1 := Elkies28.K28Z030.datum369.translatedRoot
  t2 := Elkies28.K28Z030.datum370.translatedRoot
  exponent := Elkies28.K28Z030.datum368.exponent
  root0 := Elkies28.K28Z030.datum368.root
  root1 := Elkies28.K28Z030.datum369.root
  root2 := Elkies28.K28Z030.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77785, by decide⟩ ⟨77786, by decide⟩ ⟨77787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146649) = [(77785, 2), (77786, 2), (77787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum368 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum369 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum370 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum368 (mem388 Elkies28.K28Z030.datum368 hm0) ⟨77785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum369 (mem388 Elkies28.K28Z030.datum369 hm1) ⟨77786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum370 (mem388 Elkies28.K28Z030.datum370 hm2) ⟨77787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146649

namespace Row146650
local instance : Fact (Nat.Prime 990389) := ⟨Elkies28.K28Z030.datum372.prime⟩
noncomputable def split : SplitData 990389 where
  t0 := Elkies28.K28Z030.datum372.translatedRoot
  t1 := Elkies28.K28Z030.datum373.translatedRoot
  t2 := Elkies28.K28Z030.datum374.translatedRoot
  exponent := Elkies28.K28Z030.datum372.exponent
  root0 := Elkies28.K28Z030.datum372.root
  root1 := Elkies28.K28Z030.datum373.root
  root2 := Elkies28.K28Z030.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77789, by decide⟩ ⟨77790, by decide⟩ ⟨77791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146650) = [(77789, 2), (77790, 2), (77791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum372 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum373 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum374 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum372 (mem388 Elkies28.K28Z030.datum372 hm0) ⟨77789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum373 (mem388 Elkies28.K28Z030.datum373 hm1) ⟨77790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum374 (mem388 Elkies28.K28Z030.datum374 hm2) ⟨77791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146650

namespace Row146651
local instance : Fact (Nat.Prime 990487) := ⟨Elkies28.K28Z030.datum376.prime⟩
noncomputable def split : SplitData 990487 where
  t0 := Elkies28.K28Z030.datum376.translatedRoot
  t1 := Elkies28.K28Z030.datum377.translatedRoot
  t2 := Elkies28.K28Z030.datum378.translatedRoot
  exponent := Elkies28.K28Z030.datum376.exponent
  root0 := Elkies28.K28Z030.datum376.root
  root1 := Elkies28.K28Z030.datum377.root
  root2 := Elkies28.K28Z030.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77793, by decide⟩ ⟨77794, by decide⟩ ⟨77795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146651) = [(77793, 2), (77794, 2), (77795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum376 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum377 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum378 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum376 (mem388 Elkies28.K28Z030.datum376 hm0) ⟨77793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum377 (mem388 Elkies28.K28Z030.datum377 hm1) ⟨77794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum378 (mem388 Elkies28.K28Z030.datum378 hm2) ⟨77795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146651

namespace Row146652
local instance : Fact (Nat.Prime 990503) := ⟨Elkies28.K28Z030.datum379.prime⟩
noncomputable def split : SplitData 990503 where
  t0 := Elkies28.K28Z030.datum379.translatedRoot
  t1 := Elkies28.K28Z030.datum380.translatedRoot
  t2 := Elkies28.K28Z030.datum381.translatedRoot
  exponent := Elkies28.K28Z030.datum379.exponent
  root0 := Elkies28.K28Z030.datum379.root
  root1 := Elkies28.K28Z030.datum380.root
  root2 := Elkies28.K28Z030.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77796, by decide⟩ ⟨77797, by decide⟩ ⟨77798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146652) = [(77796, 2), (77797, 2), (77798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum379 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum380 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum381 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum379 (mem388 Elkies28.K28Z030.datum379 hm0) ⟨77796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum380 (mem388 Elkies28.K28Z030.datum380 hm1) ⟨77797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum381 (mem388 Elkies28.K28Z030.datum381 hm2) ⟨77798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146652

namespace Row146653
local instance : Fact (Nat.Prime 990797) := ⟨Elkies28.K28Z030.datum394.prime⟩
noncomputable def split : SplitData 990797 where
  t0 := Elkies28.K28Z030.datum394.translatedRoot
  t1 := Elkies28.K28Z030.datum395.translatedRoot
  t2 := Elkies28.K28Z030.datum396.translatedRoot
  exponent := Elkies28.K28Z030.datum394.exponent
  root0 := Elkies28.K28Z030.datum394.root
  root1 := Elkies28.K28Z030.datum395.root
  root2 := Elkies28.K28Z030.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77811, by decide⟩ ⟨77812, by decide⟩ ⟨77813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146653) = [(77811, 2), (77812, 2), (77813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum394 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum395 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum396 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum394 (mem389 Elkies28.K28Z030.datum394 hm0) ⟨77811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum395 (mem389 Elkies28.K28Z030.datum395 hm1) ⟨77812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum396 (mem389 Elkies28.K28Z030.datum396 hm2) ⟨77813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146653

namespace Row146654
local instance : Fact (Nat.Prime 990799) := ⟨Elkies28.K28Z030.datum397.prime⟩
noncomputable def split : SplitData 990799 where
  t0 := Elkies28.K28Z030.datum397.translatedRoot
  t1 := Elkies28.K28Z030.datum398.translatedRoot
  t2 := Elkies28.K28Z030.datum399.translatedRoot
  exponent := Elkies28.K28Z030.datum397.exponent
  root0 := Elkies28.K28Z030.datum397.root
  root1 := Elkies28.K28Z030.datum398.root
  root2 := Elkies28.K28Z030.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77814, by decide⟩ ⟨77815, by decide⟩ ⟨77816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146654) = [(77814, 2), (77815, 2), (77816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum397 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum398 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum399 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum397 (mem389 Elkies28.K28Z030.datum397 hm0) ⟨77814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum398 (mem389 Elkies28.K28Z030.datum398 hm1) ⟨77815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum399 (mem389 Elkies28.K28Z030.datum399 hm2) ⟨77816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146654

namespace Row146655
local instance : Fact (Nat.Prime 990917) := ⟨Elkies28.K28Z030.datum405.prime⟩
noncomputable def split : SplitData 990917 where
  t0 := Elkies28.K28Z030.datum405.translatedRoot
  t1 := Elkies28.K28Z030.datum406.translatedRoot
  t2 := Elkies28.K28Z030.datum407.translatedRoot
  exponent := Elkies28.K28Z030.datum405.exponent
  root0 := Elkies28.K28Z030.datum405.root
  root1 := Elkies28.K28Z030.datum406.root
  root2 := Elkies28.K28Z030.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77822, by decide⟩ ⟨77823, by decide⟩ ⟨77824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146655) = [(77822, 2), (77823, 2), (77824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum405 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum406 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum407 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum405 (mem389 Elkies28.K28Z030.datum405 hm0) ⟨77822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum406 (mem389 Elkies28.K28Z030.datum406 hm1) ⟨77823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum407 (mem389 Elkies28.K28Z030.datum407 hm2) ⟨77824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146655

namespace Row146656
local instance : Fact (Nat.Prime 991037) := ⟨Elkies28.K28Z030.datum416.prime⟩
noncomputable def split : SplitData 991037 where
  t0 := Elkies28.K28Z030.datum416.translatedRoot
  t1 := Elkies28.K28Z030.datum417.translatedRoot
  t2 := Elkies28.K28Z030.datum418.translatedRoot
  exponent := Elkies28.K28Z030.datum416.exponent
  root0 := Elkies28.K28Z030.datum416.root
  root1 := Elkies28.K28Z030.datum417.root
  root2 := Elkies28.K28Z030.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77833, by decide⟩ ⟨77834, by decide⟩ ⟨77835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146656) = [(77833, 2), (77834, 2), (77835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum416 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum417 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum418 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum416 (mem389 Elkies28.K28Z030.datum416 hm0) ⟨77833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum417 (mem389 Elkies28.K28Z030.datum417 hm1) ⟨77834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum418 (mem389 Elkies28.K28Z030.datum418 hm2) ⟨77835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146656

namespace Row146657
local instance : Fact (Nat.Prime 991127) := ⟨Elkies28.K28Z030.datum422.prime⟩
noncomputable def split : SplitData 991127 where
  t0 := Elkies28.K28Z030.datum422.translatedRoot
  t1 := Elkies28.K28Z030.datum423.translatedRoot
  t2 := Elkies28.K28Z030.datum424.translatedRoot
  exponent := Elkies28.K28Z030.datum422.exponent
  root0 := Elkies28.K28Z030.datum422.root
  root1 := Elkies28.K28Z030.datum423.root
  root2 := Elkies28.K28Z030.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77839, by decide⟩ ⟨77840, by decide⟩ ⟨77841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146657) = [(77839, 2), (77840, 2), (77841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum422 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum423 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum424 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum422 (mem389 Elkies28.K28Z030.datum422 hm0) ⟨77839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum423 (mem389 Elkies28.K28Z030.datum423 hm1) ⟨77840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum424 (mem389 Elkies28.K28Z030.datum424 hm2) ⟨77841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146657

namespace Row146658
local instance : Fact (Nat.Prime 991129) := ⟨Elkies28.K28Z030.datum425.prime⟩
noncomputable def split : SplitData 991129 where
  t0 := Elkies28.K28Z030.datum425.translatedRoot
  t1 := Elkies28.K28Z030.datum426.translatedRoot
  t2 := Elkies28.K28Z030.datum427.translatedRoot
  exponent := Elkies28.K28Z030.datum425.exponent
  root0 := Elkies28.K28Z030.datum425.root
  root1 := Elkies28.K28Z030.datum426.root
  root2 := Elkies28.K28Z030.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77842, by decide⟩ ⟨77843, by decide⟩ ⟨77844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146658) = [(77842, 2), (77843, 2), (77844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum425 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum426 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum427 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum425 (mem389 Elkies28.K28Z030.datum425 hm0) ⟨77842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum426 (mem389 Elkies28.K28Z030.datum426 hm1) ⟨77843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum427 (mem389 Elkies28.K28Z030.datum427 hm2) ⟨77844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146658

namespace Row146659
local instance : Fact (Nat.Prime 991223) := ⟨Elkies28.K28Z030.datum431.prime⟩
noncomputable def split : SplitData 991223 where
  t0 := Elkies28.K28Z030.datum431.translatedRoot
  t1 := Elkies28.K28Z030.datum432.translatedRoot
  t2 := Elkies28.K28Z030.datum433.translatedRoot
  exponent := Elkies28.K28Z030.datum431.exponent
  root0 := Elkies28.K28Z030.datum431.root
  root1 := Elkies28.K28Z030.datum432.root
  root2 := Elkies28.K28Z030.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77848, by decide⟩ ⟨77849, by decide⟩ ⟨77850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146659) = [(77848, 2), (77849, 2), (77850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum431 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum432 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum433 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum431 (mem389 Elkies28.K28Z030.datum431 hm0) ⟨77848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum432 (mem389 Elkies28.K28Z030.datum432 hm1) ⟨77849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum433 (mem389 Elkies28.K28Z030.datum433 hm2) ⟨77850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146659

namespace Row146660
local instance : Fact (Nat.Prime 991261) := ⟨Elkies28.K28Z030.datum435.prime⟩
noncomputable def split : SplitData 991261 where
  t0 := Elkies28.K28Z030.datum435.translatedRoot
  t1 := Elkies28.K28Z030.datum436.translatedRoot
  t2 := Elkies28.K28Z030.datum437.translatedRoot
  exponent := Elkies28.K28Z030.datum435.exponent
  root0 := Elkies28.K28Z030.datum435.root
  root1 := Elkies28.K28Z030.datum436.root
  root2 := Elkies28.K28Z030.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77852, by decide⟩ ⟨77853, by decide⟩ ⟨77854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146660) = [(77852, 2), (77853, 2), (77854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum435 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum436 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum437 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum435 (mem389 Elkies28.K28Z030.datum435 hm0) ⟨77852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum436 (mem389 Elkies28.K28Z030.datum436 hm1) ⟨77853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum437 (mem389 Elkies28.K28Z030.datum437 hm2) ⟨77854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146660

namespace Row146661
local instance : Fact (Nat.Prime 991409) := ⟨Elkies28.K28Z030.datum442.prime⟩
noncomputable def split : SplitData 991409 where
  t0 := Elkies28.K28Z030.datum442.translatedRoot
  t1 := Elkies28.K28Z030.datum443.translatedRoot
  t2 := Elkies28.K28Z030.datum444.translatedRoot
  exponent := Elkies28.K28Z030.datum442.exponent
  root0 := Elkies28.K28Z030.datum442.root
  root1 := Elkies28.K28Z030.datum443.root
  root2 := Elkies28.K28Z030.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77859, by decide⟩ ⟨77860, by decide⟩ ⟨77861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146661) = [(77859, 2), (77860, 2), (77861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum442 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum443 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum444 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum442 (mem389 Elkies28.K28Z030.datum442 hm0) ⟨77859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum443 (mem389 Elkies28.K28Z030.datum443 hm1) ⟨77860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum444 (mem389 Elkies28.K28Z030.datum444 hm2) ⟨77861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146661

namespace Row146662
local instance : Fact (Nat.Prime 991429) := ⟨Elkies28.K28Z030.datum445.prime⟩
noncomputable def split : SplitData 991429 where
  t0 := Elkies28.K28Z030.datum445.translatedRoot
  t1 := Elkies28.K28Z030.datum446.translatedRoot
  t2 := Elkies28.K28Z030.datum447.translatedRoot
  exponent := Elkies28.K28Z030.datum445.exponent
  root0 := Elkies28.K28Z030.datum445.root
  root1 := Elkies28.K28Z030.datum446.root
  root2 := Elkies28.K28Z030.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77862, by decide⟩ ⟨77863, by decide⟩ ⟨77864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146662) = [(77862, 2), (77863, 2), (77864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum445 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum446 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum447 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum445 (mem389 Elkies28.K28Z030.datum445 hm0) ⟨77862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum446 (mem389 Elkies28.K28Z030.datum446 hm1) ⟨77863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum447 (mem389 Elkies28.K28Z030.datum447 hm2) ⟨77864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146662

namespace Row146663
local instance : Fact (Nat.Prime 991447) := ⟨Elkies28.K28Z030.datum448.prime⟩
noncomputable def split : SplitData 991447 where
  t0 := Elkies28.K28Z030.datum448.translatedRoot
  t1 := Elkies28.K28Z030.datum449.translatedRoot
  t2 := Elkies28.K28Z030.datum450.translatedRoot
  exponent := Elkies28.K28Z030.datum448.exponent
  root0 := Elkies28.K28Z030.datum448.root
  root1 := Elkies28.K28Z030.datum449.root
  root2 := Elkies28.K28Z030.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77865, by decide⟩ ⟨77866, by decide⟩ ⟨77867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146663) = [(77865, 2), (77866, 2), (77867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum448 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum449 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum450 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum448 (mem389 Elkies28.K28Z030.datum448 hm0) ⟨77865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum449 (mem389 Elkies28.K28Z030.datum449 hm1) ⟨77866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum450 (mem389 Elkies28.K28Z030.datum450 hm2) ⟨77867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146663

namespace Row146664
local instance : Fact (Nat.Prime 991547) := ⟨Elkies28.K28Z030.datum455.prime⟩
noncomputable def split : SplitData 991547 where
  t0 := Elkies28.K28Z030.datum455.translatedRoot
  t1 := Elkies28.K28Z030.datum456.translatedRoot
  t2 := Elkies28.K28Z030.datum457.translatedRoot
  exponent := Elkies28.K28Z030.datum455.exponent
  root0 := Elkies28.K28Z030.datum455.root
  root1 := Elkies28.K28Z030.datum456.root
  root2 := Elkies28.K28Z030.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77872, by decide⟩ ⟨77873, by decide⟩ ⟨77874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146664) = [(77872, 2), (77873, 2), (77874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum455 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum456 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum457 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum455 (mem389 Elkies28.K28Z030.datum455 hm0) ⟨77872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum456 (mem389 Elkies28.K28Z030.datum456 hm1) ⟨77873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum457 (mem389 Elkies28.K28Z030.datum457 hm2) ⟨77874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146664

namespace Row146665
local instance : Fact (Nat.Prime 991643) := ⟨Elkies28.K28Z030.datum462.prime⟩
noncomputable def split : SplitData 991643 where
  t0 := Elkies28.K28Z030.datum462.translatedRoot
  t1 := Elkies28.K28Z030.datum463.translatedRoot
  t2 := Elkies28.K28Z030.datum464.translatedRoot
  exponent := Elkies28.K28Z030.datum462.exponent
  root0 := Elkies28.K28Z030.datum462.root
  root1 := Elkies28.K28Z030.datum463.root
  root2 := Elkies28.K28Z030.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77879, by decide⟩ ⟨77880, by decide⟩ ⟨77881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146665) = [(77879, 2), (77880, 2), (77881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum462 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum463 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum464 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum462 (mem389 Elkies28.K28Z030.datum462 hm0) ⟨77879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum463 (mem389 Elkies28.K28Z030.datum463 hm1) ⟨77880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum464 (mem389 Elkies28.K28Z030.datum464 hm2) ⟨77881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146665

namespace Row146666
local instance : Fact (Nat.Prime 991811) := ⟨Elkies28.K28Z030.datum471.prime⟩
noncomputable def split : SplitData 991811 where
  t0 := Elkies28.K28Z030.datum471.translatedRoot
  t1 := Elkies28.K28Z030.datum472.translatedRoot
  t2 := Elkies28.K28Z030.datum473.translatedRoot
  exponent := Elkies28.K28Z030.datum471.exponent
  root0 := Elkies28.K28Z030.datum471.root
  root1 := Elkies28.K28Z030.datum472.root
  root2 := Elkies28.K28Z030.datum473.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77888, by decide⟩ ⟨77889, by decide⟩ ⟨77890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146666) = [(77888, 2), (77889, 2), (77890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum471 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum472 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum473 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum471 (mem389 Elkies28.K28Z030.datum471 hm0) ⟨77888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum472 (mem389 Elkies28.K28Z030.datum472 hm1) ⟨77889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum473 (mem389 Elkies28.K28Z030.datum473 hm2) ⟨77890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146666

namespace Row146667
local instance : Fact (Nat.Prime 991867) := ⟨Elkies28.K28Z030.datum474.prime⟩
noncomputable def split : SplitData 991867 where
  t0 := Elkies28.K28Z030.datum474.translatedRoot
  t1 := Elkies28.K28Z030.datum475.translatedRoot
  t2 := Elkies28.K28Z030.datum476.translatedRoot
  exponent := Elkies28.K28Z030.datum474.exponent
  root0 := Elkies28.K28Z030.datum474.root
  root1 := Elkies28.K28Z030.datum475.root
  root2 := Elkies28.K28Z030.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77891, by decide⟩ ⟨77892, by decide⟩ ⟨77893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146667) = [(77891, 2), (77892, 2), (77893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum474 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum475 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum476 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum474 (mem389 Elkies28.K28Z030.datum474 hm0) ⟨77891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum475 (mem389 Elkies28.K28Z030.datum475 hm1) ⟨77892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum476 (mem389 Elkies28.K28Z030.datum476 hm2) ⟨77893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146667

namespace Row146668
local instance : Fact (Nat.Prime 991973) := ⟨Elkies28.K28Z030.datum484.prime⟩
noncomputable def split : SplitData 991973 where
  t0 := Elkies28.K28Z030.datum484.translatedRoot
  t1 := Elkies28.K28Z030.datum485.translatedRoot
  t2 := Elkies28.K28Z030.datum486.translatedRoot
  exponent := Elkies28.K28Z030.datum484.exponent
  root0 := Elkies28.K28Z030.datum484.root
  root1 := Elkies28.K28Z030.datum485.root
  root2 := Elkies28.K28Z030.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77901, by decide⟩ ⟨77902, by decide⟩ ⟨77903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146668) = [(77901, 2), (77902, 2), (77903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum484 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum485 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum486 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum484 (mem389 Elkies28.K28Z030.datum484 hm0) ⟨77901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum485 (mem389 Elkies28.K28Z030.datum485 hm1) ⟨77902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum486 (mem389 Elkies28.K28Z030.datum486 hm2) ⟨77903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146668

namespace Row146669
local instance : Fact (Nat.Prime 991979) := ⟨Elkies28.K28Z030.datum487.prime⟩
noncomputable def split : SplitData 991979 where
  t0 := Elkies28.K28Z030.datum487.translatedRoot
  t1 := Elkies28.K28Z030.datum488.translatedRoot
  t2 := Elkies28.K28Z030.datum489.translatedRoot
  exponent := Elkies28.K28Z030.datum487.exponent
  root0 := Elkies28.K28Z030.datum487.root
  root1 := Elkies28.K28Z030.datum488.root
  root2 := Elkies28.K28Z030.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77904, by decide⟩ ⟨77905, by decide⟩ ⟨77906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146669) = [(77904, 2), (77905, 2), (77906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum487 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum488 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum489 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum487 (mem389 Elkies28.K28Z030.datum487 hm0) ⟨77904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum488 (mem389 Elkies28.K28Z030.datum488 hm1) ⟨77905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum489 (mem389 Elkies28.K28Z030.datum489 hm2) ⟨77906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146669

namespace Row146670
local instance : Fact (Nat.Prime 992141) := ⟨Elkies28.K28Z030.datum495.prime⟩
noncomputable def split : SplitData 992141 where
  t0 := Elkies28.K28Z030.datum495.translatedRoot
  t1 := Elkies28.K28Z030.datum496.translatedRoot
  t2 := Elkies28.K28Z030.datum497.translatedRoot
  exponent := Elkies28.K28Z030.datum495.exponent
  root0 := Elkies28.K28Z030.datum495.root
  root1 := Elkies28.K28Z030.datum496.root
  root2 := Elkies28.K28Z030.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77912, by decide⟩ ⟨77913, by decide⟩ ⟨77914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146670) = [(77912, 2), (77913, 2), (77914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum495 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum496 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum497 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum495 (mem389 Elkies28.K28Z030.datum495 hm0) ⟨77912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum496 (mem389 Elkies28.K28Z030.datum496 hm1) ⟨77913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum497 (mem389 Elkies28.K28Z030.datum497 hm2) ⟨77914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146670

namespace Row146671
local instance : Fact (Nat.Prime 992179) := ⟨Elkies28.K28Z030.datum499.prime⟩
noncomputable def split : SplitData 992179 where
  t0 := Elkies28.K28Z030.datum499.translatedRoot
  t1 := Elkies28.K28Z030.datum500.translatedRoot
  t2 := Elkies28.K28Z030.datum501.translatedRoot
  exponent := Elkies28.K28Z030.datum499.exponent
  root0 := Elkies28.K28Z030.datum499.root
  root1 := Elkies28.K28Z030.datum500.root
  root2 := Elkies28.K28Z030.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77916, by decide⟩ ⟨77917, by decide⟩ ⟨77918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146671) = [(77916, 2), (77917, 2), (77918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum499 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum500 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum501 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum499 (mem389 Elkies28.K28Z030.datum499 hm0) ⟨77916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum500 (mem389 Elkies28.K28Z030.datum500 hm1) ⟨77917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum501 (mem389 Elkies28.K28Z030.datum501 hm2) ⟨77918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146671

namespace Row146672
local instance : Fact (Nat.Prime 992249) := ⟨Elkies28.K28Z030.datum504.prime⟩
noncomputable def split : SplitData 992249 where
  t0 := Elkies28.K28Z030.datum504.translatedRoot
  t1 := Elkies28.K28Z030.datum505.translatedRoot
  t2 := Elkies28.K28Z030.datum506.translatedRoot
  exponent := Elkies28.K28Z030.datum504.exponent
  root0 := Elkies28.K28Z030.datum504.root
  root1 := Elkies28.K28Z030.datum505.root
  root2 := Elkies28.K28Z030.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77921, by decide⟩ ⟨77922, by decide⟩ ⟨77923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146672) = [(77921, 2), (77922, 2), (77923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum504 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum505 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum506 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum504 (mem389 Elkies28.K28Z030.datum504 hm0) ⟨77921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum505 (mem389 Elkies28.K28Z030.datum505 hm1) ⟨77922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum506 (mem389 Elkies28.K28Z030.datum506 hm2) ⟨77923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146672

namespace Row146673
local instance : Fact (Nat.Prime 992363) := ⟨Elkies28.K28Z030.datum510.prime⟩
noncomputable def split : SplitData 992363 where
  t0 := Elkies28.K28Z030.datum510.translatedRoot
  t1 := Elkies28.K28Z030.datum511.translatedRoot
  t2 := Elkies28.K28Z030.datum512.translatedRoot
  exponent := Elkies28.K28Z030.datum510.exponent
  root0 := Elkies28.K28Z030.datum510.root
  root1 := Elkies28.K28Z030.datum511.root
  root2 := Elkies28.K28Z030.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77927, by decide⟩ ⟨77928, by decide⟩ ⟨77929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146673) = [(77927, 2), (77928, 2), (77929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum510 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum511 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum512 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum510 (mem389 Elkies28.K28Z030.datum510 hm0) ⟨77927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum511 (mem389 Elkies28.K28Z030.datum511 hm1) ⟨77928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum512 (mem389 Elkies28.K28Z030.datum512 hm2) ⟨77929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146673

namespace Row146674
local instance : Fact (Nat.Prime 992393) := ⟨Elkies28.K28Z030.datum514.prime⟩
noncomputable def split : SplitData 992393 where
  t0 := Elkies28.K28Z030.datum514.translatedRoot
  t1 := Elkies28.K28Z030.datum515.translatedRoot
  t2 := Elkies28.K28Z030.datum516.translatedRoot
  exponent := Elkies28.K28Z030.datum514.exponent
  root0 := Elkies28.K28Z030.datum514.root
  root1 := Elkies28.K28Z030.datum515.root
  root2 := Elkies28.K28Z030.datum516.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77931, by decide⟩ ⟨77932, by decide⟩ ⟨77933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146674) = [(77931, 2), (77932, 2), (77933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum514 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum515 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum516 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum514 (mem389 Elkies28.K28Z030.datum514 hm0) ⟨77931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum515 (mem389 Elkies28.K28Z030.datum515 hm1) ⟨77932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum516 (mem389 Elkies28.K28Z030.datum516 hm2) ⟨77933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146674

namespace Row146675
local instance : Fact (Nat.Prime 992521) := ⟨Elkies28.K28Z030.datum522.prime⟩
noncomputable def split : SplitData 992521 where
  t0 := Elkies28.K28Z030.datum522.translatedRoot
  t1 := Elkies28.K28Z030.datum523.translatedRoot
  t2 := Elkies28.K28Z030.datum524.translatedRoot
  exponent := Elkies28.K28Z030.datum522.exponent
  root0 := Elkies28.K28Z030.datum522.root
  root1 := Elkies28.K28Z030.datum523.root
  root2 := Elkies28.K28Z030.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77939, by decide⟩ ⟨77940, by decide⟩ ⟨77941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146675) = [(77939, 2), (77940, 2), (77941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum522 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum523 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum524 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum522 (mem389 Elkies28.K28Z030.datum522 hm0) ⟨77939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum523 (mem389 Elkies28.K28Z030.datum523 hm1) ⟨77940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum524 (mem389 Elkies28.K28Z030.datum524 hm2) ⟨77941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146675

namespace Row146676
local instance : Fact (Nat.Prime 992561) := ⟨Elkies28.K28Z030.datum527.prime⟩
noncomputable def split : SplitData 992561 where
  t0 := Elkies28.K28Z030.datum527.translatedRoot
  t1 := Elkies28.K28Z030.datum528.translatedRoot
  t2 := Elkies28.K28Z030.datum529.translatedRoot
  exponent := Elkies28.K28Z030.datum527.exponent
  root0 := Elkies28.K28Z030.datum527.root
  root1 := Elkies28.K28Z030.datum528.root
  root2 := Elkies28.K28Z030.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77944, by decide⟩ ⟨77945, by decide⟩ ⟨77946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146676) = [(77944, 2), (77945, 2), (77946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum527 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum528 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum529 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum527 (mem389 Elkies28.K28Z030.datum527 hm0) ⟨77944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum528 (mem389 Elkies28.K28Z030.datum528 hm1) ⟨77945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum529 (mem389 Elkies28.K28Z030.datum529 hm2) ⟨77946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146676

namespace Row146677
local instance : Fact (Nat.Prime 992659) := ⟨Elkies28.K28Z030.datum531.prime⟩
noncomputable def split : SplitData 992659 where
  t0 := Elkies28.K28Z030.datum531.translatedRoot
  t1 := Elkies28.K28Z030.datum532.translatedRoot
  t2 := Elkies28.K28Z030.datum533.translatedRoot
  exponent := Elkies28.K28Z030.datum531.exponent
  root0 := Elkies28.K28Z030.datum531.root
  root1 := Elkies28.K28Z030.datum532.root
  root2 := Elkies28.K28Z030.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77948, by decide⟩ ⟨77949, by decide⟩ ⟨77950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146677) = [(77948, 2), (77949, 2), (77950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum531 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum532 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum533 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum531 (mem389 Elkies28.K28Z030.datum531 hm0) ⟨77948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum532 (mem389 Elkies28.K28Z030.datum532 hm1) ⟨77949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum533 (mem389 Elkies28.K28Z030.datum533 hm2) ⟨77950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146677

namespace Row146678
local instance : Fact (Nat.Prime 993323) := ⟨Elkies28.K28Z030.datum561.prime⟩
noncomputable def split : SplitData 993323 where
  t0 := Elkies28.K28Z030.datum561.translatedRoot
  t1 := Elkies28.K28Z030.datum562.translatedRoot
  t2 := Elkies28.K28Z030.datum563.translatedRoot
  exponent := Elkies28.K28Z030.datum561.exponent
  root0 := Elkies28.K28Z030.datum561.root
  root1 := Elkies28.K28Z030.datum562.root
  root2 := Elkies28.K28Z030.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77978, by decide⟩ ⟨77979, by decide⟩ ⟨77980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146678) = [(77978, 2), (77979, 2), (77980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum561 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum562 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum563 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum561 (mem389 Elkies28.K28Z030.datum561 hm0) ⟨77978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum562 (mem389 Elkies28.K28Z030.datum562 hm1) ⟨77979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum563 (mem389 Elkies28.K28Z030.datum563 hm2) ⟨77980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146678

namespace Row146679
local instance : Fact (Nat.Prime 993401) := ⟨Elkies28.K28Z030.datum567.prime⟩
noncomputable def split : SplitData 993401 where
  t0 := Elkies28.K28Z030.datum567.translatedRoot
  t1 := Elkies28.K28Z030.datum568.translatedRoot
  t2 := Elkies28.K28Z030.datum569.translatedRoot
  exponent := Elkies28.K28Z030.datum567.exponent
  root0 := Elkies28.K28Z030.datum567.root
  root1 := Elkies28.K28Z030.datum568.root
  root2 := Elkies28.K28Z030.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77984, by decide⟩ ⟨77985, by decide⟩ ⟨77986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146679) = [(77984, 2), (77985, 2), (77986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum567 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum568 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum569 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum567 (mem389 Elkies28.K28Z030.datum567 hm0) ⟨77984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum568 (mem389 Elkies28.K28Z030.datum568 hm1) ⟨77985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum569 (mem389 Elkies28.K28Z030.datum569 hm2) ⟨77986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146679

namespace Row146680
local instance : Fact (Nat.Prime 993527) := ⟨Elkies28.K28Z030.datum578.prime⟩
noncomputable def split : SplitData 993527 where
  t0 := Elkies28.K28Z030.datum578.translatedRoot
  t1 := Elkies28.K28Z030.datum579.translatedRoot
  t2 := Elkies28.K28Z030.datum580.translatedRoot
  exponent := Elkies28.K28Z030.datum578.exponent
  root0 := Elkies28.K28Z030.datum578.root
  root1 := Elkies28.K28Z030.datum579.root
  root2 := Elkies28.K28Z030.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77995, by decide⟩ ⟨77996, by decide⟩ ⟨77997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146680) = [(77995, 2), (77996, 2), (77997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum578 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum579 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum580 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum578 (mem389 Elkies28.K28Z030.datum578 hm0) ⟨77995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum579 (mem389 Elkies28.K28Z030.datum579 hm1) ⟨77996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum580 (mem389 Elkies28.K28Z030.datum580 hm2) ⟨77997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146680

namespace Row146681
local instance : Fact (Nat.Prime 993557) := ⟨Elkies28.K28Z030.datum582.prime⟩
noncomputable def split : SplitData 993557 where
  t0 := Elkies28.K28Z030.datum582.translatedRoot
  t1 := Elkies28.K28Z030.datum583.translatedRoot
  t2 := Elkies28.K28Z030.datum584.translatedRoot
  exponent := Elkies28.K28Z030.datum582.exponent
  root0 := Elkies28.K28Z030.datum582.root
  root1 := Elkies28.K28Z030.datum583.root
  root2 := Elkies28.K28Z030.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77999, by decide⟩ ⟨78000, by decide⟩ ⟨78001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146681) = [(77999, 2), (78000, 2), (78001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum582 ∈ Elkies28.K28C389.rawData := by simp [Elkies28.K28C389.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum583 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum584 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum582 (mem389 Elkies28.K28Z030.datum582 hm0) ⟨77999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum583 (mem390 Elkies28.K28Z030.datum583 hm1) ⟨78000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum584 (mem390 Elkies28.K28Z030.datum584 hm2) ⟨78001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146681

namespace Row146682
local instance : Fact (Nat.Prime 993589) := ⟨Elkies28.K28Z030.datum585.prime⟩
noncomputable def split : SplitData 993589 where
  t0 := Elkies28.K28Z030.datum585.translatedRoot
  t1 := Elkies28.K28Z030.datum586.translatedRoot
  t2 := Elkies28.K28Z030.datum587.translatedRoot
  exponent := Elkies28.K28Z030.datum585.exponent
  root0 := Elkies28.K28Z030.datum585.root
  root1 := Elkies28.K28Z030.datum586.root
  root2 := Elkies28.K28Z030.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78002, by decide⟩ ⟨78003, by decide⟩ ⟨78004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146682) = [(78002, 2), (78003, 2), (78004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum585 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum586 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum587 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum585 (mem390 Elkies28.K28Z030.datum585 hm0) ⟨78002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum586 (mem390 Elkies28.K28Z030.datum586 hm1) ⟨78003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum587 (mem390 Elkies28.K28Z030.datum587 hm2) ⟨78004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146682

namespace Row146683
local instance : Fact (Nat.Prime 993679) := ⟨Elkies28.K28Z030.datum590.prime⟩
noncomputable def split : SplitData 993679 where
  t0 := Elkies28.K28Z030.datum590.translatedRoot
  t1 := Elkies28.K28Z030.datum591.translatedRoot
  t2 := Elkies28.K28Z030.datum592.translatedRoot
  exponent := Elkies28.K28Z030.datum590.exponent
  root0 := Elkies28.K28Z030.datum590.root
  root1 := Elkies28.K28Z030.datum591.root
  root2 := Elkies28.K28Z030.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78007, by decide⟩ ⟨78008, by decide⟩ ⟨78009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146683) = [(78007, 2), (78008, 2), (78009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum590 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum591 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum592 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum590 (mem390 Elkies28.K28Z030.datum590 hm0) ⟨78007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum591 (mem390 Elkies28.K28Z030.datum591 hm1) ⟨78008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum592 (mem390 Elkies28.K28Z030.datum592 hm2) ⟨78009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146683

namespace Row146684
local instance : Fact (Nat.Prime 993703) := ⟨Elkies28.K28Z030.datum594.prime⟩
noncomputable def split : SplitData 993703 where
  t0 := Elkies28.K28Z030.datum594.translatedRoot
  t1 := Elkies28.K28Z030.datum595.translatedRoot
  t2 := Elkies28.K28Z030.datum596.translatedRoot
  exponent := Elkies28.K28Z030.datum594.exponent
  root0 := Elkies28.K28Z030.datum594.root
  root1 := Elkies28.K28Z030.datum595.root
  root2 := Elkies28.K28Z030.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78011, by decide⟩ ⟨78012, by decide⟩ ⟨78013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146684) = [(78011, 2), (78012, 2), (78013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum594 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum595 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum596 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum594 (mem390 Elkies28.K28Z030.datum594 hm0) ⟨78011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum595 (mem390 Elkies28.K28Z030.datum595 hm1) ⟨78012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum596 (mem390 Elkies28.K28Z030.datum596 hm2) ⟨78013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146684

namespace Row146685
local instance : Fact (Nat.Prime 993781) := ⟨Elkies28.K28Z030.datum598.prime⟩
noncomputable def split : SplitData 993781 where
  t0 := Elkies28.K28Z030.datum598.translatedRoot
  t1 := Elkies28.K28Z030.datum599.translatedRoot
  t2 := Elkies28.K28Z030.datum600.translatedRoot
  exponent := Elkies28.K28Z030.datum598.exponent
  root0 := Elkies28.K28Z030.datum598.root
  root1 := Elkies28.K28Z030.datum599.root
  root2 := Elkies28.K28Z030.datum600.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78015, by decide⟩ ⟨78016, by decide⟩ ⟨78017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146685) = [(78015, 2), (78016, 2), (78017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum598 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum599 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum600 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum598 (mem390 Elkies28.K28Z030.datum598 hm0) ⟨78015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum599 (mem390 Elkies28.K28Z030.datum599 hm1) ⟨78016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum600 (mem390 Elkies28.K28Z030.datum600 hm2) ⟨78017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146685

namespace Row146686
local instance : Fact (Nat.Prime 993869) := ⟨Elkies28.K28Z030.datum603.prime⟩
noncomputable def split : SplitData 993869 where
  t0 := Elkies28.K28Z030.datum603.translatedRoot
  t1 := Elkies28.K28Z030.datum604.translatedRoot
  t2 := Elkies28.K28Z030.datum605.translatedRoot
  exponent := Elkies28.K28Z030.datum603.exponent
  root0 := Elkies28.K28Z030.datum603.root
  root1 := Elkies28.K28Z030.datum604.root
  root2 := Elkies28.K28Z030.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78020, by decide⟩ ⟨78021, by decide⟩ ⟨78022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146686) = [(78020, 2), (78021, 2), (78022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum603 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum604 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum605 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum603 (mem390 Elkies28.K28Z030.datum603 hm0) ⟨78020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum604 (mem390 Elkies28.K28Z030.datum604 hm1) ⟨78021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum605 (mem390 Elkies28.K28Z030.datum605 hm2) ⟨78022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146686

namespace Row146687
local instance : Fact (Nat.Prime 993961) := ⟨Elkies28.K28Z030.datum610.prime⟩
noncomputable def split : SplitData 993961 where
  t0 := Elkies28.K28Z030.datum610.translatedRoot
  t1 := Elkies28.K28Z030.datum611.translatedRoot
  t2 := Elkies28.K28Z030.datum612.translatedRoot
  exponent := Elkies28.K28Z030.datum610.exponent
  root0 := Elkies28.K28Z030.datum610.root
  root1 := Elkies28.K28Z030.datum611.root
  root2 := Elkies28.K28Z030.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78027, by decide⟩ ⟨78028, by decide⟩ ⟨78029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146687) = [(78027, 2), (78028, 2), (78029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum610 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum611 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum612 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum610 (mem390 Elkies28.K28Z030.datum610 hm0) ⟨78027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum611 (mem390 Elkies28.K28Z030.datum611 hm1) ⟨78028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum612 (mem390 Elkies28.K28Z030.datum612 hm2) ⟨78029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146687

namespace Row146688
local instance : Fact (Nat.Prime 993997) := ⟨Elkies28.K28Z030.datum614.prime⟩
noncomputable def split : SplitData 993997 where
  t0 := Elkies28.K28Z030.datum614.translatedRoot
  t1 := Elkies28.K28Z030.datum615.translatedRoot
  t2 := Elkies28.K28Z030.datum616.translatedRoot
  exponent := Elkies28.K28Z030.datum614.exponent
  root0 := Elkies28.K28Z030.datum614.root
  root1 := Elkies28.K28Z030.datum615.root
  root2 := Elkies28.K28Z030.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78031, by decide⟩ ⟨78032, by decide⟩ ⟨78033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146688) = [(78031, 2), (78032, 2), (78033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum614 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum615 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum616 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum614 (mem390 Elkies28.K28Z030.datum614 hm0) ⟨78031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum615 (mem390 Elkies28.K28Z030.datum615 hm1) ⟨78032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum616 (mem390 Elkies28.K28Z030.datum616 hm2) ⟨78033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146688

namespace Row146689
local instance : Fact (Nat.Prime 994013) := ⟨Elkies28.K28Z030.datum617.prime⟩
noncomputable def split : SplitData 994013 where
  t0 := Elkies28.K28Z030.datum617.translatedRoot
  t1 := Elkies28.K28Z030.datum618.translatedRoot
  t2 := Elkies28.K28Z030.datum619.translatedRoot
  exponent := Elkies28.K28Z030.datum617.exponent
  root0 := Elkies28.K28Z030.datum617.root
  root1 := Elkies28.K28Z030.datum618.root
  root2 := Elkies28.K28Z030.datum619.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78034, by decide⟩ ⟨78035, by decide⟩ ⟨78036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146689) = [(78034, 2), (78035, 2), (78036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum617 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum618 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum619 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum617 (mem390 Elkies28.K28Z030.datum617 hm0) ⟨78034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum618 (mem390 Elkies28.K28Z030.datum618 hm1) ⟨78035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum619 (mem390 Elkies28.K28Z030.datum619 hm2) ⟨78036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146689

namespace Row146690
local instance : Fact (Nat.Prime 994087) := ⟨Elkies28.K28Z030.datum624.prime⟩
noncomputable def split : SplitData 994087 where
  t0 := Elkies28.K28Z030.datum624.translatedRoot
  t1 := Elkies28.K28Z030.datum625.translatedRoot
  t2 := Elkies28.K28Z030.datum626.translatedRoot
  exponent := Elkies28.K28Z030.datum624.exponent
  root0 := Elkies28.K28Z030.datum624.root
  root1 := Elkies28.K28Z030.datum625.root
  root2 := Elkies28.K28Z030.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78041, by decide⟩ ⟨78042, by decide⟩ ⟨78043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146690) = [(78041, 2), (78042, 2), (78043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum624 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum625 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum626 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum624 (mem390 Elkies28.K28Z030.datum624 hm0) ⟨78041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum625 (mem390 Elkies28.K28Z030.datum625 hm1) ⟨78042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum626 (mem390 Elkies28.K28Z030.datum626 hm2) ⟨78043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146690

namespace Row146691
local instance : Fact (Nat.Prime 994163) := ⟨Elkies28.K28Z030.datum629.prime⟩
noncomputable def split : SplitData 994163 where
  t0 := Elkies28.K28Z030.datum629.translatedRoot
  t1 := Elkies28.K28Z030.datum630.translatedRoot
  t2 := Elkies28.K28Z030.datum631.translatedRoot
  exponent := Elkies28.K28Z030.datum629.exponent
  root0 := Elkies28.K28Z030.datum629.root
  root1 := Elkies28.K28Z030.datum630.root
  root2 := Elkies28.K28Z030.datum631.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78046, by decide⟩ ⟨78047, by decide⟩ ⟨78048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146691) = [(78046, 2), (78047, 2), (78048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum629 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum630 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum631 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum629 (mem390 Elkies28.K28Z030.datum629 hm0) ⟨78046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum630 (mem390 Elkies28.K28Z030.datum630 hm1) ⟨78047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum631 (mem390 Elkies28.K28Z030.datum631 hm2) ⟨78048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146691

namespace Row146692
local instance : Fact (Nat.Prime 994237) := ⟨Elkies28.K28Z030.datum634.prime⟩
noncomputable def split : SplitData 994237 where
  t0 := Elkies28.K28Z030.datum634.translatedRoot
  t1 := Elkies28.K28Z030.datum635.translatedRoot
  t2 := Elkies28.K28Z030.datum636.translatedRoot
  exponent := Elkies28.K28Z030.datum634.exponent
  root0 := Elkies28.K28Z030.datum634.root
  root1 := Elkies28.K28Z030.datum635.root
  root2 := Elkies28.K28Z030.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78051, by decide⟩ ⟨78052, by decide⟩ ⟨78053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146692) = [(78051, 2), (78052, 2), (78053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum634 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum635 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum636 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum634 (mem390 Elkies28.K28Z030.datum634 hm0) ⟨78051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum635 (mem390 Elkies28.K28Z030.datum635 hm1) ⟨78052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum636 (mem390 Elkies28.K28Z030.datum636 hm2) ⟨78053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146692

namespace Row146693
local instance : Fact (Nat.Prime 994321) := ⟨Elkies28.K28Z030.datum639.prime⟩
noncomputable def split : SplitData 994321 where
  t0 := Elkies28.K28Z030.datum639.translatedRoot
  t1 := Elkies28.K28Z030.datum640.translatedRoot
  t2 := Elkies28.K28Z030.datum641.translatedRoot
  exponent := Elkies28.K28Z030.datum639.exponent
  root0 := Elkies28.K28Z030.datum639.root
  root1 := Elkies28.K28Z030.datum640.root
  root2 := Elkies28.K28Z030.datum641.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78056, by decide⟩ ⟨78057, by decide⟩ ⟨78058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146693) = [(78056, 2), (78057, 2), (78058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum639 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum640 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum641 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum639 (mem390 Elkies28.K28Z030.datum639 hm0) ⟨78056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum640 (mem390 Elkies28.K28Z030.datum640 hm1) ⟨78057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum641 (mem390 Elkies28.K28Z030.datum641 hm2) ⟨78058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146693

namespace Row146694
local instance : Fact (Nat.Prime 994339) := ⟨Elkies28.K28Z030.datum642.prime⟩
noncomputable def split : SplitData 994339 where
  t0 := Elkies28.K28Z030.datum642.translatedRoot
  t1 := Elkies28.K28Z030.datum643.translatedRoot
  t2 := Elkies28.K28Z030.datum644.translatedRoot
  exponent := Elkies28.K28Z030.datum642.exponent
  root0 := Elkies28.K28Z030.datum642.root
  root1 := Elkies28.K28Z030.datum643.root
  root2 := Elkies28.K28Z030.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78059, by decide⟩ ⟨78060, by decide⟩ ⟨78061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146694) = [(78059, 2), (78060, 2), (78061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum642 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum643 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum644 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum642 (mem390 Elkies28.K28Z030.datum642 hm0) ⟨78059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum643 (mem390 Elkies28.K28Z030.datum643 hm1) ⟨78060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum644 (mem390 Elkies28.K28Z030.datum644 hm2) ⟨78061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146694

namespace Row146695
local instance : Fact (Nat.Prime 994369) := ⟨Elkies28.K28Z030.datum645.prime⟩
noncomputable def split : SplitData 994369 where
  t0 := Elkies28.K28Z030.datum645.translatedRoot
  t1 := Elkies28.K28Z030.datum646.translatedRoot
  t2 := Elkies28.K28Z030.datum647.translatedRoot
  exponent := Elkies28.K28Z030.datum645.exponent
  root0 := Elkies28.K28Z030.datum645.root
  root1 := Elkies28.K28Z030.datum646.root
  root2 := Elkies28.K28Z030.datum647.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78062, by decide⟩ ⟨78063, by decide⟩ ⟨78064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146695) = [(78062, 2), (78063, 2), (78064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum645 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum646 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum647 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum645 (mem390 Elkies28.K28Z030.datum645 hm0) ⟨78062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum646 (mem390 Elkies28.K28Z030.datum646 hm1) ⟨78063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum647 (mem390 Elkies28.K28Z030.datum647 hm2) ⟨78064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146695

namespace Row146696
local instance : Fact (Nat.Prime 994393) := ⟨Elkies28.K28Z030.datum649.prime⟩
noncomputable def split : SplitData 994393 where
  t0 := Elkies28.K28Z030.datum649.translatedRoot
  t1 := Elkies28.K28Z030.datum650.translatedRoot
  t2 := Elkies28.K28Z030.datum651.translatedRoot
  exponent := Elkies28.K28Z030.datum649.exponent
  root0 := Elkies28.K28Z030.datum649.root
  root1 := Elkies28.K28Z030.datum650.root
  root2 := Elkies28.K28Z030.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78066, by decide⟩ ⟨78067, by decide⟩ ⟨78068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146696) = [(78066, 2), (78067, 2), (78068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum649 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum650 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum651 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum649 (mem390 Elkies28.K28Z030.datum649 hm0) ⟨78066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum650 (mem390 Elkies28.K28Z030.datum650 hm1) ⟨78067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum651 (mem390 Elkies28.K28Z030.datum651 hm2) ⟨78068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146696

namespace Row146697
local instance : Fact (Nat.Prime 994453) := ⟨Elkies28.K28Z030.datum653.prime⟩
noncomputable def split : SplitData 994453 where
  t0 := Elkies28.K28Z030.datum653.translatedRoot
  t1 := Elkies28.K28Z030.datum654.translatedRoot
  t2 := Elkies28.K28Z030.datum655.translatedRoot
  exponent := Elkies28.K28Z030.datum653.exponent
  root0 := Elkies28.K28Z030.datum653.root
  root1 := Elkies28.K28Z030.datum654.root
  root2 := Elkies28.K28Z030.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78070, by decide⟩ ⟨78071, by decide⟩ ⟨78072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146697) = [(78070, 2), (78071, 2), (78072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum653 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum654 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum655 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum653 (mem390 Elkies28.K28Z030.datum653 hm0) ⟨78070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum654 (mem390 Elkies28.K28Z030.datum654 hm1) ⟨78071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum655 (mem390 Elkies28.K28Z030.datum655 hm2) ⟨78072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146697

namespace Row146698
local instance : Fact (Nat.Prime 994489) := ⟨Elkies28.K28Z030.datum658.prime⟩
noncomputable def split : SplitData 994489 where
  t0 := Elkies28.K28Z030.datum658.translatedRoot
  t1 := Elkies28.K28Z030.datum659.translatedRoot
  t2 := Elkies28.K28Z030.datum660.translatedRoot
  exponent := Elkies28.K28Z030.datum658.exponent
  root0 := Elkies28.K28Z030.datum658.root
  root1 := Elkies28.K28Z030.datum659.root
  root2 := Elkies28.K28Z030.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78075, by decide⟩ ⟨78076, by decide⟩ ⟨78077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146698) = [(78075, 2), (78076, 2), (78077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum658 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum659 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum660 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum658 (mem390 Elkies28.K28Z030.datum658 hm0) ⟨78075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum659 (mem390 Elkies28.K28Z030.datum659 hm1) ⟨78076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum660 (mem390 Elkies28.K28Z030.datum660 hm2) ⟨78077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146698

namespace Row146699
local instance : Fact (Nat.Prime 994561) := ⟨Elkies28.K28Z030.datum663.prime⟩
noncomputable def split : SplitData 994561 where
  t0 := Elkies28.K28Z030.datum663.translatedRoot
  t1 := Elkies28.K28Z030.datum664.translatedRoot
  t2 := Elkies28.K28Z030.datum665.translatedRoot
  exponent := Elkies28.K28Z030.datum663.exponent
  root0 := Elkies28.K28Z030.datum663.root
  root1 := Elkies28.K28Z030.datum664.root
  root2 := Elkies28.K28Z030.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78080, by decide⟩ ⟨78081, by decide⟩ ⟨78082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146699) = [(78080, 2), (78081, 2), (78082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum663 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum664 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum665 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum663 (mem390 Elkies28.K28Z030.datum663 hm0) ⟨78080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum664 (mem390 Elkies28.K28Z030.datum664 hm1) ⟨78081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum665 (mem390 Elkies28.K28Z030.datum665 hm2) ⟨78082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146699

namespace Row146700
local instance : Fact (Nat.Prime 994571) := ⟨Elkies28.K28Z030.datum666.prime⟩
noncomputable def split : SplitData 994571 where
  t0 := Elkies28.K28Z030.datum666.translatedRoot
  t1 := Elkies28.K28Z030.datum667.translatedRoot
  t2 := Elkies28.K28Z030.datum668.translatedRoot
  exponent := Elkies28.K28Z030.datum666.exponent
  root0 := Elkies28.K28Z030.datum666.root
  root1 := Elkies28.K28Z030.datum667.root
  root2 := Elkies28.K28Z030.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78083, by decide⟩ ⟨78084, by decide⟩ ⟨78085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146700) = [(78083, 2), (78084, 2), (78085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum666 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum667 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum668 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum666 (mem390 Elkies28.K28Z030.datum666 hm0) ⟨78083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum667 (mem390 Elkies28.K28Z030.datum667 hm1) ⟨78084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum668 (mem390 Elkies28.K28Z030.datum668 hm2) ⟨78085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146700

namespace Row146701
local instance : Fact (Nat.Prime 994813) := ⟨Elkies28.K28Z030.datum680.prime⟩
noncomputable def split : SplitData 994813 where
  t0 := Elkies28.K28Z030.datum680.translatedRoot
  t1 := Elkies28.K28Z030.datum681.translatedRoot
  t2 := Elkies28.K28Z030.datum682.translatedRoot
  exponent := Elkies28.K28Z030.datum680.exponent
  root0 := Elkies28.K28Z030.datum680.root
  root1 := Elkies28.K28Z030.datum681.root
  root2 := Elkies28.K28Z030.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78097, by decide⟩ ⟨78098, by decide⟩ ⟨78099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146701) = [(78097, 2), (78098, 2), (78099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum680 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum681 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum682 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum680 (mem390 Elkies28.K28Z030.datum680 hm0) ⟨78097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum681 (mem390 Elkies28.K28Z030.datum681 hm1) ⟨78098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum682 (mem390 Elkies28.K28Z030.datum682 hm2) ⟨78099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146701

namespace Row146702
local instance : Fact (Nat.Prime 994871) := ⟨Elkies28.K28Z030.datum686.prime⟩
noncomputable def split : SplitData 994871 where
  t0 := Elkies28.K28Z030.datum686.translatedRoot
  t1 := Elkies28.K28Z030.datum687.translatedRoot
  t2 := Elkies28.K28Z030.datum688.translatedRoot
  exponent := Elkies28.K28Z030.datum686.exponent
  root0 := Elkies28.K28Z030.datum686.root
  root1 := Elkies28.K28Z030.datum687.root
  root2 := Elkies28.K28Z030.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78103, by decide⟩ ⟨78104, by decide⟩ ⟨78105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146702) = [(78103, 2), (78104, 2), (78105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum686 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum687 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum688 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum686 (mem390 Elkies28.K28Z030.datum686 hm0) ⟨78103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum687 (mem390 Elkies28.K28Z030.datum687 hm1) ⟨78104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum688 (mem390 Elkies28.K28Z030.datum688 hm2) ⟨78105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146702

namespace Row146703
local instance : Fact (Nat.Prime 994949) := ⟨Elkies28.K28Z030.datum692.prime⟩
noncomputable def split : SplitData 994949 where
  t0 := Elkies28.K28Z030.datum692.translatedRoot
  t1 := Elkies28.K28Z030.datum693.translatedRoot
  t2 := Elkies28.K28Z030.datum694.translatedRoot
  exponent := Elkies28.K28Z030.datum692.exponent
  root0 := Elkies28.K28Z030.datum692.root
  root1 := Elkies28.K28Z030.datum693.root
  root2 := Elkies28.K28Z030.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78109, by decide⟩ ⟨78110, by decide⟩ ⟨78111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146703) = [(78109, 2), (78110, 2), (78111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum692 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum693 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum694 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum692 (mem390 Elkies28.K28Z030.datum692 hm0) ⟨78109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum693 (mem390 Elkies28.K28Z030.datum693 hm1) ⟨78110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum694 (mem390 Elkies28.K28Z030.datum694 hm2) ⟨78111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146703

namespace Row146704
local instance : Fact (Nat.Prime 995053) := ⟨Elkies28.K28Z030.datum698.prime⟩
noncomputable def split : SplitData 995053 where
  t0 := Elkies28.K28Z030.datum698.translatedRoot
  t1 := Elkies28.K28Z030.datum699.translatedRoot
  t2 := Elkies28.K28Z030.datum700.translatedRoot
  exponent := Elkies28.K28Z030.datum698.exponent
  root0 := Elkies28.K28Z030.datum698.root
  root1 := Elkies28.K28Z030.datum699.root
  root2 := Elkies28.K28Z030.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78115, by decide⟩ ⟨78116, by decide⟩ ⟨78117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146704) = [(78115, 2), (78116, 2), (78117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum698 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum699 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum700 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum698 (mem390 Elkies28.K28Z030.datum698 hm0) ⟨78115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum699 (mem390 Elkies28.K28Z030.datum699 hm1) ⟨78116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum700 (mem390 Elkies28.K28Z030.datum700 hm2) ⟨78117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146704

namespace Row146705
local instance : Fact (Nat.Prime 995167) := ⟨Elkies28.K28Z030.datum703.prime⟩
noncomputable def split : SplitData 995167 where
  t0 := Elkies28.K28Z030.datum703.translatedRoot
  t1 := Elkies28.K28Z030.datum704.translatedRoot
  t2 := Elkies28.K28Z030.datum705.translatedRoot
  exponent := Elkies28.K28Z030.datum703.exponent
  root0 := Elkies28.K28Z030.datum703.root
  root1 := Elkies28.K28Z030.datum704.root
  root2 := Elkies28.K28Z030.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78120, by decide⟩ ⟨78121, by decide⟩ ⟨78122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146705) = [(78120, 2), (78121, 2), (78122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum703 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum704 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum705 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum703 (mem390 Elkies28.K28Z030.datum703 hm0) ⟨78120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum704 (mem390 Elkies28.K28Z030.datum704 hm1) ⟨78121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum705 (mem390 Elkies28.K28Z030.datum705 hm2) ⟨78122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146705

namespace Row146706
local instance : Fact (Nat.Prime 995219) := ⟨Elkies28.K28Z030.datum707.prime⟩
noncomputable def split : SplitData 995219 where
  t0 := Elkies28.K28Z030.datum707.translatedRoot
  t1 := Elkies28.K28Z030.datum708.translatedRoot
  t2 := Elkies28.K28Z030.datum709.translatedRoot
  exponent := Elkies28.K28Z030.datum707.exponent
  root0 := Elkies28.K28Z030.datum707.root
  root1 := Elkies28.K28Z030.datum708.root
  root2 := Elkies28.K28Z030.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78124, by decide⟩ ⟨78125, by decide⟩ ⟨78126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146706) = [(78124, 2), (78125, 2), (78126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum707 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum708 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum709 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum707 (mem390 Elkies28.K28Z030.datum707 hm0) ⟨78124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum708 (mem390 Elkies28.K28Z030.datum708 hm1) ⟨78125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum709 (mem390 Elkies28.K28Z030.datum709 hm2) ⟨78126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146706

namespace Row146707
local instance : Fact (Nat.Prime 995341) := ⟨Elkies28.K28Z030.datum716.prime⟩
noncomputable def split : SplitData 995341 where
  t0 := Elkies28.K28Z030.datum716.translatedRoot
  t1 := Elkies28.K28Z030.datum717.translatedRoot
  t2 := Elkies28.K28Z030.datum718.translatedRoot
  exponent := Elkies28.K28Z030.datum716.exponent
  root0 := Elkies28.K28Z030.datum716.root
  root1 := Elkies28.K28Z030.datum717.root
  root2 := Elkies28.K28Z030.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78133, by decide⟩ ⟨78134, by decide⟩ ⟨78135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146707) = [(78133, 2), (78134, 2), (78135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum716 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum717 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum718 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum716 (mem390 Elkies28.K28Z030.datum716 hm0) ⟨78133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum717 (mem390 Elkies28.K28Z030.datum717 hm1) ⟨78134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum718 (mem390 Elkies28.K28Z030.datum718 hm2) ⟨78135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146707

namespace Row146708
local instance : Fact (Nat.Prime 995431) := ⟨Elkies28.K28Z030.datum723.prime⟩
noncomputable def split : SplitData 995431 where
  t0 := Elkies28.K28Z030.datum723.translatedRoot
  t1 := Elkies28.K28Z030.datum724.translatedRoot
  t2 := Elkies28.K28Z030.datum725.translatedRoot
  exponent := Elkies28.K28Z030.datum723.exponent
  root0 := Elkies28.K28Z030.datum723.root
  root1 := Elkies28.K28Z030.datum724.root
  root2 := Elkies28.K28Z030.datum725.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78140, by decide⟩ ⟨78141, by decide⟩ ⟨78142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146708) = [(78140, 2), (78141, 2), (78142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum723 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum724 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum725 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum723 (mem390 Elkies28.K28Z030.datum723 hm0) ⟨78140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum724 (mem390 Elkies28.K28Z030.datum724 hm1) ⟨78141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum725 (mem390 Elkies28.K28Z030.datum725 hm2) ⟨78142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146708

namespace Row146709
local instance : Fact (Nat.Prime 995531) := ⟨Elkies28.K28Z030.datum729.prime⟩
noncomputable def split : SplitData 995531 where
  t0 := Elkies28.K28Z030.datum729.translatedRoot
  t1 := Elkies28.K28Z030.datum730.translatedRoot
  t2 := Elkies28.K28Z030.datum731.translatedRoot
  exponent := Elkies28.K28Z030.datum729.exponent
  root0 := Elkies28.K28Z030.datum729.root
  root1 := Elkies28.K28Z030.datum730.root
  root2 := Elkies28.K28Z030.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78146, by decide⟩ ⟨78147, by decide⟩ ⟨78148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146709) = [(78146, 2), (78147, 2), (78148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum729 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum730 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum731 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum729 (mem390 Elkies28.K28Z030.datum729 hm0) ⟨78146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum730 (mem390 Elkies28.K28Z030.datum730 hm1) ⟨78147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum731 (mem390 Elkies28.K28Z030.datum731 hm2) ⟨78148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146709

namespace Row146710
local instance : Fact (Nat.Prime 995539) := ⟨Elkies28.K28Z030.datum732.prime⟩
noncomputable def split : SplitData 995539 where
  t0 := Elkies28.K28Z030.datum732.translatedRoot
  t1 := Elkies28.K28Z030.datum733.translatedRoot
  t2 := Elkies28.K28Z030.datum734.translatedRoot
  exponent := Elkies28.K28Z030.datum732.exponent
  root0 := Elkies28.K28Z030.datum732.root
  root1 := Elkies28.K28Z030.datum733.root
  root2 := Elkies28.K28Z030.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78149, by decide⟩ ⟨78150, by decide⟩ ⟨78151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146710) = [(78149, 2), (78150, 2), (78151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum732 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum733 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum734 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum732 (mem390 Elkies28.K28Z030.datum732 hm0) ⟨78149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum733 (mem390 Elkies28.K28Z030.datum733 hm1) ⟨78150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum734 (mem390 Elkies28.K28Z030.datum734 hm2) ⟨78151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146710

namespace Row146711
local instance : Fact (Nat.Prime 995651) := ⟨Elkies28.K28Z030.datum740.prime⟩
noncomputable def split : SplitData 995651 where
  t0 := Elkies28.K28Z030.datum740.translatedRoot
  t1 := Elkies28.K28Z030.datum741.translatedRoot
  t2 := Elkies28.K28Z030.datum742.translatedRoot
  exponent := Elkies28.K28Z030.datum740.exponent
  root0 := Elkies28.K28Z030.datum740.root
  root1 := Elkies28.K28Z030.datum741.root
  root2 := Elkies28.K28Z030.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78157, by decide⟩ ⟨78158, by decide⟩ ⟨78159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146711) = [(78157, 2), (78158, 2), (78159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum740 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum741 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum742 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum740 (mem390 Elkies28.K28Z030.datum740 hm0) ⟨78157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum741 (mem390 Elkies28.K28Z030.datum741 hm1) ⟨78158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum742 (mem390 Elkies28.K28Z030.datum742 hm2) ⟨78159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146711

namespace Row146712
local instance : Fact (Nat.Prime 995669) := ⟨Elkies28.K28Z030.datum744.prime⟩
noncomputable def split : SplitData 995669 where
  t0 := Elkies28.K28Z030.datum744.translatedRoot
  t1 := Elkies28.K28Z030.datum745.translatedRoot
  t2 := Elkies28.K28Z030.datum746.translatedRoot
  exponent := Elkies28.K28Z030.datum744.exponent
  root0 := Elkies28.K28Z030.datum744.root
  root1 := Elkies28.K28Z030.datum745.root
  root2 := Elkies28.K28Z030.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78161, by decide⟩ ⟨78162, by decide⟩ ⟨78163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146712) = [(78161, 2), (78162, 2), (78163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum744 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum745 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum746 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum744 (mem390 Elkies28.K28Z030.datum744 hm0) ⟨78161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum745 (mem390 Elkies28.K28Z030.datum745 hm1) ⟨78162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum746 (mem390 Elkies28.K28Z030.datum746 hm2) ⟨78163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146712

namespace Row146713
local instance : Fact (Nat.Prime 995881) := ⟨Elkies28.K28Z030.datum755.prime⟩
noncomputable def split : SplitData 995881 where
  t0 := Elkies28.K28Z030.datum755.translatedRoot
  t1 := Elkies28.K28Z030.datum756.translatedRoot
  t2 := Elkies28.K28Z030.datum757.translatedRoot
  exponent := Elkies28.K28Z030.datum755.exponent
  root0 := Elkies28.K28Z030.datum755.root
  root1 := Elkies28.K28Z030.datum756.root
  root2 := Elkies28.K28Z030.datum757.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78172, by decide⟩ ⟨78173, by decide⟩ ⟨78174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146713) = [(78172, 2), (78173, 2), (78174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum755 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum756 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum757 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum755 (mem390 Elkies28.K28Z030.datum755 hm0) ⟨78172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum756 (mem390 Elkies28.K28Z030.datum756 hm1) ⟨78173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum757 (mem390 Elkies28.K28Z030.datum757 hm2) ⟨78174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146713

namespace Row146714
local instance : Fact (Nat.Prime 995927) := ⟨Elkies28.K28Z030.datum758.prime⟩
noncomputable def split : SplitData 995927 where
  t0 := Elkies28.K28Z030.datum758.translatedRoot
  t1 := Elkies28.K28Z030.datum759.translatedRoot
  t2 := Elkies28.K28Z030.datum760.translatedRoot
  exponent := Elkies28.K28Z030.datum758.exponent
  root0 := Elkies28.K28Z030.datum758.root
  root1 := Elkies28.K28Z030.datum759.root
  root2 := Elkies28.K28Z030.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78175, by decide⟩ ⟨78176, by decide⟩ ⟨78177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146714) = [(78175, 2), (78176, 2), (78177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum758 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum759 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum760 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum758 (mem390 Elkies28.K28Z030.datum758 hm0) ⟨78175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum759 (mem390 Elkies28.K28Z030.datum759 hm1) ⟨78176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum760 (mem390 Elkies28.K28Z030.datum760 hm2) ⟨78177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146714

namespace Row146715
local instance : Fact (Nat.Prime 996173) := ⟨Elkies28.K28Z030.datum773.prime⟩
noncomputable def split : SplitData 996173 where
  t0 := Elkies28.K28Z030.datum773.translatedRoot
  t1 := Elkies28.K28Z030.datum774.translatedRoot
  t2 := Elkies28.K28Z030.datum775.translatedRoot
  exponent := Elkies28.K28Z030.datum773.exponent
  root0 := Elkies28.K28Z030.datum773.root
  root1 := Elkies28.K28Z030.datum774.root
  root2 := Elkies28.K28Z030.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78190, by decide⟩ ⟨78191, by decide⟩ ⟨78192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146715) = [(78190, 2), (78191, 2), (78192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum773 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum774 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum775 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum773 (mem390 Elkies28.K28Z030.datum773 hm0) ⟨78190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum774 (mem390 Elkies28.K28Z030.datum774 hm1) ⟨78191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum775 (mem390 Elkies28.K28Z030.datum775 hm2) ⟨78192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146715

namespace Row146716
local instance : Fact (Nat.Prime 996293) := ⟨Elkies28.K28Z030.datum781.prime⟩
noncomputable def split : SplitData 996293 where
  t0 := Elkies28.K28Z030.datum781.translatedRoot
  t1 := Elkies28.K28Z030.datum782.translatedRoot
  t2 := Elkies28.K28Z030.datum783.translatedRoot
  exponent := Elkies28.K28Z030.datum781.exponent
  root0 := Elkies28.K28Z030.datum781.root
  root1 := Elkies28.K28Z030.datum782.root
  root2 := Elkies28.K28Z030.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78198, by decide⟩ ⟨78199, by decide⟩ ⟨78200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146716) = [(78198, 2), (78199, 2), (78200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum781 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum782 ∈ Elkies28.K28C390.rawData := by simp [Elkies28.K28C390.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum783 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum781 (mem390 Elkies28.K28Z030.datum781 hm0) ⟨78198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum782 (mem390 Elkies28.K28Z030.datum782 hm1) ⟨78199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum783 (mem391 Elkies28.K28Z030.datum783 hm2) ⟨78200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146716

namespace Row146717
local instance : Fact (Nat.Prime 996403) := ⟨Elkies28.K28Z030.datum789.prime⟩
noncomputable def split : SplitData 996403 where
  t0 := Elkies28.K28Z030.datum789.translatedRoot
  t1 := Elkies28.K28Z030.datum790.translatedRoot
  t2 := Elkies28.K28Z030.datum791.translatedRoot
  exponent := Elkies28.K28Z030.datum789.exponent
  root0 := Elkies28.K28Z030.datum789.root
  root1 := Elkies28.K28Z030.datum790.root
  root2 := Elkies28.K28Z030.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78206, by decide⟩ ⟨78207, by decide⟩ ⟨78208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146717) = [(78206, 2), (78207, 2), (78208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum789 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum790 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum791 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum789 (mem391 Elkies28.K28Z030.datum789 hm0) ⟨78206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum790 (mem391 Elkies28.K28Z030.datum790 hm1) ⟨78207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum791 (mem391 Elkies28.K28Z030.datum791 hm2) ⟨78208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146717

namespace Row146718
local instance : Fact (Nat.Prime 996407) := ⟨Elkies28.K28Z030.datum792.prime⟩
noncomputable def split : SplitData 996407 where
  t0 := Elkies28.K28Z030.datum792.translatedRoot
  t1 := Elkies28.K28Z030.datum793.translatedRoot
  t2 := Elkies28.K28Z030.datum794.translatedRoot
  exponent := Elkies28.K28Z030.datum792.exponent
  root0 := Elkies28.K28Z030.datum792.root
  root1 := Elkies28.K28Z030.datum793.root
  root2 := Elkies28.K28Z030.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78209, by decide⟩ ⟨78210, by decide⟩ ⟨78211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146718) = [(78209, 2), (78210, 2), (78211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum792 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum793 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum794 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum792 (mem391 Elkies28.K28Z030.datum792 hm0) ⟨78209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum793 (mem391 Elkies28.K28Z030.datum793 hm1) ⟨78210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum794 (mem391 Elkies28.K28Z030.datum794 hm2) ⟨78211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146718

namespace Row146719
local instance : Fact (Nat.Prime 996529) := ⟨Elkies28.K28Z030.datum800.prime⟩
noncomputable def split : SplitData 996529 where
  t0 := Elkies28.K28Z030.datum800.translatedRoot
  t1 := Elkies28.K28Z030.datum801.translatedRoot
  t2 := Elkies28.K28Z030.datum802.translatedRoot
  exponent := Elkies28.K28Z030.datum800.exponent
  root0 := Elkies28.K28Z030.datum800.root
  root1 := Elkies28.K28Z030.datum801.root
  root2 := Elkies28.K28Z030.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78217, by decide⟩ ⟨78218, by decide⟩ ⟨78219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146719) = [(78217, 2), (78218, 2), (78219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum800 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum801 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum802 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum800 (mem391 Elkies28.K28Z030.datum800 hm0) ⟨78217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum801 (mem391 Elkies28.K28Z030.datum801 hm1) ⟨78218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum802 (mem391 Elkies28.K28Z030.datum802 hm2) ⟨78219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146719

namespace Row146720
local instance : Fact (Nat.Prime 996617) := ⟨Elkies28.K28Z030.datum805.prime⟩
noncomputable def split : SplitData 996617 where
  t0 := Elkies28.K28Z030.datum805.translatedRoot
  t1 := Elkies28.K28Z030.datum806.translatedRoot
  t2 := Elkies28.K28Z030.datum807.translatedRoot
  exponent := Elkies28.K28Z030.datum805.exponent
  root0 := Elkies28.K28Z030.datum805.root
  root1 := Elkies28.K28Z030.datum806.root
  root2 := Elkies28.K28Z030.datum807.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78222, by decide⟩ ⟨78223, by decide⟩ ⟨78224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146720) = [(78222, 2), (78223, 2), (78224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum805 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum806 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum807 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum805 (mem391 Elkies28.K28Z030.datum805 hm0) ⟨78222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum806 (mem391 Elkies28.K28Z030.datum806 hm1) ⟨78223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum807 (mem391 Elkies28.K28Z030.datum807 hm2) ⟨78224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146720

namespace Row146721
local instance : Fact (Nat.Prime 996899) := ⟨Elkies28.K28Z030.datum819.prime⟩
noncomputable def split : SplitData 996899 where
  t0 := Elkies28.K28Z030.datum819.translatedRoot
  t1 := Elkies28.K28Z030.datum820.translatedRoot
  t2 := Elkies28.K28Z030.datum821.translatedRoot
  exponent := Elkies28.K28Z030.datum819.exponent
  root0 := Elkies28.K28Z030.datum819.root
  root1 := Elkies28.K28Z030.datum820.root
  root2 := Elkies28.K28Z030.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78236, by decide⟩ ⟨78237, by decide⟩ ⟨78238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146721) = [(78236, 2), (78237, 2), (78238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum819 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum820 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum821 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum819 (mem391 Elkies28.K28Z030.datum819 hm0) ⟨78236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum820 (mem391 Elkies28.K28Z030.datum820 hm1) ⟨78237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum821 (mem391 Elkies28.K28Z030.datum821 hm2) ⟨78238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146721

namespace Row146722
local instance : Fact (Nat.Prime 996953) := ⟨Elkies28.K28Z030.datum822.prime⟩
noncomputable def split : SplitData 996953 where
  t0 := Elkies28.K28Z030.datum822.translatedRoot
  t1 := Elkies28.K28Z030.datum823.translatedRoot
  t2 := Elkies28.K28Z030.datum824.translatedRoot
  exponent := Elkies28.K28Z030.datum822.exponent
  root0 := Elkies28.K28Z030.datum822.root
  root1 := Elkies28.K28Z030.datum823.root
  root2 := Elkies28.K28Z030.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78239, by decide⟩ ⟨78240, by decide⟩ ⟨78241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146722) = [(78239, 2), (78240, 2), (78241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum822 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum823 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum824 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum822 (mem391 Elkies28.K28Z030.datum822 hm0) ⟨78239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum823 (mem391 Elkies28.K28Z030.datum823 hm1) ⟨78240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum824 (mem391 Elkies28.K28Z030.datum824 hm2) ⟨78241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146722

namespace Row146723
local instance : Fact (Nat.Prime 997013) := ⟨Elkies28.K28Z030.datum828.prime⟩
noncomputable def split : SplitData 997013 where
  t0 := Elkies28.K28Z030.datum828.translatedRoot
  t1 := Elkies28.K28Z030.datum829.translatedRoot
  t2 := Elkies28.K28Z030.datum830.translatedRoot
  exponent := Elkies28.K28Z030.datum828.exponent
  root0 := Elkies28.K28Z030.datum828.root
  root1 := Elkies28.K28Z030.datum829.root
  root2 := Elkies28.K28Z030.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78245, by decide⟩ ⟨78246, by decide⟩ ⟨78247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146723) = [(78245, 2), (78246, 2), (78247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum828 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum829 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum830 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum828 (mem391 Elkies28.K28Z030.datum828 hm0) ⟨78245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum829 (mem391 Elkies28.K28Z030.datum829 hm1) ⟨78246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum830 (mem391 Elkies28.K28Z030.datum830 hm2) ⟨78247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146723

namespace Row146724
local instance : Fact (Nat.Prime 997057) := ⟨Elkies28.K28Z030.datum832.prime⟩
noncomputable def split : SplitData 997057 where
  t0 := Elkies28.K28Z030.datum832.translatedRoot
  t1 := Elkies28.K28Z030.datum833.translatedRoot
  t2 := Elkies28.K28Z030.datum834.translatedRoot
  exponent := Elkies28.K28Z030.datum832.exponent
  root0 := Elkies28.K28Z030.datum832.root
  root1 := Elkies28.K28Z030.datum833.root
  root2 := Elkies28.K28Z030.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78249, by decide⟩ ⟨78250, by decide⟩ ⟨78251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146724) = [(78249, 2), (78250, 2), (78251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum832 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum833 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum834 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum832 (mem391 Elkies28.K28Z030.datum832 hm0) ⟨78249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum833 (mem391 Elkies28.K28Z030.datum833 hm1) ⟨78250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum834 (mem391 Elkies28.K28Z030.datum834 hm2) ⟨78251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146724

namespace Row146725
local instance : Fact (Nat.Prime 997069) := ⟨Elkies28.K28Z030.datum835.prime⟩
noncomputable def split : SplitData 997069 where
  t0 := Elkies28.K28Z030.datum835.translatedRoot
  t1 := Elkies28.K28Z030.datum836.translatedRoot
  t2 := Elkies28.K28Z030.datum837.translatedRoot
  exponent := Elkies28.K28Z030.datum835.exponent
  root0 := Elkies28.K28Z030.datum835.root
  root1 := Elkies28.K28Z030.datum836.root
  root2 := Elkies28.K28Z030.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78252, by decide⟩ ⟨78253, by decide⟩ ⟨78254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146725) = [(78252, 2), (78253, 2), (78254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum835 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum836 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum837 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum835 (mem391 Elkies28.K28Z030.datum835 hm0) ⟨78252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum836 (mem391 Elkies28.K28Z030.datum836 hm1) ⟨78253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum837 (mem391 Elkies28.K28Z030.datum837 hm2) ⟨78254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146725

namespace Row146726
local instance : Fact (Nat.Prime 997121) := ⟨Elkies28.K28Z030.datum844.prime⟩
noncomputable def split : SplitData 997121 where
  t0 := Elkies28.K28Z030.datum844.translatedRoot
  t1 := Elkies28.K28Z030.datum845.translatedRoot
  t2 := Elkies28.K28Z030.datum846.translatedRoot
  exponent := Elkies28.K28Z030.datum844.exponent
  root0 := Elkies28.K28Z030.datum844.root
  root1 := Elkies28.K28Z030.datum845.root
  root2 := Elkies28.K28Z030.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78261, by decide⟩ ⟨78262, by decide⟩ ⟨78263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146726) = [(78261, 2), (78262, 2), (78263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum844 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum845 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum846 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum844 (mem391 Elkies28.K28Z030.datum844 hm0) ⟨78261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum845 (mem391 Elkies28.K28Z030.datum845 hm1) ⟨78262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum846 (mem391 Elkies28.K28Z030.datum846 hm2) ⟨78263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146726

namespace Row146727
local instance : Fact (Nat.Prime 997123) := ⟨Elkies28.K28Z030.datum847.prime⟩
noncomputable def split : SplitData 997123 where
  t0 := Elkies28.K28Z030.datum847.translatedRoot
  t1 := Elkies28.K28Z030.datum848.translatedRoot
  t2 := Elkies28.K28Z030.datum849.translatedRoot
  exponent := Elkies28.K28Z030.datum847.exponent
  root0 := Elkies28.K28Z030.datum847.root
  root1 := Elkies28.K28Z030.datum848.root
  root2 := Elkies28.K28Z030.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78264, by decide⟩ ⟨78265, by decide⟩ ⟨78266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146727) = [(78264, 2), (78265, 2), (78266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum847 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum848 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum849 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum847 (mem391 Elkies28.K28Z030.datum847 hm0) ⟨78264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum848 (mem391 Elkies28.K28Z030.datum848 hm1) ⟨78265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum849 (mem391 Elkies28.K28Z030.datum849 hm2) ⟨78266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146727

namespace Row146728
local instance : Fact (Nat.Prime 997201) := ⟨Elkies28.K28Z030.datum854.prime⟩
noncomputable def split : SplitData 997201 where
  t0 := Elkies28.K28Z030.datum854.translatedRoot
  t1 := Elkies28.K28Z030.datum855.translatedRoot
  t2 := Elkies28.K28Z030.datum856.translatedRoot
  exponent := Elkies28.K28Z030.datum854.exponent
  root0 := Elkies28.K28Z030.datum854.root
  root1 := Elkies28.K28Z030.datum855.root
  root2 := Elkies28.K28Z030.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78271, by decide⟩ ⟨78272, by decide⟩ ⟨78273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146728) = [(78271, 2), (78272, 2), (78273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum854 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum855 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum856 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum854 (mem391 Elkies28.K28Z030.datum854 hm0) ⟨78271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum855 (mem391 Elkies28.K28Z030.datum855 hm1) ⟨78272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum856 (mem391 Elkies28.K28Z030.datum856 hm2) ⟨78273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146728

namespace Row146729
local instance : Fact (Nat.Prime 997247) := ⟨Elkies28.K28Z030.datum859.prime⟩
noncomputable def split : SplitData 997247 where
  t0 := Elkies28.K28Z030.datum859.translatedRoot
  t1 := Elkies28.K28Z030.datum860.translatedRoot
  t2 := Elkies28.K28Z030.datum861.translatedRoot
  exponent := Elkies28.K28Z030.datum859.exponent
  root0 := Elkies28.K28Z030.datum859.root
  root1 := Elkies28.K28Z030.datum860.root
  root2 := Elkies28.K28Z030.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78276, by decide⟩ ⟨78277, by decide⟩ ⟨78278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146729) = [(78276, 2), (78277, 2), (78278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum859 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum860 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum861 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum859 (mem391 Elkies28.K28Z030.datum859 hm0) ⟨78276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum860 (mem391 Elkies28.K28Z030.datum860 hm1) ⟨78277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum861 (mem391 Elkies28.K28Z030.datum861 hm2) ⟨78278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146729

namespace Row146730
local instance : Fact (Nat.Prime 997369) := ⟨Elkies28.K28Z030.datum870.prime⟩
noncomputable def split : SplitData 997369 where
  t0 := Elkies28.K28Z030.datum870.translatedRoot
  t1 := Elkies28.K28Z030.datum871.translatedRoot
  t2 := Elkies28.K28Z030.datum872.translatedRoot
  exponent := Elkies28.K28Z030.datum870.exponent
  root0 := Elkies28.K28Z030.datum870.root
  root1 := Elkies28.K28Z030.datum871.root
  root2 := Elkies28.K28Z030.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78287, by decide⟩ ⟨78288, by decide⟩ ⟨78289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146730) = [(78287, 2), (78288, 2), (78289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum870 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum871 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum872 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum870 (mem391 Elkies28.K28Z030.datum870 hm0) ⟨78287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum871 (mem391 Elkies28.K28Z030.datum871 hm1) ⟨78288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum872 (mem391 Elkies28.K28Z030.datum872 hm2) ⟨78289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146730

namespace Row146731
local instance : Fact (Nat.Prime 997439) := ⟨Elkies28.K28Z030.datum875.prime⟩
noncomputable def split : SplitData 997439 where
  t0 := Elkies28.K28Z030.datum875.translatedRoot
  t1 := Elkies28.K28Z030.datum876.translatedRoot
  t2 := Elkies28.K28Z030.datum877.translatedRoot
  exponent := Elkies28.K28Z030.datum875.exponent
  root0 := Elkies28.K28Z030.datum875.root
  root1 := Elkies28.K28Z030.datum876.root
  root2 := Elkies28.K28Z030.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78292, by decide⟩ ⟨78293, by decide⟩ ⟨78294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146731) = [(78292, 2), (78293, 2), (78294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum875 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum876 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum877 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum875 (mem391 Elkies28.K28Z030.datum875 hm0) ⟨78292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum876 (mem391 Elkies28.K28Z030.datum876 hm1) ⟨78293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum877 (mem391 Elkies28.K28Z030.datum877 hm2) ⟨78294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146731

namespace Row146732
local instance : Fact (Nat.Prime 997511) := ⟨Elkies28.K28Z030.datum880.prime⟩
noncomputable def split : SplitData 997511 where
  t0 := Elkies28.K28Z030.datum880.translatedRoot
  t1 := Elkies28.K28Z030.datum881.translatedRoot
  t2 := Elkies28.K28Z030.datum882.translatedRoot
  exponent := Elkies28.K28Z030.datum880.exponent
  root0 := Elkies28.K28Z030.datum880.root
  root1 := Elkies28.K28Z030.datum881.root
  root2 := Elkies28.K28Z030.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78297, by decide⟩ ⟨78298, by decide⟩ ⟨78299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146732) = [(78297, 2), (78298, 2), (78299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum880 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum881 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum882 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum880 (mem391 Elkies28.K28Z030.datum880 hm0) ⟨78297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum881 (mem391 Elkies28.K28Z030.datum881 hm1) ⟨78298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum882 (mem391 Elkies28.K28Z030.datum882 hm2) ⟨78299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146732

namespace Row146733
local instance : Fact (Nat.Prime 997541) := ⟨Elkies28.K28Z030.datum883.prime⟩
noncomputable def split : SplitData 997541 where
  t0 := Elkies28.K28Z030.datum883.translatedRoot
  t1 := Elkies28.K28Z030.datum884.translatedRoot
  t2 := Elkies28.K28Z030.datum885.translatedRoot
  exponent := Elkies28.K28Z030.datum883.exponent
  root0 := Elkies28.K28Z030.datum883.root
  root1 := Elkies28.K28Z030.datum884.root
  root2 := Elkies28.K28Z030.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78300, by decide⟩ ⟨78301, by decide⟩ ⟨78302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146733) = [(78300, 2), (78301, 2), (78302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum883 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum884 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum885 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum883 (mem391 Elkies28.K28Z030.datum883 hm0) ⟨78300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum884 (mem391 Elkies28.K28Z030.datum884 hm1) ⟨78301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum885 (mem391 Elkies28.K28Z030.datum885 hm2) ⟨78302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146733

namespace Row146734
local instance : Fact (Nat.Prime 997547) := ⟨Elkies28.K28Z030.datum886.prime⟩
noncomputable def split : SplitData 997547 where
  t0 := Elkies28.K28Z030.datum886.translatedRoot
  t1 := Elkies28.K28Z030.datum887.translatedRoot
  t2 := Elkies28.K28Z030.datum888.translatedRoot
  exponent := Elkies28.K28Z030.datum886.exponent
  root0 := Elkies28.K28Z030.datum886.root
  root1 := Elkies28.K28Z030.datum887.root
  root2 := Elkies28.K28Z030.datum888.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78303, by decide⟩ ⟨78304, by decide⟩ ⟨78305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146734) = [(78303, 2), (78304, 2), (78305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum886 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum887 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum888 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum886 (mem391 Elkies28.K28Z030.datum886 hm0) ⟨78303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum887 (mem391 Elkies28.K28Z030.datum887 hm1) ⟨78304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum888 (mem391 Elkies28.K28Z030.datum888 hm2) ⟨78305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146734

namespace Row146735
local instance : Fact (Nat.Prime 997727) := ⟨Elkies28.K28Z030.datum896.prime⟩
noncomputable def split : SplitData 997727 where
  t0 := Elkies28.K28Z030.datum896.translatedRoot
  t1 := Elkies28.K28Z030.datum897.translatedRoot
  t2 := Elkies28.K28Z030.datum898.translatedRoot
  exponent := Elkies28.K28Z030.datum896.exponent
  root0 := Elkies28.K28Z030.datum896.root
  root1 := Elkies28.K28Z030.datum897.root
  root2 := Elkies28.K28Z030.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78313, by decide⟩ ⟨78314, by decide⟩ ⟨78315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146735) = [(78313, 2), (78314, 2), (78315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum896 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum897 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum898 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum896 (mem391 Elkies28.K28Z030.datum896 hm0) ⟨78313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum897 (mem391 Elkies28.K28Z030.datum897 hm1) ⟨78314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum898 (mem391 Elkies28.K28Z030.datum898 hm2) ⟨78315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146735

namespace Row146736
local instance : Fact (Nat.Prime 997769) := ⟨Elkies28.K28Z030.datum900.prime⟩
noncomputable def split : SplitData 997769 where
  t0 := Elkies28.K28Z030.datum900.translatedRoot
  t1 := Elkies28.K28Z030.datum901.translatedRoot
  t2 := Elkies28.K28Z030.datum902.translatedRoot
  exponent := Elkies28.K28Z030.datum900.exponent
  root0 := Elkies28.K28Z030.datum900.root
  root1 := Elkies28.K28Z030.datum901.root
  root2 := Elkies28.K28Z030.datum902.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78317, by decide⟩ ⟨78318, by decide⟩ ⟨78319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146736) = [(78317, 2), (78318, 2), (78319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum900 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum901 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum902 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum900 (mem391 Elkies28.K28Z030.datum900 hm0) ⟨78317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum901 (mem391 Elkies28.K28Z030.datum901 hm1) ⟨78318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum902 (mem391 Elkies28.K28Z030.datum902 hm2) ⟨78319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146736

namespace Row146737
local instance : Fact (Nat.Prime 997807) := ⟨Elkies28.K28Z030.datum904.prime⟩
noncomputable def split : SplitData 997807 where
  t0 := Elkies28.K28Z030.datum904.translatedRoot
  t1 := Elkies28.K28Z030.datum905.translatedRoot
  t2 := Elkies28.K28Z030.datum906.translatedRoot
  exponent := Elkies28.K28Z030.datum904.exponent
  root0 := Elkies28.K28Z030.datum904.root
  root1 := Elkies28.K28Z030.datum905.root
  root2 := Elkies28.K28Z030.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78321, by decide⟩ ⟨78322, by decide⟩ ⟨78323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146737) = [(78321, 2), (78322, 2), (78323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum904 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum905 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum906 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum904 (mem391 Elkies28.K28Z030.datum904 hm0) ⟨78321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum905 (mem391 Elkies28.K28Z030.datum905 hm1) ⟨78322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum906 (mem391 Elkies28.K28Z030.datum906 hm2) ⟨78323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146737

namespace Row146738
local instance : Fact (Nat.Prime 997933) := ⟨Elkies28.K28Z030.datum913.prime⟩
noncomputable def split : SplitData 997933 where
  t0 := Elkies28.K28Z030.datum913.translatedRoot
  t1 := Elkies28.K28Z030.datum914.translatedRoot
  t2 := Elkies28.K28Z030.datum915.translatedRoot
  exponent := Elkies28.K28Z030.datum913.exponent
  root0 := Elkies28.K28Z030.datum913.root
  root1 := Elkies28.K28Z030.datum914.root
  root2 := Elkies28.K28Z030.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78330, by decide⟩ ⟨78331, by decide⟩ ⟨78332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146738) = [(78330, 2), (78331, 2), (78332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum913 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum914 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum915 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum913 (mem391 Elkies28.K28Z030.datum913 hm0) ⟨78330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum914 (mem391 Elkies28.K28Z030.datum914 hm1) ⟨78331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum915 (mem391 Elkies28.K28Z030.datum915 hm2) ⟨78332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146738

namespace Row146739
local instance : Fact (Nat.Prime 997991) := ⟨Elkies28.K28Z030.datum918.prime⟩
noncomputable def split : SplitData 997991 where
  t0 := Elkies28.K28Z030.datum918.translatedRoot
  t1 := Elkies28.K28Z030.datum919.translatedRoot
  t2 := Elkies28.K28Z030.datum920.translatedRoot
  exponent := Elkies28.K28Z030.datum918.exponent
  root0 := Elkies28.K28Z030.datum918.root
  root1 := Elkies28.K28Z030.datum919.root
  root2 := Elkies28.K28Z030.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78335, by decide⟩ ⟨78336, by decide⟩ ⟨78337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146739) = [(78335, 2), (78336, 2), (78337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum918 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum919 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum920 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum918 (mem391 Elkies28.K28Z030.datum918 hm0) ⟨78335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum919 (mem391 Elkies28.K28Z030.datum919 hm1) ⟨78336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum920 (mem391 Elkies28.K28Z030.datum920 hm2) ⟨78337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146739

namespace Row146740
local instance : Fact (Nat.Prime 998161) := ⟨Elkies28.K28Z030.datum926.prime⟩
noncomputable def split : SplitData 998161 where
  t0 := Elkies28.K28Z030.datum926.translatedRoot
  t1 := Elkies28.K28Z030.datum927.translatedRoot
  t2 := Elkies28.K28Z030.datum928.translatedRoot
  exponent := Elkies28.K28Z030.datum926.exponent
  root0 := Elkies28.K28Z030.datum926.root
  root1 := Elkies28.K28Z030.datum927.root
  root2 := Elkies28.K28Z030.datum928.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78343, by decide⟩ ⟨78344, by decide⟩ ⟨78345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146740) = [(78343, 2), (78344, 2), (78345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum926 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum927 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum928 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum926 (mem391 Elkies28.K28Z030.datum926 hm0) ⟨78343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum927 (mem391 Elkies28.K28Z030.datum927 hm1) ⟨78344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum928 (mem391 Elkies28.K28Z030.datum928 hm2) ⟨78345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146740

namespace Row146741
local instance : Fact (Nat.Prime 998213) := ⟨Elkies28.K28Z030.datum930.prime⟩
noncomputable def split : SplitData 998213 where
  t0 := Elkies28.K28Z030.datum930.translatedRoot
  t1 := Elkies28.K28Z030.datum931.translatedRoot
  t2 := Elkies28.K28Z030.datum932.translatedRoot
  exponent := Elkies28.K28Z030.datum930.exponent
  root0 := Elkies28.K28Z030.datum930.root
  root1 := Elkies28.K28Z030.datum931.root
  root2 := Elkies28.K28Z030.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78347, by decide⟩ ⟨78348, by decide⟩ ⟨78349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146741) = [(78347, 2), (78348, 2), (78349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum930 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum931 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum932 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum930 (mem391 Elkies28.K28Z030.datum930 hm0) ⟨78347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum931 (mem391 Elkies28.K28Z030.datum931 hm1) ⟨78348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum932 (mem391 Elkies28.K28Z030.datum932 hm2) ⟨78349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146741

namespace Row146742
local instance : Fact (Nat.Prime 998311) := ⟨Elkies28.K28Z030.datum938.prime⟩
noncomputable def split : SplitData 998311 where
  t0 := Elkies28.K28Z030.datum938.translatedRoot
  t1 := Elkies28.K28Z030.datum939.translatedRoot
  t2 := Elkies28.K28Z030.datum940.translatedRoot
  exponent := Elkies28.K28Z030.datum938.exponent
  root0 := Elkies28.K28Z030.datum938.root
  root1 := Elkies28.K28Z030.datum939.root
  root2 := Elkies28.K28Z030.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78355, by decide⟩ ⟨78356, by decide⟩ ⟨78357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146742) = [(78355, 2), (78356, 2), (78357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum938 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum939 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum940 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum938 (mem391 Elkies28.K28Z030.datum938 hm0) ⟨78355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum939 (mem391 Elkies28.K28Z030.datum939 hm1) ⟨78356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum940 (mem391 Elkies28.K28Z030.datum940 hm2) ⟨78357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146742

namespace Row146743
local instance : Fact (Nat.Prime 998329) := ⟨Elkies28.K28Z030.datum941.prime⟩
noncomputable def split : SplitData 998329 where
  t0 := Elkies28.K28Z030.datum941.translatedRoot
  t1 := Elkies28.K28Z030.datum942.translatedRoot
  t2 := Elkies28.K28Z030.datum943.translatedRoot
  exponent := Elkies28.K28Z030.datum941.exponent
  root0 := Elkies28.K28Z030.datum941.root
  root1 := Elkies28.K28Z030.datum942.root
  root2 := Elkies28.K28Z030.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78358, by decide⟩ ⟨78359, by decide⟩ ⟨78360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146743) = [(78358, 2), (78359, 2), (78360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum941 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum942 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum943 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum941 (mem391 Elkies28.K28Z030.datum941 hm0) ⟨78358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum942 (mem391 Elkies28.K28Z030.datum942 hm1) ⟨78359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum943 (mem391 Elkies28.K28Z030.datum943 hm2) ⟨78360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146743

namespace Row146744
local instance : Fact (Nat.Prime 998443) := ⟨Elkies28.K28Z030.datum947.prime⟩
noncomputable def split : SplitData 998443 where
  t0 := Elkies28.K28Z030.datum947.translatedRoot
  t1 := Elkies28.K28Z030.datum948.translatedRoot
  t2 := Elkies28.K28Z030.datum949.translatedRoot
  exponent := Elkies28.K28Z030.datum947.exponent
  root0 := Elkies28.K28Z030.datum947.root
  root1 := Elkies28.K28Z030.datum948.root
  root2 := Elkies28.K28Z030.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78364, by decide⟩ ⟨78365, by decide⟩ ⟨78366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146744) = [(78364, 2), (78365, 2), (78366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum947 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum948 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum949 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum947 (mem391 Elkies28.K28Z030.datum947 hm0) ⟨78364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum948 (mem391 Elkies28.K28Z030.datum948 hm1) ⟨78365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum949 (mem391 Elkies28.K28Z030.datum949 hm2) ⟨78366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146744

namespace Row146745
local instance : Fact (Nat.Prime 998497) := ⟨Elkies28.K28Z030.datum951.prime⟩
noncomputable def split : SplitData 998497 where
  t0 := Elkies28.K28Z030.datum951.translatedRoot
  t1 := Elkies28.K28Z030.datum952.translatedRoot
  t2 := Elkies28.K28Z030.datum953.translatedRoot
  exponent := Elkies28.K28Z030.datum951.exponent
  root0 := Elkies28.K28Z030.datum951.root
  root1 := Elkies28.K28Z030.datum952.root
  root2 := Elkies28.K28Z030.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78368, by decide⟩ ⟨78369, by decide⟩ ⟨78370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146745) = [(78368, 2), (78369, 2), (78370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum951 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum952 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum953 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum951 (mem391 Elkies28.K28Z030.datum951 hm0) ⟨78368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum952 (mem391 Elkies28.K28Z030.datum952 hm1) ⟨78369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum953 (mem391 Elkies28.K28Z030.datum953 hm2) ⟨78370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146745

namespace Row146746
local instance : Fact (Nat.Prime 998513) := ⟨Elkies28.K28Z030.datum954.prime⟩
noncomputable def split : SplitData 998513 where
  t0 := Elkies28.K28Z030.datum954.translatedRoot
  t1 := Elkies28.K28Z030.datum955.translatedRoot
  t2 := Elkies28.K28Z030.datum956.translatedRoot
  exponent := Elkies28.K28Z030.datum954.exponent
  root0 := Elkies28.K28Z030.datum954.root
  root1 := Elkies28.K28Z030.datum955.root
  root2 := Elkies28.K28Z030.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78371, by decide⟩ ⟨78372, by decide⟩ ⟨78373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146746) = [(78371, 2), (78372, 2), (78373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum954 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum955 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum956 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum954 (mem391 Elkies28.K28Z030.datum954 hm0) ⟨78371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum955 (mem391 Elkies28.K28Z030.datum955 hm1) ⟨78372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum956 (mem391 Elkies28.K28Z030.datum956 hm2) ⟨78373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146746

namespace Row146747
local instance : Fact (Nat.Prime 998737) := ⟨Elkies28.K28Z030.datum968.prime⟩
noncomputable def split : SplitData 998737 where
  t0 := Elkies28.K28Z030.datum968.translatedRoot
  t1 := Elkies28.K28Z030.datum969.translatedRoot
  t2 := Elkies28.K28Z030.datum970.translatedRoot
  exponent := Elkies28.K28Z030.datum968.exponent
  root0 := Elkies28.K28Z030.datum968.root
  root1 := Elkies28.K28Z030.datum969.root
  root2 := Elkies28.K28Z030.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78385, by decide⟩ ⟨78386, by decide⟩ ⟨78387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146747) = [(78385, 2), (78386, 2), (78387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum968 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum969 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum970 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum968 (mem391 Elkies28.K28Z030.datum968 hm0) ⟨78385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum969 (mem391 Elkies28.K28Z030.datum969 hm1) ⟨78386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum970 (mem391 Elkies28.K28Z030.datum970 hm2) ⟨78387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146747

def part000 : List (Fin 149155) := [rowFin 146648, rowFin 146649, rowFin 146650, rowFin 146651, rowFin 146652, rowFin 146653, rowFin 146654, rowFin 146655, rowFin 146656, rowFin 146657]

def part001 : List (Fin 149155) := [rowFin 146658, rowFin 146659, rowFin 146660, rowFin 146661, rowFin 146662, rowFin 146663, rowFin 146664, rowFin 146665, rowFin 146666, rowFin 146667]

def part002 : List (Fin 149155) := [rowFin 146668, rowFin 146669, rowFin 146670, rowFin 146671, rowFin 146672, rowFin 146673, rowFin 146674, rowFin 146675, rowFin 146676, rowFin 146677]

def part003 : List (Fin 149155) := [rowFin 146678, rowFin 146679, rowFin 146680, rowFin 146681, rowFin 146682, rowFin 146683, rowFin 146684, rowFin 146685, rowFin 146686, rowFin 146687]

def part004 : List (Fin 149155) := [rowFin 146688, rowFin 146689, rowFin 146690, rowFin 146691, rowFin 146692, rowFin 146693, rowFin 146694, rowFin 146695, rowFin 146696, rowFin 146697]

def part005 : List (Fin 149155) := [rowFin 146698, rowFin 146699, rowFin 146700, rowFin 146701, rowFin 146702, rowFin 146703, rowFin 146704, rowFin 146705, rowFin 146706, rowFin 146707]

def part006 : List (Fin 149155) := [rowFin 146708, rowFin 146709, rowFin 146710, rowFin 146711, rowFin 146712, rowFin 146713, rowFin 146714, rowFin 146715, rowFin 146716, rowFin 146717]

def part007 : List (Fin 149155) := [rowFin 146718, rowFin 146719, rowFin 146720, rowFin 146721, rowFin 146722, rowFin 146723, rowFin 146724, rowFin 146725, rowFin 146726, rowFin 146727]

def part008 : List (Fin 149155) := [rowFin 146728, rowFin 146729, rowFin 146730, rowFin 146731, rowFin 146732, rowFin 146733, rowFin 146734, rowFin 146735, rowFin 146736, rowFin 146737]

def part009 : List (Fin 149155) := [rowFin 146738, rowFin 146739, rowFin 146740, rowFin 146741, rowFin 146742, rowFin 146743, rowFin 146744, rowFin 146745, rowFin 146746, rowFin 146747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146648.done (And.intro Row146649.done (And.intro Row146650.done (And.intro Row146651.done (And.intro Row146652.done (And.intro Row146653.done (And.intro Row146654.done (And.intro Row146655.done (And.intro Row146656.done (Row146657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146658.done (And.intro Row146659.done (And.intro Row146660.done (And.intro Row146661.done (And.intro Row146662.done (And.intro Row146663.done (And.intro Row146664.done (And.intro Row146665.done (And.intro Row146666.done (Row146667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146668.done (And.intro Row146669.done (And.intro Row146670.done (And.intro Row146671.done (And.intro Row146672.done (And.intro Row146673.done (And.intro Row146674.done (And.intro Row146675.done (And.intro Row146676.done (Row146677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146678.done (And.intro Row146679.done (And.intro Row146680.done (And.intro Row146681.done (And.intro Row146682.done (And.intro Row146683.done (And.intro Row146684.done (And.intro Row146685.done (And.intro Row146686.done (Row146687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146688.done (And.intro Row146689.done (And.intro Row146690.done (And.intro Row146691.done (And.intro Row146692.done (And.intro Row146693.done (And.intro Row146694.done (And.intro Row146695.done (And.intro Row146696.done (Row146697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146698.done (And.intro Row146699.done (And.intro Row146700.done (And.intro Row146701.done (And.intro Row146702.done (And.intro Row146703.done (And.intro Row146704.done (And.intro Row146705.done (And.intro Row146706.done (Row146707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146708.done (And.intro Row146709.done (And.intro Row146710.done (And.intro Row146711.done (And.intro Row146712.done (And.intro Row146713.done (And.intro Row146714.done (And.intro Row146715.done (And.intro Row146716.done (Row146717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146718.done (And.intro Row146719.done (And.intro Row146720.done (And.intro Row146721.done (And.intro Row146722.done (And.intro Row146723.done (And.intro Row146724.done (And.intro Row146725.done (And.intro Row146726.done (Row146727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146728.done (And.intro Row146729.done (And.intro Row146730.done (And.intro Row146731.done (And.intro Row146732.done (And.intro Row146733.done (And.intro Row146734.done (And.intro Row146735.done (And.intro Row146736.done (Row146737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146738.done (And.intro Row146739.done (And.intro Row146740.done (And.intro Row146741.done (And.intro Row146742.done (And.intro Row146743.done (And.intro Row146744.done (And.intro Row146745.done (And.intro Row146746.done (Row146747.done)))))))))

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
end Elkies28.ScalarShards.G131
