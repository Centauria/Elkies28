import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z023

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G119
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem353 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C353.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem354 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C354.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem355 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C355.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem356 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C356.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row145448
local instance : Fact (Nat.Prime 894779) := ⟨Elkies28.K28Z023.datum356.prime⟩
noncomputable def split : SplitData 894779 where
  t0 := Elkies28.K28Z023.datum356.translatedRoot
  t1 := Elkies28.K28Z023.datum357.translatedRoot
  t2 := Elkies28.K28Z023.datum358.translatedRoot
  exponent := Elkies28.K28Z023.datum356.exponent
  root0 := Elkies28.K28Z023.datum356.root
  root1 := Elkies28.K28Z023.datum357.root
  root2 := Elkies28.K28Z023.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70773, by decide⟩ ⟨70774, by decide⟩ ⟨70775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145448) = [(70773, 2), (70774, 2), (70775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum356 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum357 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum358 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum356 (mem353 Elkies28.K28Z023.datum356 hm0) ⟨70773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum357 (mem353 Elkies28.K28Z023.datum357 hm1) ⟨70774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum358 (mem353 Elkies28.K28Z023.datum358 hm2) ⟨70775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145448

namespace Row145449
local instance : Fact (Nat.Prime 894869) := ⟨Elkies28.K28Z023.datum360.prime⟩
noncomputable def split : SplitData 894869 where
  t0 := Elkies28.K28Z023.datum360.translatedRoot
  t1 := Elkies28.K28Z023.datum361.translatedRoot
  t2 := Elkies28.K28Z023.datum362.translatedRoot
  exponent := Elkies28.K28Z023.datum360.exponent
  root0 := Elkies28.K28Z023.datum360.root
  root1 := Elkies28.K28Z023.datum361.root
  root2 := Elkies28.K28Z023.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70777, by decide⟩ ⟨70778, by decide⟩ ⟨70779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145449) = [(70777, 2), (70778, 2), (70779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum360 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum361 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum362 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum360 (mem353 Elkies28.K28Z023.datum360 hm0) ⟨70777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum361 (mem353 Elkies28.K28Z023.datum361 hm1) ⟨70778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum362 (mem353 Elkies28.K28Z023.datum362 hm2) ⟨70779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145449

namespace Row145450
local instance : Fact (Nat.Prime 895157) := ⟨Elkies28.K28Z023.datum373.prime⟩
noncomputable def split : SplitData 895157 where
  t0 := Elkies28.K28Z023.datum373.translatedRoot
  t1 := Elkies28.K28Z023.datum374.translatedRoot
  t2 := Elkies28.K28Z023.datum375.translatedRoot
  exponent := Elkies28.K28Z023.datum373.exponent
  root0 := Elkies28.K28Z023.datum373.root
  root1 := Elkies28.K28Z023.datum374.root
  root2 := Elkies28.K28Z023.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70790, by decide⟩ ⟨70791, by decide⟩ ⟨70792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145450) = [(70790, 2), (70791, 2), (70792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum373 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum374 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum375 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum373 (mem353 Elkies28.K28Z023.datum373 hm0) ⟨70790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum374 (mem353 Elkies28.K28Z023.datum374 hm1) ⟨70791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum375 (mem353 Elkies28.K28Z023.datum375 hm2) ⟨70792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145450

namespace Row145451
local instance : Fact (Nat.Prime 895159) := ⟨Elkies28.K28Z023.datum376.prime⟩
noncomputable def split : SplitData 895159 where
  t0 := Elkies28.K28Z023.datum376.translatedRoot
  t1 := Elkies28.K28Z023.datum377.translatedRoot
  t2 := Elkies28.K28Z023.datum378.translatedRoot
  exponent := Elkies28.K28Z023.datum376.exponent
  root0 := Elkies28.K28Z023.datum376.root
  root1 := Elkies28.K28Z023.datum377.root
  root2 := Elkies28.K28Z023.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70793, by decide⟩ ⟨70794, by decide⟩ ⟨70795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145451) = [(70793, 2), (70794, 2), (70795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum376 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum377 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum378 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum376 (mem353 Elkies28.K28Z023.datum376 hm0) ⟨70793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum377 (mem353 Elkies28.K28Z023.datum377 hm1) ⟨70794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum378 (mem353 Elkies28.K28Z023.datum378 hm2) ⟨70795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145451

namespace Row145452
local instance : Fact (Nat.Prime 895211) := ⟨Elkies28.K28Z023.datum379.prime⟩
noncomputable def split : SplitData 895211 where
  t0 := Elkies28.K28Z023.datum379.translatedRoot
  t1 := Elkies28.K28Z023.datum380.translatedRoot
  t2 := Elkies28.K28Z023.datum381.translatedRoot
  exponent := Elkies28.K28Z023.datum379.exponent
  root0 := Elkies28.K28Z023.datum379.root
  root1 := Elkies28.K28Z023.datum380.root
  root2 := Elkies28.K28Z023.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70796, by decide⟩ ⟨70797, by decide⟩ ⟨70798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145452) = [(70796, 2), (70797, 2), (70798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum379 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum380 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum381 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum379 (mem353 Elkies28.K28Z023.datum379 hm0) ⟨70796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum380 (mem353 Elkies28.K28Z023.datum380 hm1) ⟨70797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum381 (mem353 Elkies28.K28Z023.datum381 hm2) ⟨70798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145452

namespace Row145453
local instance : Fact (Nat.Prime 895283) := ⟨Elkies28.K28Z023.datum384.prime⟩
noncomputable def split : SplitData 895283 where
  t0 := Elkies28.K28Z023.datum384.translatedRoot
  t1 := Elkies28.K28Z023.datum385.translatedRoot
  t2 := Elkies28.K28Z023.datum386.translatedRoot
  exponent := Elkies28.K28Z023.datum384.exponent
  root0 := Elkies28.K28Z023.datum384.root
  root1 := Elkies28.K28Z023.datum385.root
  root2 := Elkies28.K28Z023.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70801, by decide⟩ ⟨70802, by decide⟩ ⟨70803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145453) = [(70801, 2), (70802, 2), (70803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum384 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum385 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum386 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum384 (mem354 Elkies28.K28Z023.datum384 hm0) ⟨70801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum385 (mem354 Elkies28.K28Z023.datum385 hm1) ⟨70802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum386 (mem354 Elkies28.K28Z023.datum386 hm2) ⟨70803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145453

namespace Row145454
local instance : Fact (Nat.Prime 895309) := ⟨Elkies28.K28Z023.datum387.prime⟩
noncomputable def split : SplitData 895309 where
  t0 := Elkies28.K28Z023.datum387.translatedRoot
  t1 := Elkies28.K28Z023.datum388.translatedRoot
  t2 := Elkies28.K28Z023.datum389.translatedRoot
  exponent := Elkies28.K28Z023.datum387.exponent
  root0 := Elkies28.K28Z023.datum387.root
  root1 := Elkies28.K28Z023.datum388.root
  root2 := Elkies28.K28Z023.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70804, by decide⟩ ⟨70805, by decide⟩ ⟨70806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145454) = [(70804, 2), (70805, 2), (70806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum387 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum388 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum389 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum387 (mem354 Elkies28.K28Z023.datum387 hm0) ⟨70804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum388 (mem354 Elkies28.K28Z023.datum388 hm1) ⟨70805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum389 (mem354 Elkies28.K28Z023.datum389 hm2) ⟨70806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145454

namespace Row145455
local instance : Fact (Nat.Prime 895333) := ⟨Elkies28.K28Z023.datum391.prime⟩
noncomputable def split : SplitData 895333 where
  t0 := Elkies28.K28Z023.datum391.translatedRoot
  t1 := Elkies28.K28Z023.datum392.translatedRoot
  t2 := Elkies28.K28Z023.datum393.translatedRoot
  exponent := Elkies28.K28Z023.datum391.exponent
  root0 := Elkies28.K28Z023.datum391.root
  root1 := Elkies28.K28Z023.datum392.root
  root2 := Elkies28.K28Z023.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70808, by decide⟩ ⟨70809, by decide⟩ ⟨70810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145455) = [(70808, 2), (70809, 2), (70810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum391 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum392 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum393 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum391 (mem354 Elkies28.K28Z023.datum391 hm0) ⟨70808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum392 (mem354 Elkies28.K28Z023.datum392 hm1) ⟨70809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum393 (mem354 Elkies28.K28Z023.datum393 hm2) ⟨70810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145455

namespace Row145456
local instance : Fact (Nat.Prime 895351) := ⟨Elkies28.K28Z023.datum394.prime⟩
noncomputable def split : SplitData 895351 where
  t0 := Elkies28.K28Z023.datum394.translatedRoot
  t1 := Elkies28.K28Z023.datum395.translatedRoot
  t2 := Elkies28.K28Z023.datum396.translatedRoot
  exponent := Elkies28.K28Z023.datum394.exponent
  root0 := Elkies28.K28Z023.datum394.root
  root1 := Elkies28.K28Z023.datum395.root
  root2 := Elkies28.K28Z023.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70811, by decide⟩ ⟨70812, by decide⟩ ⟨70813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145456) = [(70811, 2), (70812, 2), (70813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum394 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum395 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum396 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum394 (mem354 Elkies28.K28Z023.datum394 hm0) ⟨70811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum395 (mem354 Elkies28.K28Z023.datum395 hm1) ⟨70812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum396 (mem354 Elkies28.K28Z023.datum396 hm2) ⟨70813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145456

namespace Row145457
local instance : Fact (Nat.Prime 895357) := ⟨Elkies28.K28Z023.datum397.prime⟩
noncomputable def split : SplitData 895357 where
  t0 := Elkies28.K28Z023.datum397.translatedRoot
  t1 := Elkies28.K28Z023.datum398.translatedRoot
  t2 := Elkies28.K28Z023.datum399.translatedRoot
  exponent := Elkies28.K28Z023.datum397.exponent
  root0 := Elkies28.K28Z023.datum397.root
  root1 := Elkies28.K28Z023.datum398.root
  root2 := Elkies28.K28Z023.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70814, by decide⟩ ⟨70815, by decide⟩ ⟨70816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145457) = [(70814, 2), (70815, 2), (70816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum397 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum398 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum399 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum397 (mem354 Elkies28.K28Z023.datum397 hm0) ⟨70814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum398 (mem354 Elkies28.K28Z023.datum398 hm1) ⟨70815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum399 (mem354 Elkies28.K28Z023.datum399 hm2) ⟨70816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145457

namespace Row145458
local instance : Fact (Nat.Prime 895387) := ⟨Elkies28.K28Z023.datum400.prime⟩
noncomputable def split : SplitData 895387 where
  t0 := Elkies28.K28Z023.datum400.translatedRoot
  t1 := Elkies28.K28Z023.datum401.translatedRoot
  t2 := Elkies28.K28Z023.datum402.translatedRoot
  exponent := Elkies28.K28Z023.datum400.exponent
  root0 := Elkies28.K28Z023.datum400.root
  root1 := Elkies28.K28Z023.datum401.root
  root2 := Elkies28.K28Z023.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70817, by decide⟩ ⟨70818, by decide⟩ ⟨70819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145458) = [(70817, 2), (70818, 2), (70819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum400 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum401 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum402 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum400 (mem354 Elkies28.K28Z023.datum400 hm0) ⟨70817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum401 (mem354 Elkies28.K28Z023.datum401 hm1) ⟨70818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum402 (mem354 Elkies28.K28Z023.datum402 hm2) ⟨70819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145458

namespace Row145459
local instance : Fact (Nat.Prime 895457) := ⟨Elkies28.K28Z023.datum406.prime⟩
noncomputable def split : SplitData 895457 where
  t0 := Elkies28.K28Z023.datum406.translatedRoot
  t1 := Elkies28.K28Z023.datum407.translatedRoot
  t2 := Elkies28.K28Z023.datum408.translatedRoot
  exponent := Elkies28.K28Z023.datum406.exponent
  root0 := Elkies28.K28Z023.datum406.root
  root1 := Elkies28.K28Z023.datum407.root
  root2 := Elkies28.K28Z023.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70823, by decide⟩ ⟨70824, by decide⟩ ⟨70825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145459) = [(70823, 2), (70824, 2), (70825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum406 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum407 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum408 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum406 (mem354 Elkies28.K28Z023.datum406 hm0) ⟨70823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum407 (mem354 Elkies28.K28Z023.datum407 hm1) ⟨70824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum408 (mem354 Elkies28.K28Z023.datum408 hm2) ⟨70825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145459

namespace Row145460
local instance : Fact (Nat.Prime 895463) := ⟨Elkies28.K28Z023.datum409.prime⟩
noncomputable def split : SplitData 895463 where
  t0 := Elkies28.K28Z023.datum409.translatedRoot
  t1 := Elkies28.K28Z023.datum410.translatedRoot
  t2 := Elkies28.K28Z023.datum411.translatedRoot
  exponent := Elkies28.K28Z023.datum409.exponent
  root0 := Elkies28.K28Z023.datum409.root
  root1 := Elkies28.K28Z023.datum410.root
  root2 := Elkies28.K28Z023.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70826, by decide⟩ ⟨70827, by decide⟩ ⟨70828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145460) = [(70826, 2), (70827, 2), (70828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum409 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum410 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum411 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum409 (mem354 Elkies28.K28Z023.datum409 hm0) ⟨70826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum410 (mem354 Elkies28.K28Z023.datum410 hm1) ⟨70827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum411 (mem354 Elkies28.K28Z023.datum411 hm2) ⟨70828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145460

namespace Row145461
local instance : Fact (Nat.Prime 895507) := ⟨Elkies28.K28Z023.datum413.prime⟩
noncomputable def split : SplitData 895507 where
  t0 := Elkies28.K28Z023.datum413.translatedRoot
  t1 := Elkies28.K28Z023.datum414.translatedRoot
  t2 := Elkies28.K28Z023.datum415.translatedRoot
  exponent := Elkies28.K28Z023.datum413.exponent
  root0 := Elkies28.K28Z023.datum413.root
  root1 := Elkies28.K28Z023.datum414.root
  root2 := Elkies28.K28Z023.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70830, by decide⟩ ⟨70831, by decide⟩ ⟨70832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145461) = [(70830, 2), (70831, 2), (70832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum413 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum414 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum415 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum413 (mem354 Elkies28.K28Z023.datum413 hm0) ⟨70830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum414 (mem354 Elkies28.K28Z023.datum414 hm1) ⟨70831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum415 (mem354 Elkies28.K28Z023.datum415 hm2) ⟨70832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145461

namespace Row145462
local instance : Fact (Nat.Prime 895579) := ⟨Elkies28.K28Z023.datum419.prime⟩
noncomputable def split : SplitData 895579 where
  t0 := Elkies28.K28Z023.datum419.translatedRoot
  t1 := Elkies28.K28Z023.datum420.translatedRoot
  t2 := Elkies28.K28Z023.datum421.translatedRoot
  exponent := Elkies28.K28Z023.datum419.exponent
  root0 := Elkies28.K28Z023.datum419.root
  root1 := Elkies28.K28Z023.datum420.root
  root2 := Elkies28.K28Z023.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70836, by decide⟩ ⟨70837, by decide⟩ ⟨70838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145462) = [(70836, 2), (70837, 2), (70838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum419 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum420 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum421 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum419 (mem354 Elkies28.K28Z023.datum419 hm0) ⟨70836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum420 (mem354 Elkies28.K28Z023.datum420 hm1) ⟨70837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum421 (mem354 Elkies28.K28Z023.datum421 hm2) ⟨70838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145462

namespace Row145463
local instance : Fact (Nat.Prime 895649) := ⟨Elkies28.K28Z023.datum424.prime⟩
noncomputable def split : SplitData 895649 where
  t0 := Elkies28.K28Z023.datum424.translatedRoot
  t1 := Elkies28.K28Z023.datum425.translatedRoot
  t2 := Elkies28.K28Z023.datum426.translatedRoot
  exponent := Elkies28.K28Z023.datum424.exponent
  root0 := Elkies28.K28Z023.datum424.root
  root1 := Elkies28.K28Z023.datum425.root
  root2 := Elkies28.K28Z023.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70841, by decide⟩ ⟨70842, by decide⟩ ⟨70843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145463) = [(70841, 2), (70842, 2), (70843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum424 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum425 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum426 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum424 (mem354 Elkies28.K28Z023.datum424 hm0) ⟨70841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum425 (mem354 Elkies28.K28Z023.datum425 hm1) ⟨70842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum426 (mem354 Elkies28.K28Z023.datum426 hm2) ⟨70843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145463

namespace Row145464
local instance : Fact (Nat.Prime 895777) := ⟨Elkies28.K28Z023.datum435.prime⟩
noncomputable def split : SplitData 895777 where
  t0 := Elkies28.K28Z023.datum435.translatedRoot
  t1 := Elkies28.K28Z023.datum436.translatedRoot
  t2 := Elkies28.K28Z023.datum437.translatedRoot
  exponent := Elkies28.K28Z023.datum435.exponent
  root0 := Elkies28.K28Z023.datum435.root
  root1 := Elkies28.K28Z023.datum436.root
  root2 := Elkies28.K28Z023.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70852, by decide⟩ ⟨70853, by decide⟩ ⟨70854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145464) = [(70852, 2), (70853, 2), (70854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum435 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum436 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum437 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum435 (mem354 Elkies28.K28Z023.datum435 hm0) ⟨70852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum436 (mem354 Elkies28.K28Z023.datum436 hm1) ⟨70853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum437 (mem354 Elkies28.K28Z023.datum437 hm2) ⟨70854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145464

namespace Row145465
local instance : Fact (Nat.Prime 895799) := ⟨Elkies28.K28Z023.datum440.prime⟩
noncomputable def split : SplitData 895799 where
  t0 := Elkies28.K28Z023.datum440.translatedRoot
  t1 := Elkies28.K28Z023.datum441.translatedRoot
  t2 := Elkies28.K28Z023.datum442.translatedRoot
  exponent := Elkies28.K28Z023.datum440.exponent
  root0 := Elkies28.K28Z023.datum440.root
  root1 := Elkies28.K28Z023.datum441.root
  root2 := Elkies28.K28Z023.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70857, by decide⟩ ⟨70858, by decide⟩ ⟨70859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145465) = [(70857, 2), (70858, 2), (70859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum440 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum441 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum442 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum440 (mem354 Elkies28.K28Z023.datum440 hm0) ⟨70857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum441 (mem354 Elkies28.K28Z023.datum441 hm1) ⟨70858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum442 (mem354 Elkies28.K28Z023.datum442 hm2) ⟨70859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145465

namespace Row145466
local instance : Fact (Nat.Prime 896069) := ⟨Elkies28.K28Z023.datum451.prime⟩
noncomputable def split : SplitData 896069 where
  t0 := Elkies28.K28Z023.datum451.translatedRoot
  t1 := Elkies28.K28Z023.datum452.translatedRoot
  t2 := Elkies28.K28Z023.datum453.translatedRoot
  exponent := Elkies28.K28Z023.datum451.exponent
  root0 := Elkies28.K28Z023.datum451.root
  root1 := Elkies28.K28Z023.datum452.root
  root2 := Elkies28.K28Z023.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70868, by decide⟩ ⟨70869, by decide⟩ ⟨70870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145466) = [(70868, 2), (70869, 2), (70870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum451 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum452 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum453 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum451 (mem354 Elkies28.K28Z023.datum451 hm0) ⟨70868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum452 (mem354 Elkies28.K28Z023.datum452 hm1) ⟨70869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum453 (mem354 Elkies28.K28Z023.datum453 hm2) ⟨70870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145466

namespace Row145467
local instance : Fact (Nat.Prime 896323) := ⟨Elkies28.K28Z023.datum463.prime⟩
noncomputable def split : SplitData 896323 where
  t0 := Elkies28.K28Z023.datum463.translatedRoot
  t1 := Elkies28.K28Z023.datum464.translatedRoot
  t2 := Elkies28.K28Z023.datum465.translatedRoot
  exponent := Elkies28.K28Z023.datum463.exponent
  root0 := Elkies28.K28Z023.datum463.root
  root1 := Elkies28.K28Z023.datum464.root
  root2 := Elkies28.K28Z023.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70880, by decide⟩ ⟨70881, by decide⟩ ⟨70882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145467) = [(70880, 2), (70881, 2), (70882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum463 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum464 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum465 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum463 (mem354 Elkies28.K28Z023.datum463 hm0) ⟨70880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum464 (mem354 Elkies28.K28Z023.datum464 hm1) ⟨70881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum465 (mem354 Elkies28.K28Z023.datum465 hm2) ⟨70882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145467

namespace Row145468
local instance : Fact (Nat.Prime 896341) := ⟨Elkies28.K28Z023.datum466.prime⟩
noncomputable def split : SplitData 896341 where
  t0 := Elkies28.K28Z023.datum466.translatedRoot
  t1 := Elkies28.K28Z023.datum467.translatedRoot
  t2 := Elkies28.K28Z023.datum468.translatedRoot
  exponent := Elkies28.K28Z023.datum466.exponent
  root0 := Elkies28.K28Z023.datum466.root
  root1 := Elkies28.K28Z023.datum467.root
  root2 := Elkies28.K28Z023.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70883, by decide⟩ ⟨70884, by decide⟩ ⟨70885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145468) = [(70883, 2), (70884, 2), (70885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum466 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum467 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum468 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum466 (mem354 Elkies28.K28Z023.datum466 hm0) ⟨70883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum467 (mem354 Elkies28.K28Z023.datum467 hm1) ⟨70884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum468 (mem354 Elkies28.K28Z023.datum468 hm2) ⟨70885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145468

namespace Row145469
local instance : Fact (Nat.Prime 896417) := ⟨Elkies28.K28Z023.datum470.prime⟩
noncomputable def split : SplitData 896417 where
  t0 := Elkies28.K28Z023.datum470.translatedRoot
  t1 := Elkies28.K28Z023.datum471.translatedRoot
  t2 := Elkies28.K28Z023.datum472.translatedRoot
  exponent := Elkies28.K28Z023.datum470.exponent
  root0 := Elkies28.K28Z023.datum470.root
  root1 := Elkies28.K28Z023.datum471.root
  root2 := Elkies28.K28Z023.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70887, by decide⟩ ⟨70888, by decide⟩ ⟨70889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145469) = [(70887, 2), (70888, 2), (70889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum470 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum471 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum472 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum470 (mem354 Elkies28.K28Z023.datum470 hm0) ⟨70887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum471 (mem354 Elkies28.K28Z023.datum471 hm1) ⟨70888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum472 (mem354 Elkies28.K28Z023.datum472 hm2) ⟨70889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145469

namespace Row145470
local instance : Fact (Nat.Prime 896449) := ⟨Elkies28.K28Z023.datum475.prime⟩
noncomputable def split : SplitData 896449 where
  t0 := Elkies28.K28Z023.datum475.translatedRoot
  t1 := Elkies28.K28Z023.datum476.translatedRoot
  t2 := Elkies28.K28Z023.datum477.translatedRoot
  exponent := Elkies28.K28Z023.datum475.exponent
  root0 := Elkies28.K28Z023.datum475.root
  root1 := Elkies28.K28Z023.datum476.root
  root2 := Elkies28.K28Z023.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70892, by decide⟩ ⟨70893, by decide⟩ ⟨70894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145470) = [(70892, 2), (70893, 2), (70894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum475 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum476 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum477 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum475 (mem354 Elkies28.K28Z023.datum475 hm0) ⟨70892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum476 (mem354 Elkies28.K28Z023.datum476 hm1) ⟨70893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum477 (mem354 Elkies28.K28Z023.datum477 hm2) ⟨70894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145470

namespace Row145471
local instance : Fact (Nat.Prime 896453) := ⟨Elkies28.K28Z023.datum478.prime⟩
noncomputable def split : SplitData 896453 where
  t0 := Elkies28.K28Z023.datum478.translatedRoot
  t1 := Elkies28.K28Z023.datum479.translatedRoot
  t2 := Elkies28.K28Z023.datum480.translatedRoot
  exponent := Elkies28.K28Z023.datum478.exponent
  root0 := Elkies28.K28Z023.datum478.root
  root1 := Elkies28.K28Z023.datum479.root
  root2 := Elkies28.K28Z023.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70895, by decide⟩ ⟨70896, by decide⟩ ⟨70897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145471) = [(70895, 2), (70896, 2), (70897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum478 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum479 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum480 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum478 (mem354 Elkies28.K28Z023.datum478 hm0) ⟨70895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum479 (mem354 Elkies28.K28Z023.datum479 hm1) ⟨70896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum480 (mem354 Elkies28.K28Z023.datum480 hm2) ⟨70897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145471

namespace Row145472
local instance : Fact (Nat.Prime 896479) := ⟨Elkies28.K28Z023.datum481.prime⟩
noncomputable def split : SplitData 896479 where
  t0 := Elkies28.K28Z023.datum481.translatedRoot
  t1 := Elkies28.K28Z023.datum482.translatedRoot
  t2 := Elkies28.K28Z023.datum483.translatedRoot
  exponent := Elkies28.K28Z023.datum481.exponent
  root0 := Elkies28.K28Z023.datum481.root
  root1 := Elkies28.K28Z023.datum482.root
  root2 := Elkies28.K28Z023.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70898, by decide⟩ ⟨70899, by decide⟩ ⟨70900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145472) = [(70898, 2), (70899, 2), (70900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum481 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum482 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum483 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum481 (mem354 Elkies28.K28Z023.datum481 hm0) ⟨70898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum482 (mem354 Elkies28.K28Z023.datum482 hm1) ⟨70899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum483 (mem354 Elkies28.K28Z023.datum483 hm2) ⟨70900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145472

namespace Row145473
local instance : Fact (Nat.Prime 896537) := ⟨Elkies28.K28Z023.datum486.prime⟩
noncomputable def split : SplitData 896537 where
  t0 := Elkies28.K28Z023.datum486.translatedRoot
  t1 := Elkies28.K28Z023.datum487.translatedRoot
  t2 := Elkies28.K28Z023.datum488.translatedRoot
  exponent := Elkies28.K28Z023.datum486.exponent
  root0 := Elkies28.K28Z023.datum486.root
  root1 := Elkies28.K28Z023.datum487.root
  root2 := Elkies28.K28Z023.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70903, by decide⟩ ⟨70904, by decide⟩ ⟨70905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145473) = [(70903, 2), (70904, 2), (70905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum486 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum487 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum488 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum486 (mem354 Elkies28.K28Z023.datum486 hm0) ⟨70903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum487 (mem354 Elkies28.K28Z023.datum487 hm1) ⟨70904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum488 (mem354 Elkies28.K28Z023.datum488 hm2) ⟨70905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145473

namespace Row145474
local instance : Fact (Nat.Prime 896549) := ⟨Elkies28.K28Z023.datum490.prime⟩
noncomputable def split : SplitData 896549 where
  t0 := Elkies28.K28Z023.datum490.translatedRoot
  t1 := Elkies28.K28Z023.datum491.translatedRoot
  t2 := Elkies28.K28Z023.datum492.translatedRoot
  exponent := Elkies28.K28Z023.datum490.exponent
  root0 := Elkies28.K28Z023.datum490.root
  root1 := Elkies28.K28Z023.datum491.root
  root2 := Elkies28.K28Z023.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70907, by decide⟩ ⟨70908, by decide⟩ ⟨70909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145474) = [(70907, 2), (70908, 2), (70909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum490 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum491 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum492 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum490 (mem354 Elkies28.K28Z023.datum490 hm0) ⟨70907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum491 (mem354 Elkies28.K28Z023.datum491 hm1) ⟨70908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum492 (mem354 Elkies28.K28Z023.datum492 hm2) ⟨70909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145474

namespace Row145475
local instance : Fact (Nat.Prime 896867) := ⟨Elkies28.K28Z023.datum503.prime⟩
noncomputable def split : SplitData 896867 where
  t0 := Elkies28.K28Z023.datum503.translatedRoot
  t1 := Elkies28.K28Z023.datum504.translatedRoot
  t2 := Elkies28.K28Z023.datum505.translatedRoot
  exponent := Elkies28.K28Z023.datum503.exponent
  root0 := Elkies28.K28Z023.datum503.root
  root1 := Elkies28.K28Z023.datum504.root
  root2 := Elkies28.K28Z023.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70920, by decide⟩ ⟨70921, by decide⟩ ⟨70922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145475) = [(70920, 2), (70921, 2), (70922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum503 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum504 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum505 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum503 (mem354 Elkies28.K28Z023.datum503 hm0) ⟨70920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum504 (mem354 Elkies28.K28Z023.datum504 hm1) ⟨70921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum505 (mem354 Elkies28.K28Z023.datum505 hm2) ⟨70922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145475

namespace Row145476
local instance : Fact (Nat.Prime 896897) := ⟨Elkies28.K28Z023.datum507.prime⟩
noncomputable def split : SplitData 896897 where
  t0 := Elkies28.K28Z023.datum507.translatedRoot
  t1 := Elkies28.K28Z023.datum508.translatedRoot
  t2 := Elkies28.K28Z023.datum509.translatedRoot
  exponent := Elkies28.K28Z023.datum507.exponent
  root0 := Elkies28.K28Z023.datum507.root
  root1 := Elkies28.K28Z023.datum508.root
  root2 := Elkies28.K28Z023.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70924, by decide⟩ ⟨70925, by decide⟩ ⟨70926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145476) = [(70924, 2), (70925, 2), (70926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum507 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum508 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum509 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum507 (mem354 Elkies28.K28Z023.datum507 hm0) ⟨70924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum508 (mem354 Elkies28.K28Z023.datum508 hm1) ⟨70925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum509 (mem354 Elkies28.K28Z023.datum509 hm2) ⟨70926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145476

namespace Row145477
local instance : Fact (Nat.Prime 896927) := ⟨Elkies28.K28Z023.datum510.prime⟩
noncomputable def split : SplitData 896927 where
  t0 := Elkies28.K28Z023.datum510.translatedRoot
  t1 := Elkies28.K28Z023.datum511.translatedRoot
  t2 := Elkies28.K28Z023.datum512.translatedRoot
  exponent := Elkies28.K28Z023.datum510.exponent
  root0 := Elkies28.K28Z023.datum510.root
  root1 := Elkies28.K28Z023.datum511.root
  root2 := Elkies28.K28Z023.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70927, by decide⟩ ⟨70928, by decide⟩ ⟨70929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145477) = [(70927, 2), (70928, 2), (70929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum510 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum511 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum512 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum510 (mem354 Elkies28.K28Z023.datum510 hm0) ⟨70927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum511 (mem354 Elkies28.K28Z023.datum511 hm1) ⟨70928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum512 (mem354 Elkies28.K28Z023.datum512 hm2) ⟨70929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145477

namespace Row145478
local instance : Fact (Nat.Prime 896947) := ⟨Elkies28.K28Z023.datum513.prime⟩
noncomputable def split : SplitData 896947 where
  t0 := Elkies28.K28Z023.datum513.translatedRoot
  t1 := Elkies28.K28Z023.datum514.translatedRoot
  t2 := Elkies28.K28Z023.datum515.translatedRoot
  exponent := Elkies28.K28Z023.datum513.exponent
  root0 := Elkies28.K28Z023.datum513.root
  root1 := Elkies28.K28Z023.datum514.root
  root2 := Elkies28.K28Z023.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70930, by decide⟩ ⟨70931, by decide⟩ ⟨70932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145478) = [(70930, 2), (70931, 2), (70932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum513 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum514 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum515 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum513 (mem354 Elkies28.K28Z023.datum513 hm0) ⟨70930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum514 (mem354 Elkies28.K28Z023.datum514 hm1) ⟨70931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum515 (mem354 Elkies28.K28Z023.datum515 hm2) ⟨70932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145478

namespace Row145479
local instance : Fact (Nat.Prime 896963) := ⟨Elkies28.K28Z023.datum516.prime⟩
noncomputable def split : SplitData 896963 where
  t0 := Elkies28.K28Z023.datum516.translatedRoot
  t1 := Elkies28.K28Z023.datum517.translatedRoot
  t2 := Elkies28.K28Z023.datum518.translatedRoot
  exponent := Elkies28.K28Z023.datum516.exponent
  root0 := Elkies28.K28Z023.datum516.root
  root1 := Elkies28.K28Z023.datum517.root
  root2 := Elkies28.K28Z023.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70933, by decide⟩ ⟨70934, by decide⟩ ⟨70935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145479) = [(70933, 2), (70934, 2), (70935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum516 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum517 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum518 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum516 (mem354 Elkies28.K28Z023.datum516 hm0) ⟨70933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum517 (mem354 Elkies28.K28Z023.datum517 hm1) ⟨70934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum518 (mem354 Elkies28.K28Z023.datum518 hm2) ⟨70935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145479

namespace Row145480
local instance : Fact (Nat.Prime 897077) := ⟨Elkies28.K28Z023.datum523.prime⟩
noncomputable def split : SplitData 897077 where
  t0 := Elkies28.K28Z023.datum523.translatedRoot
  t1 := Elkies28.K28Z023.datum524.translatedRoot
  t2 := Elkies28.K28Z023.datum525.translatedRoot
  exponent := Elkies28.K28Z023.datum523.exponent
  root0 := Elkies28.K28Z023.datum523.root
  root1 := Elkies28.K28Z023.datum524.root
  root2 := Elkies28.K28Z023.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70940, by decide⟩ ⟨70941, by decide⟩ ⟨70942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145480) = [(70940, 2), (70941, 2), (70942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum523 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum524 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum525 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum523 (mem354 Elkies28.K28Z023.datum523 hm0) ⟨70940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum524 (mem354 Elkies28.K28Z023.datum524 hm1) ⟨70941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum525 (mem354 Elkies28.K28Z023.datum525 hm2) ⟨70942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145480

namespace Row145481
local instance : Fact (Nat.Prime 897137) := ⟨Elkies28.K28Z023.datum527.prime⟩
noncomputable def split : SplitData 897137 where
  t0 := Elkies28.K28Z023.datum527.translatedRoot
  t1 := Elkies28.K28Z023.datum528.translatedRoot
  t2 := Elkies28.K28Z023.datum529.translatedRoot
  exponent := Elkies28.K28Z023.datum527.exponent
  root0 := Elkies28.K28Z023.datum527.root
  root1 := Elkies28.K28Z023.datum528.root
  root2 := Elkies28.K28Z023.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70944, by decide⟩ ⟨70945, by decide⟩ ⟨70946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145481) = [(70944, 2), (70945, 2), (70946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum527 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum528 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum529 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum527 (mem354 Elkies28.K28Z023.datum527 hm0) ⟨70944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum528 (mem354 Elkies28.K28Z023.datum528 hm1) ⟨70945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum529 (mem354 Elkies28.K28Z023.datum529 hm2) ⟨70946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145481

namespace Row145482
local instance : Fact (Nat.Prime 897229) := ⟨Elkies28.K28Z023.datum531.prime⟩
noncomputable def split : SplitData 897229 where
  t0 := Elkies28.K28Z023.datum531.translatedRoot
  t1 := Elkies28.K28Z023.datum532.translatedRoot
  t2 := Elkies28.K28Z023.datum533.translatedRoot
  exponent := Elkies28.K28Z023.datum531.exponent
  root0 := Elkies28.K28Z023.datum531.root
  root1 := Elkies28.K28Z023.datum532.root
  root2 := Elkies28.K28Z023.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70948, by decide⟩ ⟨70949, by decide⟩ ⟨70950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145482) = [(70948, 2), (70949, 2), (70950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum531 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum532 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum533 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum531 (mem354 Elkies28.K28Z023.datum531 hm0) ⟨70948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum532 (mem354 Elkies28.K28Z023.datum532 hm1) ⟨70949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum533 (mem354 Elkies28.K28Z023.datum533 hm2) ⟨70950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145482

namespace Row145483
local instance : Fact (Nat.Prime 897241) := ⟨Elkies28.K28Z023.datum534.prime⟩
noncomputable def split : SplitData 897241 where
  t0 := Elkies28.K28Z023.datum534.translatedRoot
  t1 := Elkies28.K28Z023.datum535.translatedRoot
  t2 := Elkies28.K28Z023.datum536.translatedRoot
  exponent := Elkies28.K28Z023.datum534.exponent
  root0 := Elkies28.K28Z023.datum534.root
  root1 := Elkies28.K28Z023.datum535.root
  root2 := Elkies28.K28Z023.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70951, by decide⟩ ⟨70952, by decide⟩ ⟨70953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145483) = [(70951, 2), (70952, 2), (70953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum534 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum535 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum536 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum534 (mem354 Elkies28.K28Z023.datum534 hm0) ⟨70951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum535 (mem354 Elkies28.K28Z023.datum535 hm1) ⟨70952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum536 (mem354 Elkies28.K28Z023.datum536 hm2) ⟨70953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145483

namespace Row145484
local instance : Fact (Nat.Prime 897469) := ⟨Elkies28.K28Z023.datum545.prime⟩
noncomputable def split : SplitData 897469 where
  t0 := Elkies28.K28Z023.datum545.translatedRoot
  t1 := Elkies28.K28Z023.datum546.translatedRoot
  t2 := Elkies28.K28Z023.datum547.translatedRoot
  exponent := Elkies28.K28Z023.datum545.exponent
  root0 := Elkies28.K28Z023.datum545.root
  root1 := Elkies28.K28Z023.datum546.root
  root2 := Elkies28.K28Z023.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70962, by decide⟩ ⟨70963, by decide⟩ ⟨70964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145484) = [(70962, 2), (70963, 2), (70964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum545 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum546 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum547 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum545 (mem354 Elkies28.K28Z023.datum545 hm0) ⟨70962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum546 (mem354 Elkies28.K28Z023.datum546 hm1) ⟨70963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum547 (mem354 Elkies28.K28Z023.datum547 hm2) ⟨70964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145484

namespace Row145485
local instance : Fact (Nat.Prime 897527) := ⟨Elkies28.K28Z023.datum549.prime⟩
noncomputable def split : SplitData 897527 where
  t0 := Elkies28.K28Z023.datum549.translatedRoot
  t1 := Elkies28.K28Z023.datum550.translatedRoot
  t2 := Elkies28.K28Z023.datum551.translatedRoot
  exponent := Elkies28.K28Z023.datum549.exponent
  root0 := Elkies28.K28Z023.datum549.root
  root1 := Elkies28.K28Z023.datum550.root
  root2 := Elkies28.K28Z023.datum551.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70966, by decide⟩ ⟨70967, by decide⟩ ⟨70968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145485) = [(70966, 2), (70967, 2), (70968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum549 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum550 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum551 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum549 (mem354 Elkies28.K28Z023.datum549 hm0) ⟨70966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum550 (mem354 Elkies28.K28Z023.datum550 hm1) ⟨70967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum551 (mem354 Elkies28.K28Z023.datum551 hm2) ⟨70968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145485

namespace Row145486
local instance : Fact (Nat.Prime 897607) := ⟨Elkies28.K28Z023.datum553.prime⟩
noncomputable def split : SplitData 897607 where
  t0 := Elkies28.K28Z023.datum553.translatedRoot
  t1 := Elkies28.K28Z023.datum554.translatedRoot
  t2 := Elkies28.K28Z023.datum555.translatedRoot
  exponent := Elkies28.K28Z023.datum553.exponent
  root0 := Elkies28.K28Z023.datum553.root
  root1 := Elkies28.K28Z023.datum554.root
  root2 := Elkies28.K28Z023.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70970, by decide⟩ ⟨70971, by decide⟩ ⟨70972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145486) = [(70970, 2), (70971, 2), (70972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum553 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum554 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum555 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum553 (mem354 Elkies28.K28Z023.datum553 hm0) ⟨70970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum554 (mem354 Elkies28.K28Z023.datum554 hm1) ⟨70971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum555 (mem354 Elkies28.K28Z023.datum555 hm2) ⟨70972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145486

namespace Row145487
local instance : Fact (Nat.Prime 897647) := ⟨Elkies28.K28Z023.datum557.prime⟩
noncomputable def split : SplitData 897647 where
  t0 := Elkies28.K28Z023.datum557.translatedRoot
  t1 := Elkies28.K28Z023.datum558.translatedRoot
  t2 := Elkies28.K28Z023.datum559.translatedRoot
  exponent := Elkies28.K28Z023.datum557.exponent
  root0 := Elkies28.K28Z023.datum557.root
  root1 := Elkies28.K28Z023.datum558.root
  root2 := Elkies28.K28Z023.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70974, by decide⟩ ⟨70975, by decide⟩ ⟨70976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145487) = [(70974, 2), (70975, 2), (70976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum557 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum558 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum559 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum557 (mem354 Elkies28.K28Z023.datum557 hm0) ⟨70974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum558 (mem354 Elkies28.K28Z023.datum558 hm1) ⟨70975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum559 (mem354 Elkies28.K28Z023.datum559 hm2) ⟨70976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145487

namespace Row145488
local instance : Fact (Nat.Prime 897703) := ⟨Elkies28.K28Z023.datum562.prime⟩
noncomputable def split : SplitData 897703 where
  t0 := Elkies28.K28Z023.datum562.translatedRoot
  t1 := Elkies28.K28Z023.datum563.translatedRoot
  t2 := Elkies28.K28Z023.datum564.translatedRoot
  exponent := Elkies28.K28Z023.datum562.exponent
  root0 := Elkies28.K28Z023.datum562.root
  root1 := Elkies28.K28Z023.datum563.root
  root2 := Elkies28.K28Z023.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70979, by decide⟩ ⟨70980, by decide⟩ ⟨70981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145488) = [(70979, 2), (70980, 2), (70981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum562 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum563 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum564 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum562 (mem354 Elkies28.K28Z023.datum562 hm0) ⟨70979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum563 (mem354 Elkies28.K28Z023.datum563 hm1) ⟨70980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum564 (mem354 Elkies28.K28Z023.datum564 hm2) ⟨70981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145488

namespace Row145489
local instance : Fact (Nat.Prime 897781) := ⟨Elkies28.K28Z023.datum568.prime⟩
noncomputable def split : SplitData 897781 where
  t0 := Elkies28.K28Z023.datum568.translatedRoot
  t1 := Elkies28.K28Z023.datum569.translatedRoot
  t2 := Elkies28.K28Z023.datum570.translatedRoot
  exponent := Elkies28.K28Z023.datum568.exponent
  root0 := Elkies28.K28Z023.datum568.root
  root1 := Elkies28.K28Z023.datum569.root
  root2 := Elkies28.K28Z023.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70985, by decide⟩ ⟨70986, by decide⟩ ⟨70987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145489) = [(70985, 2), (70986, 2), (70987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum568 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum569 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum570 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum568 (mem354 Elkies28.K28Z023.datum568 hm0) ⟨70985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum569 (mem354 Elkies28.K28Z023.datum569 hm1) ⟨70986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum570 (mem354 Elkies28.K28Z023.datum570 hm2) ⟨70987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145489

namespace Row145490
local instance : Fact (Nat.Prime 897887) := ⟨Elkies28.K28Z023.datum575.prime⟩
noncomputable def split : SplitData 897887 where
  t0 := Elkies28.K28Z023.datum575.translatedRoot
  t1 := Elkies28.K28Z023.datum576.translatedRoot
  t2 := Elkies28.K28Z023.datum577.translatedRoot
  exponent := Elkies28.K28Z023.datum575.exponent
  root0 := Elkies28.K28Z023.datum575.root
  root1 := Elkies28.K28Z023.datum576.root
  root2 := Elkies28.K28Z023.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70992, by decide⟩ ⟨70993, by decide⟩ ⟨70994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145490) = [(70992, 2), (70993, 2), (70994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum575 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum576 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum577 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum575 (mem354 Elkies28.K28Z023.datum575 hm0) ⟨70992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum576 (mem354 Elkies28.K28Z023.datum576 hm1) ⟨70993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum577 (mem354 Elkies28.K28Z023.datum577 hm2) ⟨70994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145490

namespace Row145491
local instance : Fact (Nat.Prime 897947) := ⟨Elkies28.K28Z023.datum578.prime⟩
noncomputable def split : SplitData 897947 where
  t0 := Elkies28.K28Z023.datum578.translatedRoot
  t1 := Elkies28.K28Z023.datum579.translatedRoot
  t2 := Elkies28.K28Z023.datum580.translatedRoot
  exponent := Elkies28.K28Z023.datum578.exponent
  root0 := Elkies28.K28Z023.datum578.root
  root1 := Elkies28.K28Z023.datum579.root
  root2 := Elkies28.K28Z023.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70995, by decide⟩ ⟨70996, by decide⟩ ⟨70997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145491) = [(70995, 2), (70996, 2), (70997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum578 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum579 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum580 ∈ Elkies28.K28C354.rawData := by simp [Elkies28.K28C354.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum578 (mem354 Elkies28.K28Z023.datum578 hm0) ⟨70995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum579 (mem354 Elkies28.K28Z023.datum579 hm1) ⟨70996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum580 (mem354 Elkies28.K28Z023.datum580 hm2) ⟨70997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145491

namespace Row145492
local instance : Fact (Nat.Prime 898013) := ⟨Elkies28.K28Z023.datum583.prime⟩
noncomputable def split : SplitData 898013 where
  t0 := Elkies28.K28Z023.datum583.translatedRoot
  t1 := Elkies28.K28Z023.datum584.translatedRoot
  t2 := Elkies28.K28Z023.datum585.translatedRoot
  exponent := Elkies28.K28Z023.datum583.exponent
  root0 := Elkies28.K28Z023.datum583.root
  root1 := Elkies28.K28Z023.datum584.root
  root2 := Elkies28.K28Z023.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71000, by decide⟩ ⟨71001, by decide⟩ ⟨71002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145492) = [(71000, 2), (71001, 2), (71002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum583 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum584 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum585 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum583 (mem355 Elkies28.K28Z023.datum583 hm0) ⟨71000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum584 (mem355 Elkies28.K28Z023.datum584 hm1) ⟨71001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum585 (mem355 Elkies28.K28Z023.datum585 hm2) ⟨71002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145492

namespace Row145493
local instance : Fact (Nat.Prime 898063) := ⟨Elkies28.K28Z023.datum588.prime⟩
noncomputable def split : SplitData 898063 where
  t0 := Elkies28.K28Z023.datum588.translatedRoot
  t1 := Elkies28.K28Z023.datum589.translatedRoot
  t2 := Elkies28.K28Z023.datum590.translatedRoot
  exponent := Elkies28.K28Z023.datum588.exponent
  root0 := Elkies28.K28Z023.datum588.root
  root1 := Elkies28.K28Z023.datum589.root
  root2 := Elkies28.K28Z023.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71005, by decide⟩ ⟨71006, by decide⟩ ⟨71007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145493) = [(71005, 2), (71006, 2), (71007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum588 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum589 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum590 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum588 (mem355 Elkies28.K28Z023.datum588 hm0) ⟨71005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum589 (mem355 Elkies28.K28Z023.datum589 hm1) ⟨71006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum590 (mem355 Elkies28.K28Z023.datum590 hm2) ⟨71007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145493

namespace Row145494
local instance : Fact (Nat.Prime 898091) := ⟨Elkies28.K28Z023.datum593.prime⟩
noncomputable def split : SplitData 898091 where
  t0 := Elkies28.K28Z023.datum593.translatedRoot
  t1 := Elkies28.K28Z023.datum594.translatedRoot
  t2 := Elkies28.K28Z023.datum595.translatedRoot
  exponent := Elkies28.K28Z023.datum593.exponent
  root0 := Elkies28.K28Z023.datum593.root
  root1 := Elkies28.K28Z023.datum594.root
  root2 := Elkies28.K28Z023.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71010, by decide⟩ ⟨71011, by decide⟩ ⟨71012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145494) = [(71010, 2), (71011, 2), (71012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum593 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum594 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum595 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum593 (mem355 Elkies28.K28Z023.datum593 hm0) ⟨71010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum594 (mem355 Elkies28.K28Z023.datum594 hm1) ⟨71011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum595 (mem355 Elkies28.K28Z023.datum595 hm2) ⟨71012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145494

namespace Row145495
local instance : Fact (Nat.Prime 898097) := ⟨Elkies28.K28Z023.datum596.prime⟩
noncomputable def split : SplitData 898097 where
  t0 := Elkies28.K28Z023.datum596.translatedRoot
  t1 := Elkies28.K28Z023.datum597.translatedRoot
  t2 := Elkies28.K28Z023.datum598.translatedRoot
  exponent := Elkies28.K28Z023.datum596.exponent
  root0 := Elkies28.K28Z023.datum596.root
  root1 := Elkies28.K28Z023.datum597.root
  root2 := Elkies28.K28Z023.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71013, by decide⟩ ⟨71014, by decide⟩ ⟨71015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145495) = [(71013, 2), (71014, 2), (71015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum596 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum597 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum598 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum596 (mem355 Elkies28.K28Z023.datum596 hm0) ⟨71013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum597 (mem355 Elkies28.K28Z023.datum597 hm1) ⟨71014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum598 (mem355 Elkies28.K28Z023.datum598 hm2) ⟨71015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145495

namespace Row145496
local instance : Fact (Nat.Prime 898133) := ⟨Elkies28.K28Z023.datum599.prime⟩
noncomputable def split : SplitData 898133 where
  t0 := Elkies28.K28Z023.datum599.translatedRoot
  t1 := Elkies28.K28Z023.datum600.translatedRoot
  t2 := Elkies28.K28Z023.datum601.translatedRoot
  exponent := Elkies28.K28Z023.datum599.exponent
  root0 := Elkies28.K28Z023.datum599.root
  root1 := Elkies28.K28Z023.datum600.root
  root2 := Elkies28.K28Z023.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71016, by decide⟩ ⟨71017, by decide⟩ ⟨71018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145496) = [(71016, 2), (71017, 2), (71018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum599 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum600 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum601 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum599 (mem355 Elkies28.K28Z023.datum599 hm0) ⟨71016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum600 (mem355 Elkies28.K28Z023.datum600 hm1) ⟨71017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum601 (mem355 Elkies28.K28Z023.datum601 hm2) ⟨71018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145496

namespace Row145497
local instance : Fact (Nat.Prime 898199) := ⟨Elkies28.K28Z023.datum605.prime⟩
noncomputable def split : SplitData 898199 where
  t0 := Elkies28.K28Z023.datum605.translatedRoot
  t1 := Elkies28.K28Z023.datum606.translatedRoot
  t2 := Elkies28.K28Z023.datum607.translatedRoot
  exponent := Elkies28.K28Z023.datum605.exponent
  root0 := Elkies28.K28Z023.datum605.root
  root1 := Elkies28.K28Z023.datum606.root
  root2 := Elkies28.K28Z023.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71022, by decide⟩ ⟨71023, by decide⟩ ⟨71024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145497) = [(71022, 2), (71023, 2), (71024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum605 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum606 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum607 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum605 (mem355 Elkies28.K28Z023.datum605 hm0) ⟨71022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum606 (mem355 Elkies28.K28Z023.datum606 hm1) ⟨71023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum607 (mem355 Elkies28.K28Z023.datum607 hm2) ⟨71024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145497

namespace Row145498
local instance : Fact (Nat.Prime 898427) := ⟨Elkies28.K28Z023.datum620.prime⟩
noncomputable def split : SplitData 898427 where
  t0 := Elkies28.K28Z023.datum620.translatedRoot
  t1 := Elkies28.K28Z023.datum621.translatedRoot
  t2 := Elkies28.K28Z023.datum622.translatedRoot
  exponent := Elkies28.K28Z023.datum620.exponent
  root0 := Elkies28.K28Z023.datum620.root
  root1 := Elkies28.K28Z023.datum621.root
  root2 := Elkies28.K28Z023.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71037, by decide⟩ ⟨71038, by decide⟩ ⟨71039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145498) = [(71037, 2), (71038, 2), (71039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum620 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum621 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum622 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum620 (mem355 Elkies28.K28Z023.datum620 hm0) ⟨71037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum621 (mem355 Elkies28.K28Z023.datum621 hm1) ⟨71038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum622 (mem355 Elkies28.K28Z023.datum622 hm2) ⟨71039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145498

namespace Row145499
local instance : Fact (Nat.Prime 898459) := ⟨Elkies28.K28Z023.datum624.prime⟩
noncomputable def split : SplitData 898459 where
  t0 := Elkies28.K28Z023.datum624.translatedRoot
  t1 := Elkies28.K28Z023.datum625.translatedRoot
  t2 := Elkies28.K28Z023.datum626.translatedRoot
  exponent := Elkies28.K28Z023.datum624.exponent
  root0 := Elkies28.K28Z023.datum624.root
  root1 := Elkies28.K28Z023.datum625.root
  root2 := Elkies28.K28Z023.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71041, by decide⟩ ⟨71042, by decide⟩ ⟨71043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145499) = [(71041, 2), (71042, 2), (71043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum624 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum625 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum626 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum624 (mem355 Elkies28.K28Z023.datum624 hm0) ⟨71041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum625 (mem355 Elkies28.K28Z023.datum625 hm1) ⟨71042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum626 (mem355 Elkies28.K28Z023.datum626 hm2) ⟨71043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145499

namespace Row145500
local instance : Fact (Nat.Prime 898543) := ⟨Elkies28.K28Z023.datum630.prime⟩
noncomputable def split : SplitData 898543 where
  t0 := Elkies28.K28Z023.datum630.translatedRoot
  t1 := Elkies28.K28Z023.datum631.translatedRoot
  t2 := Elkies28.K28Z023.datum632.translatedRoot
  exponent := Elkies28.K28Z023.datum630.exponent
  root0 := Elkies28.K28Z023.datum630.root
  root1 := Elkies28.K28Z023.datum631.root
  root2 := Elkies28.K28Z023.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71047, by decide⟩ ⟨71048, by decide⟩ ⟨71049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145500) = [(71047, 2), (71048, 2), (71049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum630 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum631 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum632 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum630 (mem355 Elkies28.K28Z023.datum630 hm0) ⟨71047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum631 (mem355 Elkies28.K28Z023.datum631 hm1) ⟨71048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum632 (mem355 Elkies28.K28Z023.datum632 hm2) ⟨71049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145500

namespace Row145501
local instance : Fact (Nat.Prime 898553) := ⟨Elkies28.K28Z023.datum633.prime⟩
noncomputable def split : SplitData 898553 where
  t0 := Elkies28.K28Z023.datum633.translatedRoot
  t1 := Elkies28.K28Z023.datum634.translatedRoot
  t2 := Elkies28.K28Z023.datum635.translatedRoot
  exponent := Elkies28.K28Z023.datum633.exponent
  root0 := Elkies28.K28Z023.datum633.root
  root1 := Elkies28.K28Z023.datum634.root
  root2 := Elkies28.K28Z023.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71050, by decide⟩ ⟨71051, by decide⟩ ⟨71052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145501) = [(71050, 2), (71051, 2), (71052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum633 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum634 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum635 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum633 (mem355 Elkies28.K28Z023.datum633 hm0) ⟨71050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum634 (mem355 Elkies28.K28Z023.datum634 hm1) ⟨71051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum635 (mem355 Elkies28.K28Z023.datum635 hm2) ⟨71052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145501

namespace Row145502
local instance : Fact (Nat.Prime 898717) := ⟨Elkies28.K28Z023.datum643.prime⟩
noncomputable def split : SplitData 898717 where
  t0 := Elkies28.K28Z023.datum643.translatedRoot
  t1 := Elkies28.K28Z023.datum644.translatedRoot
  t2 := Elkies28.K28Z023.datum645.translatedRoot
  exponent := Elkies28.K28Z023.datum643.exponent
  root0 := Elkies28.K28Z023.datum643.root
  root1 := Elkies28.K28Z023.datum644.root
  root2 := Elkies28.K28Z023.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71060, by decide⟩ ⟨71061, by decide⟩ ⟨71062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145502) = [(71060, 2), (71061, 2), (71062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum643 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum644 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum645 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum643 (mem355 Elkies28.K28Z023.datum643 hm0) ⟨71060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum644 (mem355 Elkies28.K28Z023.datum644 hm1) ⟨71061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum645 (mem355 Elkies28.K28Z023.datum645 hm2) ⟨71062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145502

namespace Row145503
local instance : Fact (Nat.Prime 898769) := ⟨Elkies28.K28Z023.datum647.prime⟩
noncomputable def split : SplitData 898769 where
  t0 := Elkies28.K28Z023.datum647.translatedRoot
  t1 := Elkies28.K28Z023.datum648.translatedRoot
  t2 := Elkies28.K28Z023.datum649.translatedRoot
  exponent := Elkies28.K28Z023.datum647.exponent
  root0 := Elkies28.K28Z023.datum647.root
  root1 := Elkies28.K28Z023.datum648.root
  root2 := Elkies28.K28Z023.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71064, by decide⟩ ⟨71065, by decide⟩ ⟨71066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145503) = [(71064, 2), (71065, 2), (71066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum647 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum648 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum649 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum647 (mem355 Elkies28.K28Z023.datum647 hm0) ⟨71064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum648 (mem355 Elkies28.K28Z023.datum648 hm1) ⟨71065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum649 (mem355 Elkies28.K28Z023.datum649 hm2) ⟨71066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145503

namespace Row145504
local instance : Fact (Nat.Prime 898787) := ⟨Elkies28.K28Z023.datum650.prime⟩
noncomputable def split : SplitData 898787 where
  t0 := Elkies28.K28Z023.datum650.translatedRoot
  t1 := Elkies28.K28Z023.datum651.translatedRoot
  t2 := Elkies28.K28Z023.datum652.translatedRoot
  exponent := Elkies28.K28Z023.datum650.exponent
  root0 := Elkies28.K28Z023.datum650.root
  root1 := Elkies28.K28Z023.datum651.root
  root2 := Elkies28.K28Z023.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71067, by decide⟩ ⟨71068, by decide⟩ ⟨71069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145504) = [(71067, 2), (71068, 2), (71069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum650 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum651 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum652 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum650 (mem355 Elkies28.K28Z023.datum650 hm0) ⟨71067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum651 (mem355 Elkies28.K28Z023.datum651 hm1) ⟨71068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum652 (mem355 Elkies28.K28Z023.datum652 hm2) ⟨71069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145504

namespace Row145505
local instance : Fact (Nat.Prime 898867) := ⟨Elkies28.K28Z023.datum655.prime⟩
noncomputable def split : SplitData 898867 where
  t0 := Elkies28.K28Z023.datum655.translatedRoot
  t1 := Elkies28.K28Z023.datum656.translatedRoot
  t2 := Elkies28.K28Z023.datum657.translatedRoot
  exponent := Elkies28.K28Z023.datum655.exponent
  root0 := Elkies28.K28Z023.datum655.root
  root1 := Elkies28.K28Z023.datum656.root
  root2 := Elkies28.K28Z023.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71072, by decide⟩ ⟨71073, by decide⟩ ⟨71074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145505) = [(71072, 2), (71073, 2), (71074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum655 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum656 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum657 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum655 (mem355 Elkies28.K28Z023.datum655 hm0) ⟨71072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum656 (mem355 Elkies28.K28Z023.datum656 hm1) ⟨71073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum657 (mem355 Elkies28.K28Z023.datum657 hm2) ⟨71074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145505

namespace Row145506
local instance : Fact (Nat.Prime 898987) := ⟨Elkies28.K28Z023.datum661.prime⟩
noncomputable def split : SplitData 898987 where
  t0 := Elkies28.K28Z023.datum661.translatedRoot
  t1 := Elkies28.K28Z023.datum662.translatedRoot
  t2 := Elkies28.K28Z023.datum663.translatedRoot
  exponent := Elkies28.K28Z023.datum661.exponent
  root0 := Elkies28.K28Z023.datum661.root
  root1 := Elkies28.K28Z023.datum662.root
  root2 := Elkies28.K28Z023.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71078, by decide⟩ ⟨71079, by decide⟩ ⟨71080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145506) = [(71078, 2), (71079, 2), (71080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum661 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum662 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum663 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum661 (mem355 Elkies28.K28Z023.datum661 hm0) ⟨71078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum662 (mem355 Elkies28.K28Z023.datum662 hm1) ⟨71079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum663 (mem355 Elkies28.K28Z023.datum663 hm2) ⟨71080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145506

namespace Row145507
local instance : Fact (Nat.Prime 899051) := ⟨Elkies28.K28Z023.datum665.prime⟩
noncomputable def split : SplitData 899051 where
  t0 := Elkies28.K28Z023.datum665.translatedRoot
  t1 := Elkies28.K28Z023.datum666.translatedRoot
  t2 := Elkies28.K28Z023.datum667.translatedRoot
  exponent := Elkies28.K28Z023.datum665.exponent
  root0 := Elkies28.K28Z023.datum665.root
  root1 := Elkies28.K28Z023.datum666.root
  root2 := Elkies28.K28Z023.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71082, by decide⟩ ⟨71083, by decide⟩ ⟨71084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145507) = [(71082, 2), (71083, 2), (71084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum665 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum666 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum667 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum665 (mem355 Elkies28.K28Z023.datum665 hm0) ⟨71082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum666 (mem355 Elkies28.K28Z023.datum666 hm1) ⟨71083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum667 (mem355 Elkies28.K28Z023.datum667 hm2) ⟨71084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145507

namespace Row145508
local instance : Fact (Nat.Prime 899179) := ⟨Elkies28.K28Z023.datum673.prime⟩
noncomputable def split : SplitData 899179 where
  t0 := Elkies28.K28Z023.datum673.translatedRoot
  t1 := Elkies28.K28Z023.datum674.translatedRoot
  t2 := Elkies28.K28Z023.datum675.translatedRoot
  exponent := Elkies28.K28Z023.datum673.exponent
  root0 := Elkies28.K28Z023.datum673.root
  root1 := Elkies28.K28Z023.datum674.root
  root2 := Elkies28.K28Z023.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71090, by decide⟩ ⟨71091, by decide⟩ ⟨71092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145508) = [(71090, 2), (71091, 2), (71092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum673 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum674 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum675 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum673 (mem355 Elkies28.K28Z023.datum673 hm0) ⟨71090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum674 (mem355 Elkies28.K28Z023.datum674 hm1) ⟨71091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum675 (mem355 Elkies28.K28Z023.datum675 hm2) ⟨71092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145508

namespace Row145509
local instance : Fact (Nat.Prime 899183) := ⟨Elkies28.K28Z023.datum676.prime⟩
noncomputable def split : SplitData 899183 where
  t0 := Elkies28.K28Z023.datum676.translatedRoot
  t1 := Elkies28.K28Z023.datum677.translatedRoot
  t2 := Elkies28.K28Z023.datum678.translatedRoot
  exponent := Elkies28.K28Z023.datum676.exponent
  root0 := Elkies28.K28Z023.datum676.root
  root1 := Elkies28.K28Z023.datum677.root
  root2 := Elkies28.K28Z023.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71093, by decide⟩ ⟨71094, by decide⟩ ⟨71095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145509) = [(71093, 2), (71094, 2), (71095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum676 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum677 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum678 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum676 (mem355 Elkies28.K28Z023.datum676 hm0) ⟨71093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum677 (mem355 Elkies28.K28Z023.datum677 hm1) ⟨71094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum678 (mem355 Elkies28.K28Z023.datum678 hm2) ⟨71095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145509

namespace Row145510
local instance : Fact (Nat.Prime 899189) := ⟨Elkies28.K28Z023.datum679.prime⟩
noncomputable def split : SplitData 899189 where
  t0 := Elkies28.K28Z023.datum679.translatedRoot
  t1 := Elkies28.K28Z023.datum680.translatedRoot
  t2 := Elkies28.K28Z023.datum681.translatedRoot
  exponent := Elkies28.K28Z023.datum679.exponent
  root0 := Elkies28.K28Z023.datum679.root
  root1 := Elkies28.K28Z023.datum680.root
  root2 := Elkies28.K28Z023.datum681.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71096, by decide⟩ ⟨71097, by decide⟩ ⟨71098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145510) = [(71096, 2), (71097, 2), (71098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum679 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum680 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum681 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum679 (mem355 Elkies28.K28Z023.datum679 hm0) ⟨71096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum680 (mem355 Elkies28.K28Z023.datum680 hm1) ⟨71097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum681 (mem355 Elkies28.K28Z023.datum681 hm2) ⟨71098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145510

namespace Row145511
local instance : Fact (Nat.Prime 899429) := ⟨Elkies28.K28Z023.datum688.prime⟩
noncomputable def split : SplitData 899429 where
  t0 := Elkies28.K28Z023.datum688.translatedRoot
  t1 := Elkies28.K28Z023.datum689.translatedRoot
  t2 := Elkies28.K28Z023.datum690.translatedRoot
  exponent := Elkies28.K28Z023.datum688.exponent
  root0 := Elkies28.K28Z023.datum688.root
  root1 := Elkies28.K28Z023.datum689.root
  root2 := Elkies28.K28Z023.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71105, by decide⟩ ⟨71106, by decide⟩ ⟨71107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145511) = [(71105, 2), (71106, 2), (71107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum688 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum689 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum690 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum688 (mem355 Elkies28.K28Z023.datum688 hm0) ⟨71105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum689 (mem355 Elkies28.K28Z023.datum689 hm1) ⟨71106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum690 (mem355 Elkies28.K28Z023.datum690 hm2) ⟨71107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145511

namespace Row145512
local instance : Fact (Nat.Prime 899447) := ⟨Elkies28.K28Z023.datum691.prime⟩
noncomputable def split : SplitData 899447 where
  t0 := Elkies28.K28Z023.datum691.translatedRoot
  t1 := Elkies28.K28Z023.datum692.translatedRoot
  t2 := Elkies28.K28Z023.datum693.translatedRoot
  exponent := Elkies28.K28Z023.datum691.exponent
  root0 := Elkies28.K28Z023.datum691.root
  root1 := Elkies28.K28Z023.datum692.root
  root2 := Elkies28.K28Z023.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71108, by decide⟩ ⟨71109, by decide⟩ ⟨71110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145512) = [(71108, 2), (71109, 2), (71110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum691 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum692 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum693 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum691 (mem355 Elkies28.K28Z023.datum691 hm0) ⟨71108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum692 (mem355 Elkies28.K28Z023.datum692 hm1) ⟨71109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum693 (mem355 Elkies28.K28Z023.datum693 hm2) ⟨71110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145512

namespace Row145513
local instance : Fact (Nat.Prime 899617) := ⟨Elkies28.K28Z023.datum698.prime⟩
noncomputable def split : SplitData 899617 where
  t0 := Elkies28.K28Z023.datum698.translatedRoot
  t1 := Elkies28.K28Z023.datum699.translatedRoot
  t2 := Elkies28.K28Z023.datum700.translatedRoot
  exponent := Elkies28.K28Z023.datum698.exponent
  root0 := Elkies28.K28Z023.datum698.root
  root1 := Elkies28.K28Z023.datum699.root
  root2 := Elkies28.K28Z023.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71115, by decide⟩ ⟨71116, by decide⟩ ⟨71117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145513) = [(71115, 2), (71116, 2), (71117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum698 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum699 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum700 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum698 (mem355 Elkies28.K28Z023.datum698 hm0) ⟨71115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum699 (mem355 Elkies28.K28Z023.datum699 hm1) ⟨71116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum700 (mem355 Elkies28.K28Z023.datum700 hm2) ⟨71117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145513

namespace Row145514
local instance : Fact (Nat.Prime 899693) := ⟨Elkies28.K28Z023.datum703.prime⟩
noncomputable def split : SplitData 899693 where
  t0 := Elkies28.K28Z023.datum703.translatedRoot
  t1 := Elkies28.K28Z023.datum704.translatedRoot
  t2 := Elkies28.K28Z023.datum705.translatedRoot
  exponent := Elkies28.K28Z023.datum703.exponent
  root0 := Elkies28.K28Z023.datum703.root
  root1 := Elkies28.K28Z023.datum704.root
  root2 := Elkies28.K28Z023.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71120, by decide⟩ ⟨71121, by decide⟩ ⟨71122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145514) = [(71120, 2), (71121, 2), (71122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum703 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum704 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum705 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum703 (mem355 Elkies28.K28Z023.datum703 hm0) ⟨71120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum704 (mem355 Elkies28.K28Z023.datum704 hm1) ⟨71121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum705 (mem355 Elkies28.K28Z023.datum705 hm2) ⟨71122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145514

namespace Row145515
local instance : Fact (Nat.Prime 899753) := ⟨Elkies28.K28Z023.datum708.prime⟩
noncomputable def split : SplitData 899753 where
  t0 := Elkies28.K28Z023.datum708.translatedRoot
  t1 := Elkies28.K28Z023.datum709.translatedRoot
  t2 := Elkies28.K28Z023.datum710.translatedRoot
  exponent := Elkies28.K28Z023.datum708.exponent
  root0 := Elkies28.K28Z023.datum708.root
  root1 := Elkies28.K28Z023.datum709.root
  root2 := Elkies28.K28Z023.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71125, by decide⟩ ⟨71126, by decide⟩ ⟨71127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145515) = [(71125, 2), (71126, 2), (71127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum708 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum709 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum710 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum708 (mem355 Elkies28.K28Z023.datum708 hm0) ⟨71125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum709 (mem355 Elkies28.K28Z023.datum709 hm1) ⟨71126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum710 (mem355 Elkies28.K28Z023.datum710 hm2) ⟨71127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145515

namespace Row145516
local instance : Fact (Nat.Prime 899761) := ⟨Elkies28.K28Z023.datum711.prime⟩
noncomputable def split : SplitData 899761 where
  t0 := Elkies28.K28Z023.datum711.translatedRoot
  t1 := Elkies28.K28Z023.datum712.translatedRoot
  t2 := Elkies28.K28Z023.datum713.translatedRoot
  exponent := Elkies28.K28Z023.datum711.exponent
  root0 := Elkies28.K28Z023.datum711.root
  root1 := Elkies28.K28Z023.datum712.root
  root2 := Elkies28.K28Z023.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71128, by decide⟩ ⟨71129, by decide⟩ ⟨71130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145516) = [(71128, 2), (71129, 2), (71130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum711 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum712 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum713 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum711 (mem355 Elkies28.K28Z023.datum711 hm0) ⟨71128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum712 (mem355 Elkies28.K28Z023.datum712 hm1) ⟨71129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum713 (mem355 Elkies28.K28Z023.datum713 hm2) ⟨71130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145516

namespace Row145517
local instance : Fact (Nat.Prime 899881) := ⟨Elkies28.K28Z023.datum719.prime⟩
noncomputable def split : SplitData 899881 where
  t0 := Elkies28.K28Z023.datum719.translatedRoot
  t1 := Elkies28.K28Z023.datum720.translatedRoot
  t2 := Elkies28.K28Z023.datum721.translatedRoot
  exponent := Elkies28.K28Z023.datum719.exponent
  root0 := Elkies28.K28Z023.datum719.root
  root1 := Elkies28.K28Z023.datum720.root
  root2 := Elkies28.K28Z023.datum721.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71136, by decide⟩ ⟨71137, by decide⟩ ⟨71138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145517) = [(71136, 2), (71137, 2), (71138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum719 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum720 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum721 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum719 (mem355 Elkies28.K28Z023.datum719 hm0) ⟨71136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum720 (mem355 Elkies28.K28Z023.datum720 hm1) ⟨71137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum721 (mem355 Elkies28.K28Z023.datum721 hm2) ⟨71138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145517

namespace Row145518
local instance : Fact (Nat.Prime 900103) := ⟨Elkies28.K28Z023.datum729.prime⟩
noncomputable def split : SplitData 900103 where
  t0 := Elkies28.K28Z023.datum729.translatedRoot
  t1 := Elkies28.K28Z023.datum730.translatedRoot
  t2 := Elkies28.K28Z023.datum731.translatedRoot
  exponent := Elkies28.K28Z023.datum729.exponent
  root0 := Elkies28.K28Z023.datum729.root
  root1 := Elkies28.K28Z023.datum730.root
  root2 := Elkies28.K28Z023.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71146, by decide⟩ ⟨71147, by decide⟩ ⟨71148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145518) = [(71146, 2), (71147, 2), (71148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum729 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum730 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum731 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum729 (mem355 Elkies28.K28Z023.datum729 hm0) ⟨71146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum730 (mem355 Elkies28.K28Z023.datum730 hm1) ⟨71147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum731 (mem355 Elkies28.K28Z023.datum731 hm2) ⟨71148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145518

namespace Row145519
local instance : Fact (Nat.Prime 900143) := ⟨Elkies28.K28Z023.datum734.prime⟩
noncomputable def split : SplitData 900143 where
  t0 := Elkies28.K28Z023.datum734.translatedRoot
  t1 := Elkies28.K28Z023.datum735.translatedRoot
  t2 := Elkies28.K28Z023.datum736.translatedRoot
  exponent := Elkies28.K28Z023.datum734.exponent
  root0 := Elkies28.K28Z023.datum734.root
  root1 := Elkies28.K28Z023.datum735.root
  root2 := Elkies28.K28Z023.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71151, by decide⟩ ⟨71152, by decide⟩ ⟨71153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145519) = [(71151, 2), (71152, 2), (71153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum734 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum735 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum736 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum734 (mem355 Elkies28.K28Z023.datum734 hm0) ⟨71151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum735 (mem355 Elkies28.K28Z023.datum735 hm1) ⟨71152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum736 (mem355 Elkies28.K28Z023.datum736 hm2) ⟨71153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145519

namespace Row145520
local instance : Fact (Nat.Prime 900157) := ⟨Elkies28.K28Z023.datum737.prime⟩
noncomputable def split : SplitData 900157 where
  t0 := Elkies28.K28Z023.datum737.translatedRoot
  t1 := Elkies28.K28Z023.datum738.translatedRoot
  t2 := Elkies28.K28Z023.datum739.translatedRoot
  exponent := Elkies28.K28Z023.datum737.exponent
  root0 := Elkies28.K28Z023.datum737.root
  root1 := Elkies28.K28Z023.datum738.root
  root2 := Elkies28.K28Z023.datum739.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71154, by decide⟩ ⟨71155, by decide⟩ ⟨71156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145520) = [(71154, 2), (71155, 2), (71156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum737 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum738 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum739 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum737 (mem355 Elkies28.K28Z023.datum737 hm0) ⟨71154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum738 (mem355 Elkies28.K28Z023.datum738 hm1) ⟨71155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum739 (mem355 Elkies28.K28Z023.datum739 hm2) ⟨71156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145520

namespace Row145521
local instance : Fact (Nat.Prime 900253) := ⟨Elkies28.K28Z023.datum745.prime⟩
noncomputable def split : SplitData 900253 where
  t0 := Elkies28.K28Z023.datum745.translatedRoot
  t1 := Elkies28.K28Z023.datum746.translatedRoot
  t2 := Elkies28.K28Z023.datum747.translatedRoot
  exponent := Elkies28.K28Z023.datum745.exponent
  root0 := Elkies28.K28Z023.datum745.root
  root1 := Elkies28.K28Z023.datum746.root
  root2 := Elkies28.K28Z023.datum747.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71162, by decide⟩ ⟨71163, by decide⟩ ⟨71164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145521) = [(71162, 2), (71163, 2), (71164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum745 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum746 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum747 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum745 (mem355 Elkies28.K28Z023.datum745 hm0) ⟨71162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum746 (mem355 Elkies28.K28Z023.datum746 hm1) ⟨71163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum747 (mem355 Elkies28.K28Z023.datum747 hm2) ⟨71164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145521

namespace Row145522
local instance : Fact (Nat.Prime 900539) := ⟨Elkies28.K28Z023.datum759.prime⟩
noncomputable def split : SplitData 900539 where
  t0 := Elkies28.K28Z023.datum759.translatedRoot
  t1 := Elkies28.K28Z023.datum760.translatedRoot
  t2 := Elkies28.K28Z023.datum761.translatedRoot
  exponent := Elkies28.K28Z023.datum759.exponent
  root0 := Elkies28.K28Z023.datum759.root
  root1 := Elkies28.K28Z023.datum760.root
  root2 := Elkies28.K28Z023.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71176, by decide⟩ ⟨71177, by decide⟩ ⟨71178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145522) = [(71176, 2), (71177, 2), (71178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum759 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum760 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum761 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum759 (mem355 Elkies28.K28Z023.datum759 hm0) ⟨71176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum760 (mem355 Elkies28.K28Z023.datum760 hm1) ⟨71177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum761 (mem355 Elkies28.K28Z023.datum761 hm2) ⟨71178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145522

namespace Row145523
local instance : Fact (Nat.Prime 900587) := ⟨Elkies28.K28Z023.datum766.prime⟩
noncomputable def split : SplitData 900587 where
  t0 := Elkies28.K28Z023.datum766.translatedRoot
  t1 := Elkies28.K28Z023.datum767.translatedRoot
  t2 := Elkies28.K28Z023.datum768.translatedRoot
  exponent := Elkies28.K28Z023.datum766.exponent
  root0 := Elkies28.K28Z023.datum766.root
  root1 := Elkies28.K28Z023.datum767.root
  root2 := Elkies28.K28Z023.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71183, by decide⟩ ⟨71184, by decide⟩ ⟨71185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145523) = [(71183, 2), (71184, 2), (71185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum766 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum767 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum768 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum766 (mem355 Elkies28.K28Z023.datum766 hm0) ⟨71183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum767 (mem355 Elkies28.K28Z023.datum767 hm1) ⟨71184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum768 (mem355 Elkies28.K28Z023.datum768 hm2) ⟨71185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145523

namespace Row145524
local instance : Fact (Nat.Prime 900589) := ⟨Elkies28.K28Z023.datum769.prime⟩
noncomputable def split : SplitData 900589 where
  t0 := Elkies28.K28Z023.datum769.translatedRoot
  t1 := Elkies28.K28Z023.datum770.translatedRoot
  t2 := Elkies28.K28Z023.datum771.translatedRoot
  exponent := Elkies28.K28Z023.datum769.exponent
  root0 := Elkies28.K28Z023.datum769.root
  root1 := Elkies28.K28Z023.datum770.root
  root2 := Elkies28.K28Z023.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71186, by decide⟩ ⟨71187, by decide⟩ ⟨71188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145524) = [(71186, 2), (71187, 2), (71188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum769 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum770 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum771 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum769 (mem355 Elkies28.K28Z023.datum769 hm0) ⟨71186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum770 (mem355 Elkies28.K28Z023.datum770 hm1) ⟨71187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum771 (mem355 Elkies28.K28Z023.datum771 hm2) ⟨71188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145524

namespace Row145525
local instance : Fact (Nat.Prime 900607) := ⟨Elkies28.K28Z023.datum773.prime⟩
noncomputable def split : SplitData 900607 where
  t0 := Elkies28.K28Z023.datum773.translatedRoot
  t1 := Elkies28.K28Z023.datum774.translatedRoot
  t2 := Elkies28.K28Z023.datum775.translatedRoot
  exponent := Elkies28.K28Z023.datum773.exponent
  root0 := Elkies28.K28Z023.datum773.root
  root1 := Elkies28.K28Z023.datum774.root
  root2 := Elkies28.K28Z023.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71190, by decide⟩ ⟨71191, by decide⟩ ⟨71192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145525) = [(71190, 2), (71191, 2), (71192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum773 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum774 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum775 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum773 (mem355 Elkies28.K28Z023.datum773 hm0) ⟨71190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum774 (mem355 Elkies28.K28Z023.datum774 hm1) ⟨71191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum775 (mem355 Elkies28.K28Z023.datum775 hm2) ⟨71192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145525

namespace Row145526
local instance : Fact (Nat.Prime 900689) := ⟨Elkies28.K28Z023.datum778.prime⟩
noncomputable def split : SplitData 900689 where
  t0 := Elkies28.K28Z023.datum778.translatedRoot
  t1 := Elkies28.K28Z023.datum779.translatedRoot
  t2 := Elkies28.K28Z023.datum780.translatedRoot
  exponent := Elkies28.K28Z023.datum778.exponent
  root0 := Elkies28.K28Z023.datum778.root
  root1 := Elkies28.K28Z023.datum779.root
  root2 := Elkies28.K28Z023.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71195, by decide⟩ ⟨71196, by decide⟩ ⟨71197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145526) = [(71195, 2), (71196, 2), (71197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum778 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum779 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum780 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum778 (mem355 Elkies28.K28Z023.datum778 hm0) ⟨71195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum779 (mem355 Elkies28.K28Z023.datum779 hm1) ⟨71196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum780 (mem355 Elkies28.K28Z023.datum780 hm2) ⟨71197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145526

namespace Row145527
local instance : Fact (Nat.Prime 900701) := ⟨Elkies28.K28Z023.datum781.prime⟩
noncomputable def split : SplitData 900701 where
  t0 := Elkies28.K28Z023.datum781.translatedRoot
  t1 := Elkies28.K28Z023.datum782.translatedRoot
  t2 := Elkies28.K28Z023.datum783.translatedRoot
  exponent := Elkies28.K28Z023.datum781.exponent
  root0 := Elkies28.K28Z023.datum781.root
  root1 := Elkies28.K28Z023.datum782.root
  root2 := Elkies28.K28Z023.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71198, by decide⟩ ⟨71199, by decide⟩ ⟨71200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145527) = [(71198, 2), (71199, 2), (71200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum781 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum782 ∈ Elkies28.K28C355.rawData := by simp [Elkies28.K28C355.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum783 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum781 (mem355 Elkies28.K28Z023.datum781 hm0) ⟨71198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum782 (mem355 Elkies28.K28Z023.datum782 hm1) ⟨71199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum783 (mem356 Elkies28.K28Z023.datum783 hm2) ⟨71200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145527

namespace Row145528
local instance : Fact (Nat.Prime 900761) := ⟨Elkies28.K28Z023.datum787.prime⟩
noncomputable def split : SplitData 900761 where
  t0 := Elkies28.K28Z023.datum787.translatedRoot
  t1 := Elkies28.K28Z023.datum788.translatedRoot
  t2 := Elkies28.K28Z023.datum789.translatedRoot
  exponent := Elkies28.K28Z023.datum787.exponent
  root0 := Elkies28.K28Z023.datum787.root
  root1 := Elkies28.K28Z023.datum788.root
  root2 := Elkies28.K28Z023.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71204, by decide⟩ ⟨71205, by decide⟩ ⟨71206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145528) = [(71204, 2), (71205, 2), (71206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum787 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum788 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum789 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum787 (mem356 Elkies28.K28Z023.datum787 hm0) ⟨71204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum788 (mem356 Elkies28.K28Z023.datum788 hm1) ⟨71205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum789 (mem356 Elkies28.K28Z023.datum789 hm2) ⟨71206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145528

namespace Row145529
local instance : Fact (Nat.Prime 900803) := ⟨Elkies28.K28Z023.datum793.prime⟩
noncomputable def split : SplitData 900803 where
  t0 := Elkies28.K28Z023.datum793.translatedRoot
  t1 := Elkies28.K28Z023.datum794.translatedRoot
  t2 := Elkies28.K28Z023.datum795.translatedRoot
  exponent := Elkies28.K28Z023.datum793.exponent
  root0 := Elkies28.K28Z023.datum793.root
  root1 := Elkies28.K28Z023.datum794.root
  root2 := Elkies28.K28Z023.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71210, by decide⟩ ⟨71211, by decide⟩ ⟨71212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145529) = [(71210, 2), (71211, 2), (71212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum793 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum794 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum795 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum793 (mem356 Elkies28.K28Z023.datum793 hm0) ⟨71210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum794 (mem356 Elkies28.K28Z023.datum794 hm1) ⟨71211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum795 (mem356 Elkies28.K28Z023.datum795 hm2) ⟨71212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145529

namespace Row145530
local instance : Fact (Nat.Prime 900817) := ⟨Elkies28.K28Z023.datum796.prime⟩
noncomputable def split : SplitData 900817 where
  t0 := Elkies28.K28Z023.datum796.translatedRoot
  t1 := Elkies28.K28Z023.datum797.translatedRoot
  t2 := Elkies28.K28Z023.datum798.translatedRoot
  exponent := Elkies28.K28Z023.datum796.exponent
  root0 := Elkies28.K28Z023.datum796.root
  root1 := Elkies28.K28Z023.datum797.root
  root2 := Elkies28.K28Z023.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71213, by decide⟩ ⟨71214, by decide⟩ ⟨71215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145530) = [(71213, 2), (71214, 2), (71215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum796 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum797 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum798 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum796 (mem356 Elkies28.K28Z023.datum796 hm0) ⟨71213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum797 (mem356 Elkies28.K28Z023.datum797 hm1) ⟨71214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum798 (mem356 Elkies28.K28Z023.datum798 hm2) ⟨71215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145530

namespace Row145531
local instance : Fact (Nat.Prime 900917) := ⟨Elkies28.K28Z023.datum800.prime⟩
noncomputable def split : SplitData 900917 where
  t0 := Elkies28.K28Z023.datum800.translatedRoot
  t1 := Elkies28.K28Z023.datum801.translatedRoot
  t2 := Elkies28.K28Z023.datum802.translatedRoot
  exponent := Elkies28.K28Z023.datum800.exponent
  root0 := Elkies28.K28Z023.datum800.root
  root1 := Elkies28.K28Z023.datum801.root
  root2 := Elkies28.K28Z023.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71217, by decide⟩ ⟨71218, by decide⟩ ⟨71219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145531) = [(71217, 2), (71218, 2), (71219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum800 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum801 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum802 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum800 (mem356 Elkies28.K28Z023.datum800 hm0) ⟨71217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum801 (mem356 Elkies28.K28Z023.datum801 hm1) ⟨71218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum802 (mem356 Elkies28.K28Z023.datum802 hm2) ⟨71219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145531

namespace Row145532
local instance : Fact (Nat.Prime 900931) := ⟨Elkies28.K28Z023.datum803.prime⟩
noncomputable def split : SplitData 900931 where
  t0 := Elkies28.K28Z023.datum803.translatedRoot
  t1 := Elkies28.K28Z023.datum804.translatedRoot
  t2 := Elkies28.K28Z023.datum805.translatedRoot
  exponent := Elkies28.K28Z023.datum803.exponent
  root0 := Elkies28.K28Z023.datum803.root
  root1 := Elkies28.K28Z023.datum804.root
  root2 := Elkies28.K28Z023.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71220, by decide⟩ ⟨71221, by decide⟩ ⟨71222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145532) = [(71220, 2), (71221, 2), (71222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum803 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum804 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum805 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum803 (mem356 Elkies28.K28Z023.datum803 hm0) ⟨71220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum804 (mem356 Elkies28.K28Z023.datum804 hm1) ⟨71221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum805 (mem356 Elkies28.K28Z023.datum805 hm2) ⟨71222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145532

namespace Row145533
local instance : Fact (Nat.Prime 900937) := ⟨Elkies28.K28Z023.datum806.prime⟩
noncomputable def split : SplitData 900937 where
  t0 := Elkies28.K28Z023.datum806.translatedRoot
  t1 := Elkies28.K28Z023.datum807.translatedRoot
  t2 := Elkies28.K28Z023.datum808.translatedRoot
  exponent := Elkies28.K28Z023.datum806.exponent
  root0 := Elkies28.K28Z023.datum806.root
  root1 := Elkies28.K28Z023.datum807.root
  root2 := Elkies28.K28Z023.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71223, by decide⟩ ⟨71224, by decide⟩ ⟨71225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145533) = [(71223, 2), (71224, 2), (71225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum806 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum807 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum808 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum806 (mem356 Elkies28.K28Z023.datum806 hm0) ⟨71223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum807 (mem356 Elkies28.K28Z023.datum807 hm1) ⟨71224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum808 (mem356 Elkies28.K28Z023.datum808 hm2) ⟨71225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145533

namespace Row145534
local instance : Fact (Nat.Prime 900973) := ⟨Elkies28.K28Z023.datum811.prime⟩
noncomputable def split : SplitData 900973 where
  t0 := Elkies28.K28Z023.datum811.translatedRoot
  t1 := Elkies28.K28Z023.datum812.translatedRoot
  t2 := Elkies28.K28Z023.datum813.translatedRoot
  exponent := Elkies28.K28Z023.datum811.exponent
  root0 := Elkies28.K28Z023.datum811.root
  root1 := Elkies28.K28Z023.datum812.root
  root2 := Elkies28.K28Z023.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71228, by decide⟩ ⟨71229, by decide⟩ ⟨71230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145534) = [(71228, 2), (71229, 2), (71230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum811 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum812 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum813 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum811 (mem356 Elkies28.K28Z023.datum811 hm0) ⟨71228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum812 (mem356 Elkies28.K28Z023.datum812 hm1) ⟨71229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum813 (mem356 Elkies28.K28Z023.datum813 hm2) ⟨71230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145534

namespace Row145535
local instance : Fact (Nat.Prime 901169) := ⟨Elkies28.K28Z023.datum820.prime⟩
noncomputable def split : SplitData 901169 where
  t0 := Elkies28.K28Z023.datum820.translatedRoot
  t1 := Elkies28.K28Z023.datum821.translatedRoot
  t2 := Elkies28.K28Z023.datum822.translatedRoot
  exponent := Elkies28.K28Z023.datum820.exponent
  root0 := Elkies28.K28Z023.datum820.root
  root1 := Elkies28.K28Z023.datum821.root
  root2 := Elkies28.K28Z023.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71237, by decide⟩ ⟨71238, by decide⟩ ⟨71239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145535) = [(71237, 2), (71238, 2), (71239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum820 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum821 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum822 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum820 (mem356 Elkies28.K28Z023.datum820 hm0) ⟨71237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum821 (mem356 Elkies28.K28Z023.datum821 hm1) ⟨71238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum822 (mem356 Elkies28.K28Z023.datum822 hm2) ⟨71239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145535

namespace Row145536
local instance : Fact (Nat.Prime 901213) := ⟨Elkies28.K28Z023.datum827.prime⟩
noncomputable def split : SplitData 901213 where
  t0 := Elkies28.K28Z023.datum827.translatedRoot
  t1 := Elkies28.K28Z023.datum828.translatedRoot
  t2 := Elkies28.K28Z023.datum829.translatedRoot
  exponent := Elkies28.K28Z023.datum827.exponent
  root0 := Elkies28.K28Z023.datum827.root
  root1 := Elkies28.K28Z023.datum828.root
  root2 := Elkies28.K28Z023.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71244, by decide⟩ ⟨71245, by decide⟩ ⟨71246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145536) = [(71244, 2), (71245, 2), (71246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum827 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum828 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum829 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum827 (mem356 Elkies28.K28Z023.datum827 hm0) ⟨71244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum828 (mem356 Elkies28.K28Z023.datum828 hm1) ⟨71245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum829 (mem356 Elkies28.K28Z023.datum829 hm2) ⟨71246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145536

namespace Row145537
local instance : Fact (Nat.Prime 901273) := ⟨Elkies28.K28Z023.datum831.prime⟩
noncomputable def split : SplitData 901273 where
  t0 := Elkies28.K28Z023.datum831.translatedRoot
  t1 := Elkies28.K28Z023.datum832.translatedRoot
  t2 := Elkies28.K28Z023.datum833.translatedRoot
  exponent := Elkies28.K28Z023.datum831.exponent
  root0 := Elkies28.K28Z023.datum831.root
  root1 := Elkies28.K28Z023.datum832.root
  root2 := Elkies28.K28Z023.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71248, by decide⟩ ⟨71249, by decide⟩ ⟨71250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145537) = [(71248, 2), (71249, 2), (71250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum831 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum832 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum833 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum831 (mem356 Elkies28.K28Z023.datum831 hm0) ⟨71248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum832 (mem356 Elkies28.K28Z023.datum832 hm1) ⟨71249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum833 (mem356 Elkies28.K28Z023.datum833 hm2) ⟨71250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145537

namespace Row145538
local instance : Fact (Nat.Prime 901427) := ⟨Elkies28.K28Z023.datum838.prime⟩
noncomputable def split : SplitData 901427 where
  t0 := Elkies28.K28Z023.datum838.translatedRoot
  t1 := Elkies28.K28Z023.datum839.translatedRoot
  t2 := Elkies28.K28Z023.datum840.translatedRoot
  exponent := Elkies28.K28Z023.datum838.exponent
  root0 := Elkies28.K28Z023.datum838.root
  root1 := Elkies28.K28Z023.datum839.root
  root2 := Elkies28.K28Z023.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71255, by decide⟩ ⟨71256, by decide⟩ ⟨71257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145538) = [(71255, 2), (71256, 2), (71257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum838 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum839 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum840 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum838 (mem356 Elkies28.K28Z023.datum838 hm0) ⟨71255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum839 (mem356 Elkies28.K28Z023.datum839 hm1) ⟨71256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum840 (mem356 Elkies28.K28Z023.datum840 hm2) ⟨71257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145538

namespace Row145539
local instance : Fact (Nat.Prime 901451) := ⟨Elkies28.K28Z023.datum843.prime⟩
noncomputable def split : SplitData 901451 where
  t0 := Elkies28.K28Z023.datum843.translatedRoot
  t1 := Elkies28.K28Z023.datum844.translatedRoot
  t2 := Elkies28.K28Z023.datum845.translatedRoot
  exponent := Elkies28.K28Z023.datum843.exponent
  root0 := Elkies28.K28Z023.datum843.root
  root1 := Elkies28.K28Z023.datum844.root
  root2 := Elkies28.K28Z023.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71260, by decide⟩ ⟨71261, by decide⟩ ⟨71262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145539) = [(71260, 2), (71261, 2), (71262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum843 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum844 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum845 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum843 (mem356 Elkies28.K28Z023.datum843 hm0) ⟨71260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum844 (mem356 Elkies28.K28Z023.datum844 hm1) ⟨71261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum845 (mem356 Elkies28.K28Z023.datum845 hm2) ⟨71262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145539

namespace Row145540
local instance : Fact (Nat.Prime 901457) := ⟨Elkies28.K28Z023.datum846.prime⟩
noncomputable def split : SplitData 901457 where
  t0 := Elkies28.K28Z023.datum846.translatedRoot
  t1 := Elkies28.K28Z023.datum847.translatedRoot
  t2 := Elkies28.K28Z023.datum848.translatedRoot
  exponent := Elkies28.K28Z023.datum846.exponent
  root0 := Elkies28.K28Z023.datum846.root
  root1 := Elkies28.K28Z023.datum847.root
  root2 := Elkies28.K28Z023.datum848.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71263, by decide⟩ ⟨71264, by decide⟩ ⟨71265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145540) = [(71263, 2), (71264, 2), (71265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum846 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum847 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum848 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum846 (mem356 Elkies28.K28Z023.datum846 hm0) ⟨71263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum847 (mem356 Elkies28.K28Z023.datum847 hm1) ⟨71264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum848 (mem356 Elkies28.K28Z023.datum848 hm2) ⟨71265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145540

namespace Row145541
local instance : Fact (Nat.Prime 901489) := ⟨Elkies28.K28Z023.datum850.prime⟩
noncomputable def split : SplitData 901489 where
  t0 := Elkies28.K28Z023.datum850.translatedRoot
  t1 := Elkies28.K28Z023.datum851.translatedRoot
  t2 := Elkies28.K28Z023.datum852.translatedRoot
  exponent := Elkies28.K28Z023.datum850.exponent
  root0 := Elkies28.K28Z023.datum850.root
  root1 := Elkies28.K28Z023.datum851.root
  root2 := Elkies28.K28Z023.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71267, by decide⟩ ⟨71268, by decide⟩ ⟨71269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145541) = [(71267, 2), (71268, 2), (71269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum850 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum851 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum852 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum850 (mem356 Elkies28.K28Z023.datum850 hm0) ⟨71267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum851 (mem356 Elkies28.K28Z023.datum851 hm1) ⟨71268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum852 (mem356 Elkies28.K28Z023.datum852 hm2) ⟨71269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145541

namespace Row145542
local instance : Fact (Nat.Prime 901679) := ⟨Elkies28.K28Z023.datum859.prime⟩
noncomputable def split : SplitData 901679 where
  t0 := Elkies28.K28Z023.datum859.translatedRoot
  t1 := Elkies28.K28Z023.datum860.translatedRoot
  t2 := Elkies28.K28Z023.datum861.translatedRoot
  exponent := Elkies28.K28Z023.datum859.exponent
  root0 := Elkies28.K28Z023.datum859.root
  root1 := Elkies28.K28Z023.datum860.root
  root2 := Elkies28.K28Z023.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71276, by decide⟩ ⟨71277, by decide⟩ ⟨71278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145542) = [(71276, 2), (71277, 2), (71278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum859 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum860 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum861 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum859 (mem356 Elkies28.K28Z023.datum859 hm0) ⟨71276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum860 (mem356 Elkies28.K28Z023.datum860 hm1) ⟨71277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum861 (mem356 Elkies28.K28Z023.datum861 hm2) ⟨71278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145542

namespace Row145543
local instance : Fact (Nat.Prime 901811) := ⟨Elkies28.K28Z023.datum867.prime⟩
noncomputable def split : SplitData 901811 where
  t0 := Elkies28.K28Z023.datum867.translatedRoot
  t1 := Elkies28.K28Z023.datum868.translatedRoot
  t2 := Elkies28.K28Z023.datum869.translatedRoot
  exponent := Elkies28.K28Z023.datum867.exponent
  root0 := Elkies28.K28Z023.datum867.root
  root1 := Elkies28.K28Z023.datum868.root
  root2 := Elkies28.K28Z023.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71284, by decide⟩ ⟨71285, by decide⟩ ⟨71286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145543) = [(71284, 2), (71285, 2), (71286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum867 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum868 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum869 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum867 (mem356 Elkies28.K28Z023.datum867 hm0) ⟨71284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum868 (mem356 Elkies28.K28Z023.datum868 hm1) ⟨71285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum869 (mem356 Elkies28.K28Z023.datum869 hm2) ⟨71286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145543

namespace Row145544
local instance : Fact (Nat.Prime 901841) := ⟨Elkies28.K28Z023.datum870.prime⟩
noncomputable def split : SplitData 901841 where
  t0 := Elkies28.K28Z023.datum870.translatedRoot
  t1 := Elkies28.K28Z023.datum871.translatedRoot
  t2 := Elkies28.K28Z023.datum872.translatedRoot
  exponent := Elkies28.K28Z023.datum870.exponent
  root0 := Elkies28.K28Z023.datum870.root
  root1 := Elkies28.K28Z023.datum871.root
  root2 := Elkies28.K28Z023.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71287, by decide⟩ ⟨71288, by decide⟩ ⟨71289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145544) = [(71287, 2), (71288, 2), (71289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum870 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum871 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum872 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum870 (mem356 Elkies28.K28Z023.datum870 hm0) ⟨71287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum871 (mem356 Elkies28.K28Z023.datum871 hm1) ⟨71288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum872 (mem356 Elkies28.K28Z023.datum872 hm2) ⟨71289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145544

namespace Row145545
local instance : Fact (Nat.Prime 901973) := ⟨Elkies28.K28Z023.datum879.prime⟩
noncomputable def split : SplitData 901973 where
  t0 := Elkies28.K28Z023.datum879.translatedRoot
  t1 := Elkies28.K28Z023.datum880.translatedRoot
  t2 := Elkies28.K28Z023.datum881.translatedRoot
  exponent := Elkies28.K28Z023.datum879.exponent
  root0 := Elkies28.K28Z023.datum879.root
  root1 := Elkies28.K28Z023.datum880.root
  root2 := Elkies28.K28Z023.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71296, by decide⟩ ⟨71297, by decide⟩ ⟨71298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145545) = [(71296, 2), (71297, 2), (71298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum879 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum880 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum881 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum879 (mem356 Elkies28.K28Z023.datum879 hm0) ⟨71296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum880 (mem356 Elkies28.K28Z023.datum880 hm1) ⟨71297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum881 (mem356 Elkies28.K28Z023.datum881 hm2) ⟨71298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145545

namespace Row145546
local instance : Fact (Nat.Prime 902053) := ⟨Elkies28.K28Z023.datum884.prime⟩
noncomputable def split : SplitData 902053 where
  t0 := Elkies28.K28Z023.datum884.translatedRoot
  t1 := Elkies28.K28Z023.datum885.translatedRoot
  t2 := Elkies28.K28Z023.datum886.translatedRoot
  exponent := Elkies28.K28Z023.datum884.exponent
  root0 := Elkies28.K28Z023.datum884.root
  root1 := Elkies28.K28Z023.datum885.root
  root2 := Elkies28.K28Z023.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71301, by decide⟩ ⟨71302, by decide⟩ ⟨71303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145546) = [(71301, 2), (71302, 2), (71303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum884 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum885 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum886 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum884 (mem356 Elkies28.K28Z023.datum884 hm0) ⟨71301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum885 (mem356 Elkies28.K28Z023.datum885 hm1) ⟨71302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum886 (mem356 Elkies28.K28Z023.datum886 hm2) ⟨71303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145546

namespace Row145547
local instance : Fact (Nat.Prime 902191) := ⟨Elkies28.K28Z023.datum892.prime⟩
noncomputable def split : SplitData 902191 where
  t0 := Elkies28.K28Z023.datum892.translatedRoot
  t1 := Elkies28.K28Z023.datum893.translatedRoot
  t2 := Elkies28.K28Z023.datum894.translatedRoot
  exponent := Elkies28.K28Z023.datum892.exponent
  root0 := Elkies28.K28Z023.datum892.root
  root1 := Elkies28.K28Z023.datum893.root
  root2 := Elkies28.K28Z023.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71309, by decide⟩ ⟨71310, by decide⟩ ⟨71311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145547) = [(71309, 2), (71310, 2), (71311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum892 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum893 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum894 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum892 (mem356 Elkies28.K28Z023.datum892 hm0) ⟨71309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum893 (mem356 Elkies28.K28Z023.datum893 hm1) ⟨71310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum894 (mem356 Elkies28.K28Z023.datum894 hm2) ⟨71311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145547

def part000 : List (Fin 149155) := [rowFin 145448, rowFin 145449, rowFin 145450, rowFin 145451, rowFin 145452, rowFin 145453, rowFin 145454, rowFin 145455, rowFin 145456, rowFin 145457]

def part001 : List (Fin 149155) := [rowFin 145458, rowFin 145459, rowFin 145460, rowFin 145461, rowFin 145462, rowFin 145463, rowFin 145464, rowFin 145465, rowFin 145466, rowFin 145467]

def part002 : List (Fin 149155) := [rowFin 145468, rowFin 145469, rowFin 145470, rowFin 145471, rowFin 145472, rowFin 145473, rowFin 145474, rowFin 145475, rowFin 145476, rowFin 145477]

def part003 : List (Fin 149155) := [rowFin 145478, rowFin 145479, rowFin 145480, rowFin 145481, rowFin 145482, rowFin 145483, rowFin 145484, rowFin 145485, rowFin 145486, rowFin 145487]

def part004 : List (Fin 149155) := [rowFin 145488, rowFin 145489, rowFin 145490, rowFin 145491, rowFin 145492, rowFin 145493, rowFin 145494, rowFin 145495, rowFin 145496, rowFin 145497]

def part005 : List (Fin 149155) := [rowFin 145498, rowFin 145499, rowFin 145500, rowFin 145501, rowFin 145502, rowFin 145503, rowFin 145504, rowFin 145505, rowFin 145506, rowFin 145507]

def part006 : List (Fin 149155) := [rowFin 145508, rowFin 145509, rowFin 145510, rowFin 145511, rowFin 145512, rowFin 145513, rowFin 145514, rowFin 145515, rowFin 145516, rowFin 145517]

def part007 : List (Fin 149155) := [rowFin 145518, rowFin 145519, rowFin 145520, rowFin 145521, rowFin 145522, rowFin 145523, rowFin 145524, rowFin 145525, rowFin 145526, rowFin 145527]

def part008 : List (Fin 149155) := [rowFin 145528, rowFin 145529, rowFin 145530, rowFin 145531, rowFin 145532, rowFin 145533, rowFin 145534, rowFin 145535, rowFin 145536, rowFin 145537]

def part009 : List (Fin 149155) := [rowFin 145538, rowFin 145539, rowFin 145540, rowFin 145541, rowFin 145542, rowFin 145543, rowFin 145544, rowFin 145545, rowFin 145546, rowFin 145547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145448.done (And.intro Row145449.done (And.intro Row145450.done (And.intro Row145451.done (And.intro Row145452.done (And.intro Row145453.done (And.intro Row145454.done (And.intro Row145455.done (And.intro Row145456.done (Row145457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145458.done (And.intro Row145459.done (And.intro Row145460.done (And.intro Row145461.done (And.intro Row145462.done (And.intro Row145463.done (And.intro Row145464.done (And.intro Row145465.done (And.intro Row145466.done (Row145467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145468.done (And.intro Row145469.done (And.intro Row145470.done (And.intro Row145471.done (And.intro Row145472.done (And.intro Row145473.done (And.intro Row145474.done (And.intro Row145475.done (And.intro Row145476.done (Row145477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145478.done (And.intro Row145479.done (And.intro Row145480.done (And.intro Row145481.done (And.intro Row145482.done (And.intro Row145483.done (And.intro Row145484.done (And.intro Row145485.done (And.intro Row145486.done (Row145487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145488.done (And.intro Row145489.done (And.intro Row145490.done (And.intro Row145491.done (And.intro Row145492.done (And.intro Row145493.done (And.intro Row145494.done (And.intro Row145495.done (And.intro Row145496.done (Row145497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145498.done (And.intro Row145499.done (And.intro Row145500.done (And.intro Row145501.done (And.intro Row145502.done (And.intro Row145503.done (And.intro Row145504.done (And.intro Row145505.done (And.intro Row145506.done (Row145507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145508.done (And.intro Row145509.done (And.intro Row145510.done (And.intro Row145511.done (And.intro Row145512.done (And.intro Row145513.done (And.intro Row145514.done (And.intro Row145515.done (And.intro Row145516.done (Row145517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145518.done (And.intro Row145519.done (And.intro Row145520.done (And.intro Row145521.done (And.intro Row145522.done (And.intro Row145523.done (And.intro Row145524.done (And.intro Row145525.done (And.intro Row145526.done (Row145527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145528.done (And.intro Row145529.done (And.intro Row145530.done (And.intro Row145531.done (And.intro Row145532.done (And.intro Row145533.done (And.intro Row145534.done (And.intro Row145535.done (And.intro Row145536.done (Row145537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145538.done (And.intro Row145539.done (And.intro Row145540.done (And.intro Row145541.done (And.intro Row145542.done (And.intro Row145543.done (And.intro Row145544.done (And.intro Row145545.done (And.intro Row145546.done (Row145547.done)))))))))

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
end Elkies28.ScalarShards.G119
