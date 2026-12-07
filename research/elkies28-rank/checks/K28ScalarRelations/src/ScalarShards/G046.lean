import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q023
import roots.K28Q024
import roots.K28Q025

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G046
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem134 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C134.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem135 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C135.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem136 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C136.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

private lemma mem137 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C137.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

namespace Row138148
local instance : Fact (Nat.Prime 312283) := ⟨Elkies28.K28Q023.datum347.prime⟩
noncomputable def split : SplitData 312283 where
  t0 := Elkies28.K28Q023.datum347.translatedRoot
  t1 := Elkies28.K28Q023.datum348.translatedRoot
  t2 := Elkies28.K28Q023.datum349.translatedRoot
  exponent := Elkies28.K28Q023.datum347.exponent
  root0 := Elkies28.K28Q023.datum347.root
  root1 := Elkies28.K28Q023.datum348.root
  root2 := Elkies28.K28Q023.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26964, by decide⟩ ⟨26965, by decide⟩ ⟨26966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138148) = [(26964, 2), (26965, 2), (26966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum347 (mem134 Elkies28.K28Q023.datum347 hm0) ⟨26964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum348 (mem134 Elkies28.K28Q023.datum348 hm1) ⟨26965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum349 (mem134 Elkies28.K28Q023.datum349 hm2) ⟨26966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138148

namespace Row138149
local instance : Fact (Nat.Prime 312353) := ⟨Elkies28.K28Q023.datum354.prime⟩
noncomputable def split : SplitData 312353 where
  t0 := Elkies28.K28Q023.datum354.translatedRoot
  t1 := Elkies28.K28Q023.datum355.translatedRoot
  t2 := Elkies28.K28Q023.datum356.translatedRoot
  exponent := Elkies28.K28Q023.datum354.exponent
  root0 := Elkies28.K28Q023.datum354.root
  root1 := Elkies28.K28Q023.datum355.root
  root2 := Elkies28.K28Q023.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26971, by decide⟩ ⟨26972, by decide⟩ ⟨26973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138149) = [(26971, 2), (26972, 2), (26973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum354 (mem134 Elkies28.K28Q023.datum354 hm0) ⟨26971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum355 (mem134 Elkies28.K28Q023.datum355 hm1) ⟨26972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum356 (mem134 Elkies28.K28Q023.datum356 hm2) ⟨26973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138149

namespace Row138150
local instance : Fact (Nat.Prime 312401) := ⟨Elkies28.K28Q023.datum359.prime⟩
noncomputable def split : SplitData 312401 where
  t0 := Elkies28.K28Q023.datum359.translatedRoot
  t1 := Elkies28.K28Q023.datum360.translatedRoot
  t2 := Elkies28.K28Q023.datum361.translatedRoot
  exponent := Elkies28.K28Q023.datum359.exponent
  root0 := Elkies28.K28Q023.datum359.root
  root1 := Elkies28.K28Q023.datum360.root
  root2 := Elkies28.K28Q023.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26976, by decide⟩ ⟨26977, by decide⟩ ⟨26978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138150) = [(26976, 2), (26977, 2), (26978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum359 (mem134 Elkies28.K28Q023.datum359 hm0) ⟨26976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum360 (mem134 Elkies28.K28Q023.datum360 hm1) ⟨26977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum361 (mem134 Elkies28.K28Q023.datum361 hm2) ⟨26978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138150

namespace Row138151
local instance : Fact (Nat.Prime 312527) := ⟨Elkies28.K28Q023.datum366.prime⟩
noncomputable def split : SplitData 312527 where
  t0 := Elkies28.K28Q023.datum366.translatedRoot
  t1 := Elkies28.K28Q023.datum367.translatedRoot
  t2 := Elkies28.K28Q023.datum368.translatedRoot
  exponent := Elkies28.K28Q023.datum366.exponent
  root0 := Elkies28.K28Q023.datum366.root
  root1 := Elkies28.K28Q023.datum367.root
  root2 := Elkies28.K28Q023.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26983, by decide⟩ ⟨26984, by decide⟩ ⟨26985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138151) = [(26983, 2), (26984, 2), (26985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum366 (mem134 Elkies28.K28Q023.datum366 hm0) ⟨26983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum367 (mem134 Elkies28.K28Q023.datum367 hm1) ⟨26984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum368 (mem134 Elkies28.K28Q023.datum368 hm2) ⟨26985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138151

namespace Row138152
local instance : Fact (Nat.Prime 312581) := ⟨Elkies28.K28Q023.datum371.prime⟩
noncomputable def split : SplitData 312581 where
  t0 := Elkies28.K28Q023.datum371.translatedRoot
  t1 := Elkies28.K28Q023.datum372.translatedRoot
  t2 := Elkies28.K28Q023.datum373.translatedRoot
  exponent := Elkies28.K28Q023.datum371.exponent
  root0 := Elkies28.K28Q023.datum371.root
  root1 := Elkies28.K28Q023.datum372.root
  root2 := Elkies28.K28Q023.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26988, by decide⟩ ⟨26989, by decide⟩ ⟨26990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138152) = [(26988, 2), (26989, 2), (26990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum371 (mem134 Elkies28.K28Q023.datum371 hm0) ⟨26988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum372 (mem134 Elkies28.K28Q023.datum372 hm1) ⟨26989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum373 (mem134 Elkies28.K28Q023.datum373 hm2) ⟨26990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138152

namespace Row138153
local instance : Fact (Nat.Prime 312679) := ⟨Elkies28.K28Q023.datum378.prime⟩
noncomputable def split : SplitData 312679 where
  t0 := Elkies28.K28Q023.datum378.translatedRoot
  t1 := Elkies28.K28Q023.datum379.translatedRoot
  t2 := Elkies28.K28Q023.datum380.translatedRoot
  exponent := Elkies28.K28Q023.datum378.exponent
  root0 := Elkies28.K28Q023.datum378.root
  root1 := Elkies28.K28Q023.datum379.root
  root2 := Elkies28.K28Q023.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26995, by decide⟩ ⟨26996, by decide⟩ ⟨26997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138153) = [(26995, 2), (26996, 2), (26997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum378 (mem134 Elkies28.K28Q023.datum378 hm0) ⟨26995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum379 (mem134 Elkies28.K28Q023.datum379 hm1) ⟨26996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum380 (mem134 Elkies28.K28Q023.datum380 hm2) ⟨26997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138153

namespace Row138154
local instance : Fact (Nat.Prime 312703) := ⟨Elkies28.K28Q023.datum381.prime⟩
noncomputable def split : SplitData 312703 where
  t0 := Elkies28.K28Q023.datum381.translatedRoot
  t1 := Elkies28.K28Q023.datum382.translatedRoot
  t2 := Elkies28.K28Q023.datum383.translatedRoot
  exponent := Elkies28.K28Q023.datum381.exponent
  root0 := Elkies28.K28Q023.datum381.root
  root1 := Elkies28.K28Q023.datum382.root
  root2 := Elkies28.K28Q023.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26998, by decide⟩ ⟨26999, by decide⟩ ⟨27000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138154) = [(26998, 2), (26999, 2), (27000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum381 (mem134 Elkies28.K28Q023.datum381 hm0) ⟨26998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum382 (mem134 Elkies28.K28Q023.datum382 hm1) ⟨26999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum383 (mem135 Elkies28.K28Q023.datum383 hm2) ⟨27000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138154

namespace Row138155
local instance : Fact (Nat.Prime 312737) := ⟨Elkies28.K28Q023.datum386.prime⟩
noncomputable def split : SplitData 312737 where
  t0 := Elkies28.K28Q023.datum386.translatedRoot
  t1 := Elkies28.K28Q023.datum387.translatedRoot
  t2 := Elkies28.K28Q023.datum388.translatedRoot
  exponent := Elkies28.K28Q023.datum386.exponent
  root0 := Elkies28.K28Q023.datum386.root
  root1 := Elkies28.K28Q023.datum387.root
  root2 := Elkies28.K28Q023.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27003, by decide⟩ ⟨27004, by decide⟩ ⟨27005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138155) = [(27003, 2), (27004, 2), (27005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum386 (mem135 Elkies28.K28Q023.datum386 hm0) ⟨27003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum387 (mem135 Elkies28.K28Q023.datum387 hm1) ⟨27004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum388 (mem135 Elkies28.K28Q023.datum388 hm2) ⟨27005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138155

namespace Row138156
local instance : Fact (Nat.Prime 312743) := ⟨Elkies28.K28Q023.datum389.prime⟩
noncomputable def split : SplitData 312743 where
  t0 := Elkies28.K28Q023.datum389.translatedRoot
  t1 := Elkies28.K28Q023.datum390.translatedRoot
  t2 := Elkies28.K28Q023.datum391.translatedRoot
  exponent := Elkies28.K28Q023.datum389.exponent
  root0 := Elkies28.K28Q023.datum389.root
  root1 := Elkies28.K28Q023.datum390.root
  root2 := Elkies28.K28Q023.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27006, by decide⟩ ⟨27007, by decide⟩ ⟨27008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138156) = [(27006, 2), (27007, 2), (27008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum389 (mem135 Elkies28.K28Q023.datum389 hm0) ⟨27006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum390 (mem135 Elkies28.K28Q023.datum390 hm1) ⟨27007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum391 (mem135 Elkies28.K28Q023.datum391 hm2) ⟨27008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138156

namespace Row138157
local instance : Fact (Nat.Prime 312773) := ⟨Elkies28.K28Q023.datum393.prime⟩
noncomputable def split : SplitData 312773 where
  t0 := Elkies28.K28Q023.datum393.translatedRoot
  t1 := Elkies28.K28Q023.datum394.translatedRoot
  t2 := Elkies28.K28Q023.datum395.translatedRoot
  exponent := Elkies28.K28Q023.datum393.exponent
  root0 := Elkies28.K28Q023.datum393.root
  root1 := Elkies28.K28Q023.datum394.root
  root2 := Elkies28.K28Q023.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27010, by decide⟩ ⟨27011, by decide⟩ ⟨27012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138157) = [(27010, 2), (27011, 2), (27012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum393 (mem135 Elkies28.K28Q023.datum393 hm0) ⟨27010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum394 (mem135 Elkies28.K28Q023.datum394 hm1) ⟨27011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum395 (mem135 Elkies28.K28Q023.datum395 hm2) ⟨27012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138157

namespace Row138158
local instance : Fact (Nat.Prime 312779) := ⟨Elkies28.K28Q023.datum396.prime⟩
noncomputable def split : SplitData 312779 where
  t0 := Elkies28.K28Q023.datum396.translatedRoot
  t1 := Elkies28.K28Q023.datum397.translatedRoot
  t2 := Elkies28.K28Q023.datum398.translatedRoot
  exponent := Elkies28.K28Q023.datum396.exponent
  root0 := Elkies28.K28Q023.datum396.root
  root1 := Elkies28.K28Q023.datum397.root
  root2 := Elkies28.K28Q023.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27013, by decide⟩ ⟨27014, by decide⟩ ⟨27015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138158) = [(27013, 2), (27014, 2), (27015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum396 (mem135 Elkies28.K28Q023.datum396 hm0) ⟨27013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum397 (mem135 Elkies28.K28Q023.datum397 hm1) ⟨27014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum398 (mem135 Elkies28.K28Q023.datum398 hm2) ⟨27015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138158

namespace Row138159
local instance : Fact (Nat.Prime 312839) := ⟨Elkies28.K28Q023.datum399.prime⟩
noncomputable def split : SplitData 312839 where
  t0 := Elkies28.K28Q023.datum399.translatedRoot
  t1 := Elkies28.K28Q024.datum000.translatedRoot
  t2 := Elkies28.K28Q024.datum001.translatedRoot
  exponent := Elkies28.K28Q023.datum399.exponent
  root0 := Elkies28.K28Q023.datum399.root
  root1 := Elkies28.K28Q024.datum000.root
  root2 := Elkies28.K28Q024.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27016, by decide⟩ ⟨27017, by decide⟩ ⟨27018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138159) = [(27016, 2), (27017, 2), (27018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum399 (mem135 Elkies28.K28Q023.datum399 hm0) ⟨27016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum000 (mem135 Elkies28.K28Q024.datum000 hm1) ⟨27017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum001 (mem135 Elkies28.K28Q024.datum001 hm2) ⟨27018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138159

namespace Row138160
local instance : Fact (Nat.Prime 312931) := ⟨Elkies28.K28Q024.datum005.prime⟩
noncomputable def split : SplitData 312931 where
  t0 := Elkies28.K28Q024.datum005.translatedRoot
  t1 := Elkies28.K28Q024.datum006.translatedRoot
  t2 := Elkies28.K28Q024.datum007.translatedRoot
  exponent := Elkies28.K28Q024.datum005.exponent
  root0 := Elkies28.K28Q024.datum005.root
  root1 := Elkies28.K28Q024.datum006.root
  root2 := Elkies28.K28Q024.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27022, by decide⟩ ⟨27023, by decide⟩ ⟨27024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138160) = [(27022, 2), (27023, 2), (27024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum005 (mem135 Elkies28.K28Q024.datum005 hm0) ⟨27022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum006 (mem135 Elkies28.K28Q024.datum006 hm1) ⟨27023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum007 (mem135 Elkies28.K28Q024.datum007 hm2) ⟨27024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138160

namespace Row138161
local instance : Fact (Nat.Prime 313081) := ⟨Elkies28.K28Q024.datum015.prime⟩
noncomputable def split : SplitData 313081 where
  t0 := Elkies28.K28Q024.datum015.translatedRoot
  t1 := Elkies28.K28Q024.datum016.translatedRoot
  t2 := Elkies28.K28Q024.datum017.translatedRoot
  exponent := Elkies28.K28Q024.datum015.exponent
  root0 := Elkies28.K28Q024.datum015.root
  root1 := Elkies28.K28Q024.datum016.root
  root2 := Elkies28.K28Q024.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27032, by decide⟩ ⟨27033, by decide⟩ ⟨27034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138161) = [(27032, 2), (27033, 2), (27034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum015 (mem135 Elkies28.K28Q024.datum015 hm0) ⟨27032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum016 (mem135 Elkies28.K28Q024.datum016 hm1) ⟨27033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum017 (mem135 Elkies28.K28Q024.datum017 hm2) ⟨27034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138161

namespace Row138162
local instance : Fact (Nat.Prime 313153) := ⟨Elkies28.K28Q024.datum020.prime⟩
noncomputable def split : SplitData 313153 where
  t0 := Elkies28.K28Q024.datum020.translatedRoot
  t1 := Elkies28.K28Q024.datum021.translatedRoot
  t2 := Elkies28.K28Q024.datum022.translatedRoot
  exponent := Elkies28.K28Q024.datum020.exponent
  root0 := Elkies28.K28Q024.datum020.root
  root1 := Elkies28.K28Q024.datum021.root
  root2 := Elkies28.K28Q024.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27037, by decide⟩ ⟨27038, by decide⟩ ⟨27039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138162) = [(27037, 2), (27038, 2), (27039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum020 (mem135 Elkies28.K28Q024.datum020 hm0) ⟨27037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum021 (mem135 Elkies28.K28Q024.datum021 hm1) ⟨27038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum022 (mem135 Elkies28.K28Q024.datum022 hm2) ⟨27039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138162

namespace Row138163
local instance : Fact (Nat.Prime 313273) := ⟨Elkies28.K28Q024.datum027.prime⟩
noncomputable def split : SplitData 313273 where
  t0 := Elkies28.K28Q024.datum027.translatedRoot
  t1 := Elkies28.K28Q024.datum028.translatedRoot
  t2 := Elkies28.K28Q024.datum029.translatedRoot
  exponent := Elkies28.K28Q024.datum027.exponent
  root0 := Elkies28.K28Q024.datum027.root
  root1 := Elkies28.K28Q024.datum028.root
  root2 := Elkies28.K28Q024.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27044, by decide⟩ ⟨27045, by decide⟩ ⟨27046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138163) = [(27044, 2), (27045, 2), (27046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum027 (mem135 Elkies28.K28Q024.datum027 hm0) ⟨27044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum028 (mem135 Elkies28.K28Q024.datum028 hm1) ⟨27045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum029 (mem135 Elkies28.K28Q024.datum029 hm2) ⟨27046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138163

namespace Row138164
local instance : Fact (Nat.Prime 313477) := ⟨Elkies28.K28Q024.datum039.prime⟩
noncomputable def split : SplitData 313477 where
  t0 := Elkies28.K28Q024.datum039.translatedRoot
  t1 := Elkies28.K28Q024.datum040.translatedRoot
  t2 := Elkies28.K28Q024.datum041.translatedRoot
  exponent := Elkies28.K28Q024.datum039.exponent
  root0 := Elkies28.K28Q024.datum039.root
  root1 := Elkies28.K28Q024.datum040.root
  root2 := Elkies28.K28Q024.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27056, by decide⟩ ⟨27057, by decide⟩ ⟨27058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138164) = [(27056, 2), (27057, 2), (27058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum039 (mem135 Elkies28.K28Q024.datum039 hm0) ⟨27056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum040 (mem135 Elkies28.K28Q024.datum040 hm1) ⟨27057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum041 (mem135 Elkies28.K28Q024.datum041 hm2) ⟨27058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138164

namespace Row138165
local instance : Fact (Nat.Prime 313507) := ⟨Elkies28.K28Q024.datum042.prime⟩
noncomputable def split : SplitData 313507 where
  t0 := Elkies28.K28Q024.datum042.translatedRoot
  t1 := Elkies28.K28Q024.datum043.translatedRoot
  t2 := Elkies28.K28Q024.datum044.translatedRoot
  exponent := Elkies28.K28Q024.datum042.exponent
  root0 := Elkies28.K28Q024.datum042.root
  root1 := Elkies28.K28Q024.datum043.root
  root2 := Elkies28.K28Q024.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27059, by decide⟩ ⟨27060, by decide⟩ ⟨27061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138165) = [(27059, 2), (27060, 2), (27061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum042 (mem135 Elkies28.K28Q024.datum042 hm0) ⟨27059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum043 (mem135 Elkies28.K28Q024.datum043 hm1) ⟨27060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum044 (mem135 Elkies28.K28Q024.datum044 hm2) ⟨27061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138165

namespace Row138166
local instance : Fact (Nat.Prime 313517) := ⟨Elkies28.K28Q024.datum045.prime⟩
noncomputable def split : SplitData 313517 where
  t0 := Elkies28.K28Q024.datum045.translatedRoot
  t1 := Elkies28.K28Q024.datum046.translatedRoot
  t2 := Elkies28.K28Q024.datum047.translatedRoot
  exponent := Elkies28.K28Q024.datum045.exponent
  root0 := Elkies28.K28Q024.datum045.root
  root1 := Elkies28.K28Q024.datum046.root
  root2 := Elkies28.K28Q024.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27062, by decide⟩ ⟨27063, by decide⟩ ⟨27064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138166) = [(27062, 2), (27063, 2), (27064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum045 (mem135 Elkies28.K28Q024.datum045 hm0) ⟨27062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum046 (mem135 Elkies28.K28Q024.datum046 hm1) ⟨27063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum047 (mem135 Elkies28.K28Q024.datum047 hm2) ⟨27064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138166

namespace Row138167
local instance : Fact (Nat.Prime 313561) := ⟨Elkies28.K28Q024.datum051.prime⟩
noncomputable def split : SplitData 313561 where
  t0 := Elkies28.K28Q024.datum051.translatedRoot
  t1 := Elkies28.K28Q024.datum052.translatedRoot
  t2 := Elkies28.K28Q024.datum053.translatedRoot
  exponent := Elkies28.K28Q024.datum051.exponent
  root0 := Elkies28.K28Q024.datum051.root
  root1 := Elkies28.K28Q024.datum052.root
  root2 := Elkies28.K28Q024.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27068, by decide⟩ ⟨27069, by decide⟩ ⟨27070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138167) = [(27068, 2), (27069, 2), (27070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum051 (mem135 Elkies28.K28Q024.datum051 hm0) ⟨27068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum052 (mem135 Elkies28.K28Q024.datum052 hm1) ⟨27069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum053 (mem135 Elkies28.K28Q024.datum053 hm2) ⟨27070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138167

namespace Row138168
local instance : Fact (Nat.Prime 313571) := ⟨Elkies28.K28Q024.datum055.prime⟩
noncomputable def split : SplitData 313571 where
  t0 := Elkies28.K28Q024.datum055.translatedRoot
  t1 := Elkies28.K28Q024.datum056.translatedRoot
  t2 := Elkies28.K28Q024.datum057.translatedRoot
  exponent := Elkies28.K28Q024.datum055.exponent
  root0 := Elkies28.K28Q024.datum055.root
  root1 := Elkies28.K28Q024.datum056.root
  root2 := Elkies28.K28Q024.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27072, by decide⟩ ⟨27073, by decide⟩ ⟨27074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138168) = [(27072, 2), (27073, 2), (27074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum055 (mem135 Elkies28.K28Q024.datum055 hm0) ⟨27072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum056 (mem135 Elkies28.K28Q024.datum056 hm1) ⟨27073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum057 (mem135 Elkies28.K28Q024.datum057 hm2) ⟨27074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138168

namespace Row138169
local instance : Fact (Nat.Prime 313583) := ⟨Elkies28.K28Q024.datum058.prime⟩
noncomputable def split : SplitData 313583 where
  t0 := Elkies28.K28Q024.datum058.translatedRoot
  t1 := Elkies28.K28Q024.datum059.translatedRoot
  t2 := Elkies28.K28Q024.datum060.translatedRoot
  exponent := Elkies28.K28Q024.datum058.exponent
  root0 := Elkies28.K28Q024.datum058.root
  root1 := Elkies28.K28Q024.datum059.root
  root2 := Elkies28.K28Q024.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27075, by decide⟩ ⟨27076, by decide⟩ ⟨27077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138169) = [(27075, 2), (27076, 2), (27077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum058 (mem135 Elkies28.K28Q024.datum058 hm0) ⟨27075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum059 (mem135 Elkies28.K28Q024.datum059 hm1) ⟨27076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum060 (mem135 Elkies28.K28Q024.datum060 hm2) ⟨27077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138169

namespace Row138170
local instance : Fact (Nat.Prime 313699) := ⟨Elkies28.K28Q024.datum066.prime⟩
noncomputable def split : SplitData 313699 where
  t0 := Elkies28.K28Q024.datum066.translatedRoot
  t1 := Elkies28.K28Q024.datum067.translatedRoot
  t2 := Elkies28.K28Q024.datum068.translatedRoot
  exponent := Elkies28.K28Q024.datum066.exponent
  root0 := Elkies28.K28Q024.datum066.root
  root1 := Elkies28.K28Q024.datum067.root
  root2 := Elkies28.K28Q024.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27083, by decide⟩ ⟨27084, by decide⟩ ⟨27085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138170) = [(27083, 2), (27084, 2), (27085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum066 (mem135 Elkies28.K28Q024.datum066 hm0) ⟨27083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum067 (mem135 Elkies28.K28Q024.datum067 hm1) ⟨27084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum068 (mem135 Elkies28.K28Q024.datum068 hm2) ⟨27085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138170

namespace Row138171
local instance : Fact (Nat.Prime 313717) := ⟨Elkies28.K28Q024.datum069.prime⟩
noncomputable def split : SplitData 313717 where
  t0 := Elkies28.K28Q024.datum069.translatedRoot
  t1 := Elkies28.K28Q024.datum070.translatedRoot
  t2 := Elkies28.K28Q024.datum071.translatedRoot
  exponent := Elkies28.K28Q024.datum069.exponent
  root0 := Elkies28.K28Q024.datum069.root
  root1 := Elkies28.K28Q024.datum070.root
  root2 := Elkies28.K28Q024.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27086, by decide⟩ ⟨27087, by decide⟩ ⟨27088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138171) = [(27086, 2), (27087, 2), (27088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum069 (mem135 Elkies28.K28Q024.datum069 hm0) ⟨27086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum070 (mem135 Elkies28.K28Q024.datum070 hm1) ⟨27087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum071 (mem135 Elkies28.K28Q024.datum071 hm2) ⟨27088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138171

namespace Row138172
local instance : Fact (Nat.Prime 313739) := ⟨Elkies28.K28Q024.datum074.prime⟩
noncomputable def split : SplitData 313739 where
  t0 := Elkies28.K28Q024.datum074.translatedRoot
  t1 := Elkies28.K28Q024.datum075.translatedRoot
  t2 := Elkies28.K28Q024.datum076.translatedRoot
  exponent := Elkies28.K28Q024.datum074.exponent
  root0 := Elkies28.K28Q024.datum074.root
  root1 := Elkies28.K28Q024.datum075.root
  root2 := Elkies28.K28Q024.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27091, by decide⟩ ⟨27092, by decide⟩ ⟨27093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138172) = [(27091, 2), (27092, 2), (27093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum074 (mem135 Elkies28.K28Q024.datum074 hm0) ⟨27091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum075 (mem135 Elkies28.K28Q024.datum075 hm1) ⟨27092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum076 (mem135 Elkies28.K28Q024.datum076 hm2) ⟨27093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138172

namespace Row138173
local instance : Fact (Nat.Prime 313763) := ⟨Elkies28.K28Q024.datum078.prime⟩
noncomputable def split : SplitData 313763 where
  t0 := Elkies28.K28Q024.datum078.translatedRoot
  t1 := Elkies28.K28Q024.datum079.translatedRoot
  t2 := Elkies28.K28Q024.datum080.translatedRoot
  exponent := Elkies28.K28Q024.datum078.exponent
  root0 := Elkies28.K28Q024.datum078.root
  root1 := Elkies28.K28Q024.datum079.root
  root2 := Elkies28.K28Q024.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27095, by decide⟩ ⟨27096, by decide⟩ ⟨27097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138173) = [(27095, 2), (27096, 2), (27097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum078 (mem135 Elkies28.K28Q024.datum078 hm0) ⟨27095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum079 (mem135 Elkies28.K28Q024.datum079 hm1) ⟨27096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum080 (mem135 Elkies28.K28Q024.datum080 hm2) ⟨27097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138173

namespace Row138174
local instance : Fact (Nat.Prime 313829) := ⟨Elkies28.K28Q024.datum083.prime⟩
noncomputable def split : SplitData 313829 where
  t0 := Elkies28.K28Q024.datum083.translatedRoot
  t1 := Elkies28.K28Q024.datum084.translatedRoot
  t2 := Elkies28.K28Q024.datum085.translatedRoot
  exponent := Elkies28.K28Q024.datum083.exponent
  root0 := Elkies28.K28Q024.datum083.root
  root1 := Elkies28.K28Q024.datum084.root
  root2 := Elkies28.K28Q024.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27100, by decide⟩ ⟨27101, by decide⟩ ⟨27102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138174) = [(27100, 2), (27101, 2), (27102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum083 (mem135 Elkies28.K28Q024.datum083 hm0) ⟨27100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum084 (mem135 Elkies28.K28Q024.datum084 hm1) ⟨27101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum085 (mem135 Elkies28.K28Q024.datum085 hm2) ⟨27102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138174

namespace Row138175
local instance : Fact (Nat.Prime 313853) := ⟨Elkies28.K28Q024.datum086.prime⟩
noncomputable def split : SplitData 313853 where
  t0 := Elkies28.K28Q024.datum086.translatedRoot
  t1 := Elkies28.K28Q024.datum087.translatedRoot
  t2 := Elkies28.K28Q024.datum088.translatedRoot
  exponent := Elkies28.K28Q024.datum086.exponent
  root0 := Elkies28.K28Q024.datum086.root
  root1 := Elkies28.K28Q024.datum087.root
  root2 := Elkies28.K28Q024.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27103, by decide⟩ ⟨27104, by decide⟩ ⟨27105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138175) = [(27103, 2), (27104, 2), (27105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum086 (mem135 Elkies28.K28Q024.datum086 hm0) ⟨27103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum087 (mem135 Elkies28.K28Q024.datum087 hm1) ⟨27104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum088 (mem135 Elkies28.K28Q024.datum088 hm2) ⟨27105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138175

namespace Row138176
local instance : Fact (Nat.Prime 313909) := ⟨Elkies28.K28Q024.datum091.prime⟩
noncomputable def split : SplitData 313909 where
  t0 := Elkies28.K28Q024.datum091.translatedRoot
  t1 := Elkies28.K28Q024.datum092.translatedRoot
  t2 := Elkies28.K28Q024.datum093.translatedRoot
  exponent := Elkies28.K28Q024.datum091.exponent
  root0 := Elkies28.K28Q024.datum091.root
  root1 := Elkies28.K28Q024.datum092.root
  root2 := Elkies28.K28Q024.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27108, by decide⟩ ⟨27109, by decide⟩ ⟨27110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138176) = [(27108, 2), (27109, 2), (27110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum091 (mem135 Elkies28.K28Q024.datum091 hm0) ⟨27108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum092 (mem135 Elkies28.K28Q024.datum092 hm1) ⟨27109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum093 (mem135 Elkies28.K28Q024.datum093 hm2) ⟨27110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138176

namespace Row138177
local instance : Fact (Nat.Prime 313931) := ⟨Elkies28.K28Q024.datum094.prime⟩
noncomputable def split : SplitData 313931 where
  t0 := Elkies28.K28Q024.datum094.translatedRoot
  t1 := Elkies28.K28Q024.datum095.translatedRoot
  t2 := Elkies28.K28Q024.datum096.translatedRoot
  exponent := Elkies28.K28Q024.datum094.exponent
  root0 := Elkies28.K28Q024.datum094.root
  root1 := Elkies28.K28Q024.datum095.root
  root2 := Elkies28.K28Q024.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27111, by decide⟩ ⟨27112, by decide⟩ ⟨27113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138177) = [(27111, 2), (27112, 2), (27113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum094 (mem135 Elkies28.K28Q024.datum094 hm0) ⟨27111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum095 (mem135 Elkies28.K28Q024.datum095 hm1) ⟨27112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum096 (mem135 Elkies28.K28Q024.datum096 hm2) ⟨27113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138177

namespace Row138178
local instance : Fact (Nat.Prime 314161) := ⟨Elkies28.K28Q024.datum109.prime⟩
noncomputable def split : SplitData 314161 where
  t0 := Elkies28.K28Q024.datum109.translatedRoot
  t1 := Elkies28.K28Q024.datum110.translatedRoot
  t2 := Elkies28.K28Q024.datum111.translatedRoot
  exponent := Elkies28.K28Q024.datum109.exponent
  root0 := Elkies28.K28Q024.datum109.root
  root1 := Elkies28.K28Q024.datum110.root
  root2 := Elkies28.K28Q024.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27126, by decide⟩ ⟨27127, by decide⟩ ⟨27128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138178) = [(27126, 2), (27127, 2), (27128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum109 (mem135 Elkies28.K28Q024.datum109 hm0) ⟨27126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum110 (mem135 Elkies28.K28Q024.datum110 hm1) ⟨27127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum111 (mem135 Elkies28.K28Q024.datum111 hm2) ⟨27128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138178

namespace Row138179
local instance : Fact (Nat.Prime 314257) := ⟨Elkies28.K28Q024.datum118.prime⟩
noncomputable def split : SplitData 314257 where
  t0 := Elkies28.K28Q024.datum118.translatedRoot
  t1 := Elkies28.K28Q024.datum119.translatedRoot
  t2 := Elkies28.K28Q024.datum120.translatedRoot
  exponent := Elkies28.K28Q024.datum118.exponent
  root0 := Elkies28.K28Q024.datum118.root
  root1 := Elkies28.K28Q024.datum119.root
  root2 := Elkies28.K28Q024.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27135, by decide⟩ ⟨27136, by decide⟩ ⟨27137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138179) = [(27135, 2), (27136, 2), (27137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum118 (mem135 Elkies28.K28Q024.datum118 hm0) ⟨27135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum119 (mem135 Elkies28.K28Q024.datum119 hm1) ⟨27136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum120 (mem135 Elkies28.K28Q024.datum120 hm2) ⟨27137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138179

namespace Row138180
local instance : Fact (Nat.Prime 314267) := ⟨Elkies28.K28Q024.datum122.prime⟩
noncomputable def split : SplitData 314267 where
  t0 := Elkies28.K28Q024.datum122.translatedRoot
  t1 := Elkies28.K28Q024.datum123.translatedRoot
  t2 := Elkies28.K28Q024.datum124.translatedRoot
  exponent := Elkies28.K28Q024.datum122.exponent
  root0 := Elkies28.K28Q024.datum122.root
  root1 := Elkies28.K28Q024.datum123.root
  root2 := Elkies28.K28Q024.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27139, by decide⟩ ⟨27140, by decide⟩ ⟨27141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138180) = [(27139, 2), (27140, 2), (27141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum122 (mem135 Elkies28.K28Q024.datum122 hm0) ⟨27139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum123 (mem135 Elkies28.K28Q024.datum123 hm1) ⟨27140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum124 (mem135 Elkies28.K28Q024.datum124 hm2) ⟨27141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138180

namespace Row138181
local instance : Fact (Nat.Prime 314339) := ⟨Elkies28.K28Q024.datum127.prime⟩
noncomputable def split : SplitData 314339 where
  t0 := Elkies28.K28Q024.datum127.translatedRoot
  t1 := Elkies28.K28Q024.datum128.translatedRoot
  t2 := Elkies28.K28Q024.datum129.translatedRoot
  exponent := Elkies28.K28Q024.datum127.exponent
  root0 := Elkies28.K28Q024.datum127.root
  root1 := Elkies28.K28Q024.datum128.root
  root2 := Elkies28.K28Q024.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27144, by decide⟩ ⟨27145, by decide⟩ ⟨27146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138181) = [(27144, 2), (27145, 2), (27146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum127 (mem135 Elkies28.K28Q024.datum127 hm0) ⟨27144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum128 (mem135 Elkies28.K28Q024.datum128 hm1) ⟨27145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum129 (mem135 Elkies28.K28Q024.datum129 hm2) ⟨27146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138181

namespace Row138182
local instance : Fact (Nat.Prime 314351) := ⟨Elkies28.K28Q024.datum130.prime⟩
noncomputable def split : SplitData 314351 where
  t0 := Elkies28.K28Q024.datum130.translatedRoot
  t1 := Elkies28.K28Q024.datum131.translatedRoot
  t2 := Elkies28.K28Q024.datum132.translatedRoot
  exponent := Elkies28.K28Q024.datum130.exponent
  root0 := Elkies28.K28Q024.datum130.root
  root1 := Elkies28.K28Q024.datum131.root
  root2 := Elkies28.K28Q024.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27147, by decide⟩ ⟨27148, by decide⟩ ⟨27149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138182) = [(27147, 2), (27148, 2), (27149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum130 (mem135 Elkies28.K28Q024.datum130 hm0) ⟨27147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum131 (mem135 Elkies28.K28Q024.datum131 hm1) ⟨27148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum132 (mem135 Elkies28.K28Q024.datum132 hm2) ⟨27149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138182

namespace Row138183
local instance : Fact (Nat.Prime 314399) := ⟨Elkies28.K28Q024.datum134.prime⟩
noncomputable def split : SplitData 314399 where
  t0 := Elkies28.K28Q024.datum134.translatedRoot
  t1 := Elkies28.K28Q024.datum135.translatedRoot
  t2 := Elkies28.K28Q024.datum136.translatedRoot
  exponent := Elkies28.K28Q024.datum134.exponent
  root0 := Elkies28.K28Q024.datum134.root
  root1 := Elkies28.K28Q024.datum135.root
  root2 := Elkies28.K28Q024.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27151, by decide⟩ ⟨27152, by decide⟩ ⟨27153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138183) = [(27151, 2), (27152, 2), (27153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum134 (mem135 Elkies28.K28Q024.datum134 hm0) ⟨27151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum135 (mem135 Elkies28.K28Q024.datum135 hm1) ⟨27152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum136 (mem135 Elkies28.K28Q024.datum136 hm2) ⟨27153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138183

namespace Row138184
local instance : Fact (Nat.Prime 314407) := ⟨Elkies28.K28Q024.datum137.prime⟩
noncomputable def split : SplitData 314407 where
  t0 := Elkies28.K28Q024.datum137.translatedRoot
  t1 := Elkies28.K28Q024.datum138.translatedRoot
  t2 := Elkies28.K28Q024.datum139.translatedRoot
  exponent := Elkies28.K28Q024.datum137.exponent
  root0 := Elkies28.K28Q024.datum137.root
  root1 := Elkies28.K28Q024.datum138.root
  root2 := Elkies28.K28Q024.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27154, by decide⟩ ⟨27155, by decide⟩ ⟨27156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138184) = [(27154, 2), (27155, 2), (27156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum137 (mem135 Elkies28.K28Q024.datum137 hm0) ⟨27154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum138 (mem135 Elkies28.K28Q024.datum138 hm1) ⟨27155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum139 (mem135 Elkies28.K28Q024.datum139 hm2) ⟨27156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138184

namespace Row138185
local instance : Fact (Nat.Prime 314423) := ⟨Elkies28.K28Q024.datum140.prime⟩
noncomputable def split : SplitData 314423 where
  t0 := Elkies28.K28Q024.datum140.translatedRoot
  t1 := Elkies28.K28Q024.datum141.translatedRoot
  t2 := Elkies28.K28Q024.datum142.translatedRoot
  exponent := Elkies28.K28Q024.datum140.exponent
  root0 := Elkies28.K28Q024.datum140.root
  root1 := Elkies28.K28Q024.datum141.root
  root2 := Elkies28.K28Q024.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27157, by decide⟩ ⟨27158, by decide⟩ ⟨27159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138185) = [(27157, 2), (27158, 2), (27159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum140 (mem135 Elkies28.K28Q024.datum140 hm0) ⟨27157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum141 (mem135 Elkies28.K28Q024.datum141 hm1) ⟨27158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum142 (mem135 Elkies28.K28Q024.datum142 hm2) ⟨27159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138185

namespace Row138186
local instance : Fact (Nat.Prime 314513) := ⟨Elkies28.K28Q024.datum145.prime⟩
noncomputable def split : SplitData 314513 where
  t0 := Elkies28.K28Q024.datum145.translatedRoot
  t1 := Elkies28.K28Q024.datum146.translatedRoot
  t2 := Elkies28.K28Q024.datum147.translatedRoot
  exponent := Elkies28.K28Q024.datum145.exponent
  root0 := Elkies28.K28Q024.datum145.root
  root1 := Elkies28.K28Q024.datum146.root
  root2 := Elkies28.K28Q024.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27162, by decide⟩ ⟨27163, by decide⟩ ⟨27164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138186) = [(27162, 2), (27163, 2), (27164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum145 (mem135 Elkies28.K28Q024.datum145 hm0) ⟨27162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum146 (mem135 Elkies28.K28Q024.datum146 hm1) ⟨27163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum147 (mem135 Elkies28.K28Q024.datum147 hm2) ⟨27164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138186

namespace Row138187
local instance : Fact (Nat.Prime 314527) := ⟨Elkies28.K28Q024.datum148.prime⟩
noncomputable def split : SplitData 314527 where
  t0 := Elkies28.K28Q024.datum148.translatedRoot
  t1 := Elkies28.K28Q024.datum149.translatedRoot
  t2 := Elkies28.K28Q024.datum150.translatedRoot
  exponent := Elkies28.K28Q024.datum148.exponent
  root0 := Elkies28.K28Q024.datum148.root
  root1 := Elkies28.K28Q024.datum149.root
  root2 := Elkies28.K28Q024.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27165, by decide⟩ ⟨27166, by decide⟩ ⟨27167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138187) = [(27165, 2), (27166, 2), (27167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum148 (mem135 Elkies28.K28Q024.datum148 hm0) ⟨27165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum149 (mem135 Elkies28.K28Q024.datum149 hm1) ⟨27166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum150 (mem135 Elkies28.K28Q024.datum150 hm2) ⟨27167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138187

namespace Row138188
local instance : Fact (Nat.Prime 314597) := ⟨Elkies28.K28Q024.datum154.prime⟩
noncomputable def split : SplitData 314597 where
  t0 := Elkies28.K28Q024.datum154.translatedRoot
  t1 := Elkies28.K28Q024.datum155.translatedRoot
  t2 := Elkies28.K28Q024.datum156.translatedRoot
  exponent := Elkies28.K28Q024.datum154.exponent
  root0 := Elkies28.K28Q024.datum154.root
  root1 := Elkies28.K28Q024.datum155.root
  root2 := Elkies28.K28Q024.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27171, by decide⟩ ⟨27172, by decide⟩ ⟨27173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138188) = [(27171, 2), (27172, 2), (27173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum154 (mem135 Elkies28.K28Q024.datum154 hm0) ⟨27171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum155 (mem135 Elkies28.K28Q024.datum155 hm1) ⟨27172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum156 (mem135 Elkies28.K28Q024.datum156 hm2) ⟨27173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138188

namespace Row138189
local instance : Fact (Nat.Prime 314623) := ⟨Elkies28.K28Q024.datum159.prime⟩
noncomputable def split : SplitData 314623 where
  t0 := Elkies28.K28Q024.datum159.translatedRoot
  t1 := Elkies28.K28Q024.datum160.translatedRoot
  t2 := Elkies28.K28Q024.datum161.translatedRoot
  exponent := Elkies28.K28Q024.datum159.exponent
  root0 := Elkies28.K28Q024.datum159.root
  root1 := Elkies28.K28Q024.datum160.root
  root2 := Elkies28.K28Q024.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27176, by decide⟩ ⟨27177, by decide⟩ ⟨27178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138189) = [(27176, 2), (27177, 2), (27178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum159 (mem135 Elkies28.K28Q024.datum159 hm0) ⟨27176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum160 (mem135 Elkies28.K28Q024.datum160 hm1) ⟨27177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum161 (mem135 Elkies28.K28Q024.datum161 hm2) ⟨27178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138189

namespace Row138190
local instance : Fact (Nat.Prime 314771) := ⟨Elkies28.K28Q024.datum168.prime⟩
noncomputable def split : SplitData 314771 where
  t0 := Elkies28.K28Q024.datum168.translatedRoot
  t1 := Elkies28.K28Q024.datum169.translatedRoot
  t2 := Elkies28.K28Q024.datum170.translatedRoot
  exponent := Elkies28.K28Q024.datum168.exponent
  root0 := Elkies28.K28Q024.datum168.root
  root1 := Elkies28.K28Q024.datum169.root
  root2 := Elkies28.K28Q024.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27185, by decide⟩ ⟨27186, by decide⟩ ⟨27187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138190) = [(27185, 2), (27186, 2), (27187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum168 (mem135 Elkies28.K28Q024.datum168 hm0) ⟨27185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum169 (mem135 Elkies28.K28Q024.datum169 hm1) ⟨27186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum170 (mem135 Elkies28.K28Q024.datum170 hm2) ⟨27187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138190

namespace Row138191
local instance : Fact (Nat.Prime 314807) := ⟨Elkies28.K28Q024.datum171.prime⟩
noncomputable def split : SplitData 314807 where
  t0 := Elkies28.K28Q024.datum171.translatedRoot
  t1 := Elkies28.K28Q024.datum172.translatedRoot
  t2 := Elkies28.K28Q024.datum173.translatedRoot
  exponent := Elkies28.K28Q024.datum171.exponent
  root0 := Elkies28.K28Q024.datum171.root
  root1 := Elkies28.K28Q024.datum172.root
  root2 := Elkies28.K28Q024.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27188, by decide⟩ ⟨27189, by decide⟩ ⟨27190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138191) = [(27188, 2), (27189, 2), (27190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum171 (mem135 Elkies28.K28Q024.datum171 hm0) ⟨27188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum172 (mem135 Elkies28.K28Q024.datum172 hm1) ⟨27189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum173 (mem135 Elkies28.K28Q024.datum173 hm2) ⟨27190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138191

namespace Row138192
local instance : Fact (Nat.Prime 314813) := ⟨Elkies28.K28Q024.datum174.prime⟩
noncomputable def split : SplitData 314813 where
  t0 := Elkies28.K28Q024.datum174.translatedRoot
  t1 := Elkies28.K28Q024.datum175.translatedRoot
  t2 := Elkies28.K28Q024.datum176.translatedRoot
  exponent := Elkies28.K28Q024.datum174.exponent
  root0 := Elkies28.K28Q024.datum174.root
  root1 := Elkies28.K28Q024.datum175.root
  root2 := Elkies28.K28Q024.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27191, by decide⟩ ⟨27192, by decide⟩ ⟨27193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138192) = [(27191, 2), (27192, 2), (27193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum174 (mem135 Elkies28.K28Q024.datum174 hm0) ⟨27191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum175 (mem135 Elkies28.K28Q024.datum175 hm1) ⟨27192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum176 (mem135 Elkies28.K28Q024.datum176 hm2) ⟨27193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138192

namespace Row138193
local instance : Fact (Nat.Prime 314879) := ⟨Elkies28.K28Q024.datum178.prime⟩
noncomputable def split : SplitData 314879 where
  t0 := Elkies28.K28Q024.datum178.translatedRoot
  t1 := Elkies28.K28Q024.datum179.translatedRoot
  t2 := Elkies28.K28Q024.datum180.translatedRoot
  exponent := Elkies28.K28Q024.datum178.exponent
  root0 := Elkies28.K28Q024.datum178.root
  root1 := Elkies28.K28Q024.datum179.root
  root2 := Elkies28.K28Q024.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27195, by decide⟩ ⟨27196, by decide⟩ ⟨27197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138193) = [(27195, 2), (27196, 2), (27197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum178 (mem135 Elkies28.K28Q024.datum178 hm0) ⟨27195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum179 (mem135 Elkies28.K28Q024.datum179 hm1) ⟨27196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum180 (mem135 Elkies28.K28Q024.datum180 hm2) ⟨27197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138193

namespace Row138194
local instance : Fact (Nat.Prime 314903) := ⟨Elkies28.K28Q024.datum181.prime⟩
noncomputable def split : SplitData 314903 where
  t0 := Elkies28.K28Q024.datum181.translatedRoot
  t1 := Elkies28.K28Q024.datum182.translatedRoot
  t2 := Elkies28.K28Q024.datum183.translatedRoot
  exponent := Elkies28.K28Q024.datum181.exponent
  root0 := Elkies28.K28Q024.datum181.root
  root1 := Elkies28.K28Q024.datum182.root
  root2 := Elkies28.K28Q024.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27198, by decide⟩ ⟨27199, by decide⟩ ⟨27200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138194) = [(27198, 2), (27199, 2), (27200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ Elkies28.K28C135.rawData := by simp [Elkies28.K28C135.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum181 (mem135 Elkies28.K28Q024.datum181 hm0) ⟨27198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum182 (mem135 Elkies28.K28Q024.datum182 hm1) ⟨27199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum183 (mem136 Elkies28.K28Q024.datum183 hm2) ⟨27200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138194

namespace Row138195
local instance : Fact (Nat.Prime 315103) := ⟨Elkies28.K28Q024.datum196.prime⟩
noncomputable def split : SplitData 315103 where
  t0 := Elkies28.K28Q024.datum196.translatedRoot
  t1 := Elkies28.K28Q024.datum197.translatedRoot
  t2 := Elkies28.K28Q024.datum198.translatedRoot
  exponent := Elkies28.K28Q024.datum196.exponent
  root0 := Elkies28.K28Q024.datum196.root
  root1 := Elkies28.K28Q024.datum197.root
  root2 := Elkies28.K28Q024.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27213, by decide⟩ ⟨27214, by decide⟩ ⟨27215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138195) = [(27213, 2), (27214, 2), (27215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum196 (mem136 Elkies28.K28Q024.datum196 hm0) ⟨27213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum197 (mem136 Elkies28.K28Q024.datum197 hm1) ⟨27214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum198 (mem136 Elkies28.K28Q024.datum198 hm2) ⟨27215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138195

namespace Row138196
local instance : Fact (Nat.Prime 315127) := ⟨Elkies28.K28Q024.datum200.prime⟩
noncomputable def split : SplitData 315127 where
  t0 := Elkies28.K28Q024.datum200.translatedRoot
  t1 := Elkies28.K28Q024.datum201.translatedRoot
  t2 := Elkies28.K28Q024.datum202.translatedRoot
  exponent := Elkies28.K28Q024.datum200.exponent
  root0 := Elkies28.K28Q024.datum200.root
  root1 := Elkies28.K28Q024.datum201.root
  root2 := Elkies28.K28Q024.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27217, by decide⟩ ⟨27218, by decide⟩ ⟨27219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138196) = [(27217, 2), (27218, 2), (27219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum200 (mem136 Elkies28.K28Q024.datum200 hm0) ⟨27217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum201 (mem136 Elkies28.K28Q024.datum201 hm1) ⟨27218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum202 (mem136 Elkies28.K28Q024.datum202 hm2) ⟨27219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138196

namespace Row138197
local instance : Fact (Nat.Prime 315199) := ⟨Elkies28.K28Q024.datum205.prime⟩
noncomputable def split : SplitData 315199 where
  t0 := Elkies28.K28Q024.datum205.translatedRoot
  t1 := Elkies28.K28Q024.datum206.translatedRoot
  t2 := Elkies28.K28Q024.datum207.translatedRoot
  exponent := Elkies28.K28Q024.datum205.exponent
  root0 := Elkies28.K28Q024.datum205.root
  root1 := Elkies28.K28Q024.datum206.root
  root2 := Elkies28.K28Q024.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27222, by decide⟩ ⟨27223, by decide⟩ ⟨27224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138197) = [(27222, 2), (27223, 2), (27224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum205 (mem136 Elkies28.K28Q024.datum205 hm0) ⟨27222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum206 (mem136 Elkies28.K28Q024.datum206 hm1) ⟨27223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum207 (mem136 Elkies28.K28Q024.datum207 hm2) ⟨27224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138197

namespace Row138198
local instance : Fact (Nat.Prime 315223) := ⟨Elkies28.K28Q024.datum208.prime⟩
noncomputable def split : SplitData 315223 where
  t0 := Elkies28.K28Q024.datum208.translatedRoot
  t1 := Elkies28.K28Q024.datum209.translatedRoot
  t2 := Elkies28.K28Q024.datum210.translatedRoot
  exponent := Elkies28.K28Q024.datum208.exponent
  root0 := Elkies28.K28Q024.datum208.root
  root1 := Elkies28.K28Q024.datum209.root
  root2 := Elkies28.K28Q024.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27225, by decide⟩ ⟨27226, by decide⟩ ⟨27227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138198) = [(27225, 2), (27226, 2), (27227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum208 (mem136 Elkies28.K28Q024.datum208 hm0) ⟨27225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum209 (mem136 Elkies28.K28Q024.datum209 hm1) ⟨27226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum210 (mem136 Elkies28.K28Q024.datum210 hm2) ⟨27227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138198

namespace Row138199
local instance : Fact (Nat.Prime 315247) := ⟨Elkies28.K28Q024.datum211.prime⟩
noncomputable def split : SplitData 315247 where
  t0 := Elkies28.K28Q024.datum211.translatedRoot
  t1 := Elkies28.K28Q024.datum212.translatedRoot
  t2 := Elkies28.K28Q024.datum213.translatedRoot
  exponent := Elkies28.K28Q024.datum211.exponent
  root0 := Elkies28.K28Q024.datum211.root
  root1 := Elkies28.K28Q024.datum212.root
  root2 := Elkies28.K28Q024.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27228, by decide⟩ ⟨27229, by decide⟩ ⟨27230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138199) = [(27228, 2), (27229, 2), (27230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum211 (mem136 Elkies28.K28Q024.datum211 hm0) ⟨27228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum212 (mem136 Elkies28.K28Q024.datum212 hm1) ⟨27229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum213 (mem136 Elkies28.K28Q024.datum213 hm2) ⟨27230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138199

namespace Row138200
local instance : Fact (Nat.Prime 315269) := ⟨Elkies28.K28Q024.datum216.prime⟩
noncomputable def split : SplitData 315269 where
  t0 := Elkies28.K28Q024.datum216.translatedRoot
  t1 := Elkies28.K28Q024.datum217.translatedRoot
  t2 := Elkies28.K28Q024.datum218.translatedRoot
  exponent := Elkies28.K28Q024.datum216.exponent
  root0 := Elkies28.K28Q024.datum216.root
  root1 := Elkies28.K28Q024.datum217.root
  root2 := Elkies28.K28Q024.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27233, by decide⟩ ⟨27234, by decide⟩ ⟨27235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138200) = [(27233, 2), (27234, 2), (27235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum216 (mem136 Elkies28.K28Q024.datum216 hm0) ⟨27233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum217 (mem136 Elkies28.K28Q024.datum217 hm1) ⟨27234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum218 (mem136 Elkies28.K28Q024.datum218 hm2) ⟨27235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138200

namespace Row138201
local instance : Fact (Nat.Prime 315313) := ⟨Elkies28.K28Q024.datum220.prime⟩
noncomputable def split : SplitData 315313 where
  t0 := Elkies28.K28Q024.datum220.translatedRoot
  t1 := Elkies28.K28Q024.datum221.translatedRoot
  t2 := Elkies28.K28Q024.datum222.translatedRoot
  exponent := Elkies28.K28Q024.datum220.exponent
  root0 := Elkies28.K28Q024.datum220.root
  root1 := Elkies28.K28Q024.datum221.root
  root2 := Elkies28.K28Q024.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27237, by decide⟩ ⟨27238, by decide⟩ ⟨27239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138201) = [(27237, 2), (27238, 2), (27239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum220 (mem136 Elkies28.K28Q024.datum220 hm0) ⟨27237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum221 (mem136 Elkies28.K28Q024.datum221 hm1) ⟨27238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum222 (mem136 Elkies28.K28Q024.datum222 hm2) ⟨27239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138201

namespace Row138202
local instance : Fact (Nat.Prime 315389) := ⟨Elkies28.K28Q024.datum226.prime⟩
noncomputable def split : SplitData 315389 where
  t0 := Elkies28.K28Q024.datum226.translatedRoot
  t1 := Elkies28.K28Q024.datum227.translatedRoot
  t2 := Elkies28.K28Q024.datum228.translatedRoot
  exponent := Elkies28.K28Q024.datum226.exponent
  root0 := Elkies28.K28Q024.datum226.root
  root1 := Elkies28.K28Q024.datum227.root
  root2 := Elkies28.K28Q024.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27243, by decide⟩ ⟨27244, by decide⟩ ⟨27245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138202) = [(27243, 2), (27244, 2), (27245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum226 (mem136 Elkies28.K28Q024.datum226 hm0) ⟨27243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum227 (mem136 Elkies28.K28Q024.datum227 hm1) ⟨27244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum228 (mem136 Elkies28.K28Q024.datum228 hm2) ⟨27245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138202

namespace Row138203
local instance : Fact (Nat.Prime 315421) := ⟨Elkies28.K28Q024.datum230.prime⟩
noncomputable def split : SplitData 315421 where
  t0 := Elkies28.K28Q024.datum230.translatedRoot
  t1 := Elkies28.K28Q024.datum231.translatedRoot
  t2 := Elkies28.K28Q024.datum232.translatedRoot
  exponent := Elkies28.K28Q024.datum230.exponent
  root0 := Elkies28.K28Q024.datum230.root
  root1 := Elkies28.K28Q024.datum231.root
  root2 := Elkies28.K28Q024.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27247, by decide⟩ ⟨27248, by decide⟩ ⟨27249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138203) = [(27247, 2), (27248, 2), (27249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum230 (mem136 Elkies28.K28Q024.datum230 hm0) ⟨27247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum231 (mem136 Elkies28.K28Q024.datum231 hm1) ⟨27248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum232 (mem136 Elkies28.K28Q024.datum232 hm2) ⟨27249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138203

namespace Row138204
local instance : Fact (Nat.Prime 315467) := ⟨Elkies28.K28Q024.datum234.prime⟩
noncomputable def split : SplitData 315467 where
  t0 := Elkies28.K28Q024.datum234.translatedRoot
  t1 := Elkies28.K28Q024.datum235.translatedRoot
  t2 := Elkies28.K28Q024.datum236.translatedRoot
  exponent := Elkies28.K28Q024.datum234.exponent
  root0 := Elkies28.K28Q024.datum234.root
  root1 := Elkies28.K28Q024.datum235.root
  root2 := Elkies28.K28Q024.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27251, by decide⟩ ⟨27252, by decide⟩ ⟨27253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138204) = [(27251, 2), (27252, 2), (27253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum234 (mem136 Elkies28.K28Q024.datum234 hm0) ⟨27251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum235 (mem136 Elkies28.K28Q024.datum235 hm1) ⟨27252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum236 (mem136 Elkies28.K28Q024.datum236 hm2) ⟨27253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138204

namespace Row138205
local instance : Fact (Nat.Prime 315569) := ⟨Elkies28.K28Q024.datum244.prime⟩
noncomputable def split : SplitData 315569 where
  t0 := Elkies28.K28Q024.datum244.translatedRoot
  t1 := Elkies28.K28Q024.datum245.translatedRoot
  t2 := Elkies28.K28Q024.datum246.translatedRoot
  exponent := Elkies28.K28Q024.datum244.exponent
  root0 := Elkies28.K28Q024.datum244.root
  root1 := Elkies28.K28Q024.datum245.root
  root2 := Elkies28.K28Q024.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27261, by decide⟩ ⟨27262, by decide⟩ ⟨27263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138205) = [(27261, 2), (27262, 2), (27263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum244 (mem136 Elkies28.K28Q024.datum244 hm0) ⟨27261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum245 (mem136 Elkies28.K28Q024.datum245 hm1) ⟨27262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum246 (mem136 Elkies28.K28Q024.datum246 hm2) ⟨27263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138205

namespace Row138206
local instance : Fact (Nat.Prime 315631) := ⟨Elkies28.K28Q024.datum249.prime⟩
noncomputable def split : SplitData 315631 where
  t0 := Elkies28.K28Q024.datum249.translatedRoot
  t1 := Elkies28.K28Q024.datum250.translatedRoot
  t2 := Elkies28.K28Q024.datum251.translatedRoot
  exponent := Elkies28.K28Q024.datum249.exponent
  root0 := Elkies28.K28Q024.datum249.root
  root1 := Elkies28.K28Q024.datum250.root
  root2 := Elkies28.K28Q024.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27266, by decide⟩ ⟨27267, by decide⟩ ⟨27268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138206) = [(27266, 2), (27267, 2), (27268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum249 (mem136 Elkies28.K28Q024.datum249 hm0) ⟨27266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum250 (mem136 Elkies28.K28Q024.datum250 hm1) ⟨27267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum251 (mem136 Elkies28.K28Q024.datum251 hm2) ⟨27268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138206

namespace Row138207
local instance : Fact (Nat.Prime 315677) := ⟨Elkies28.K28Q024.datum252.prime⟩
noncomputable def split : SplitData 315677 where
  t0 := Elkies28.K28Q024.datum252.translatedRoot
  t1 := Elkies28.K28Q024.datum253.translatedRoot
  t2 := Elkies28.K28Q024.datum254.translatedRoot
  exponent := Elkies28.K28Q024.datum252.exponent
  root0 := Elkies28.K28Q024.datum252.root
  root1 := Elkies28.K28Q024.datum253.root
  root2 := Elkies28.K28Q024.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27269, by decide⟩ ⟨27270, by decide⟩ ⟨27271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138207) = [(27269, 2), (27270, 2), (27271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum252 (mem136 Elkies28.K28Q024.datum252 hm0) ⟨27269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum253 (mem136 Elkies28.K28Q024.datum253 hm1) ⟨27270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum254 (mem136 Elkies28.K28Q024.datum254 hm2) ⟨27271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138207

namespace Row138208
local instance : Fact (Nat.Prime 315811) := ⟨Elkies28.K28Q024.datum261.prime⟩
noncomputable def split : SplitData 315811 where
  t0 := Elkies28.K28Q024.datum261.translatedRoot
  t1 := Elkies28.K28Q024.datum262.translatedRoot
  t2 := Elkies28.K28Q024.datum263.translatedRoot
  exponent := Elkies28.K28Q024.datum261.exponent
  root0 := Elkies28.K28Q024.datum261.root
  root1 := Elkies28.K28Q024.datum262.root
  root2 := Elkies28.K28Q024.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27278, by decide⟩ ⟨27279, by decide⟩ ⟨27280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138208) = [(27278, 2), (27279, 2), (27280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum261 (mem136 Elkies28.K28Q024.datum261 hm0) ⟨27278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum262 (mem136 Elkies28.K28Q024.datum262 hm1) ⟨27279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum263 (mem136 Elkies28.K28Q024.datum263 hm2) ⟨27280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138208

namespace Row138209
local instance : Fact (Nat.Prime 315883) := ⟨Elkies28.K28Q024.datum265.prime⟩
noncomputable def split : SplitData 315883 where
  t0 := Elkies28.K28Q024.datum265.translatedRoot
  t1 := Elkies28.K28Q024.datum266.translatedRoot
  t2 := Elkies28.K28Q024.datum267.translatedRoot
  exponent := Elkies28.K28Q024.datum265.exponent
  root0 := Elkies28.K28Q024.datum265.root
  root1 := Elkies28.K28Q024.datum266.root
  root2 := Elkies28.K28Q024.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27282, by decide⟩ ⟨27283, by decide⟩ ⟨27284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138209) = [(27282, 2), (27283, 2), (27284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum265 (mem136 Elkies28.K28Q024.datum265 hm0) ⟨27282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum266 (mem136 Elkies28.K28Q024.datum266 hm1) ⟨27283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum267 (mem136 Elkies28.K28Q024.datum267 hm2) ⟨27284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138209

namespace Row138210
local instance : Fact (Nat.Prime 315967) := ⟨Elkies28.K28Q024.datum273.prime⟩
noncomputable def split : SplitData 315967 where
  t0 := Elkies28.K28Q024.datum273.translatedRoot
  t1 := Elkies28.K28Q024.datum274.translatedRoot
  t2 := Elkies28.K28Q024.datum275.translatedRoot
  exponent := Elkies28.K28Q024.datum273.exponent
  root0 := Elkies28.K28Q024.datum273.root
  root1 := Elkies28.K28Q024.datum274.root
  root2 := Elkies28.K28Q024.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27290, by decide⟩ ⟨27291, by decide⟩ ⟨27292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138210) = [(27290, 2), (27291, 2), (27292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum273 (mem136 Elkies28.K28Q024.datum273 hm0) ⟨27290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum274 (mem136 Elkies28.K28Q024.datum274 hm1) ⟨27291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum275 (mem136 Elkies28.K28Q024.datum275 hm2) ⟨27292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138210

namespace Row138211
local instance : Fact (Nat.Prime 316031) := ⟨Elkies28.K28Q024.datum278.prime⟩
noncomputable def split : SplitData 316031 where
  t0 := Elkies28.K28Q024.datum278.translatedRoot
  t1 := Elkies28.K28Q024.datum279.translatedRoot
  t2 := Elkies28.K28Q024.datum280.translatedRoot
  exponent := Elkies28.K28Q024.datum278.exponent
  root0 := Elkies28.K28Q024.datum278.root
  root1 := Elkies28.K28Q024.datum279.root
  root2 := Elkies28.K28Q024.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27295, by decide⟩ ⟨27296, by decide⟩ ⟨27297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138211) = [(27295, 2), (27296, 2), (27297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum278 (mem136 Elkies28.K28Q024.datum278 hm0) ⟨27295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum279 (mem136 Elkies28.K28Q024.datum279 hm1) ⟨27296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum280 (mem136 Elkies28.K28Q024.datum280 hm2) ⟨27297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138211

namespace Row138212
local instance : Fact (Nat.Prime 316051) := ⟨Elkies28.K28Q024.datum283.prime⟩
noncomputable def split : SplitData 316051 where
  t0 := Elkies28.K28Q024.datum283.translatedRoot
  t1 := Elkies28.K28Q024.datum284.translatedRoot
  t2 := Elkies28.K28Q024.datum285.translatedRoot
  exponent := Elkies28.K28Q024.datum283.exponent
  root0 := Elkies28.K28Q024.datum283.root
  root1 := Elkies28.K28Q024.datum284.root
  root2 := Elkies28.K28Q024.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27300, by decide⟩ ⟨27301, by decide⟩ ⟨27302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138212) = [(27300, 2), (27301, 2), (27302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum283 (mem136 Elkies28.K28Q024.datum283 hm0) ⟨27300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum284 (mem136 Elkies28.K28Q024.datum284 hm1) ⟨27301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum285 (mem136 Elkies28.K28Q024.datum285 hm2) ⟨27302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138212

namespace Row138213
local instance : Fact (Nat.Prime 316067) := ⟨Elkies28.K28Q024.datum286.prime⟩
noncomputable def split : SplitData 316067 where
  t0 := Elkies28.K28Q024.datum286.translatedRoot
  t1 := Elkies28.K28Q024.datum287.translatedRoot
  t2 := Elkies28.K28Q024.datum288.translatedRoot
  exponent := Elkies28.K28Q024.datum286.exponent
  root0 := Elkies28.K28Q024.datum286.root
  root1 := Elkies28.K28Q024.datum287.root
  root2 := Elkies28.K28Q024.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27303, by decide⟩ ⟨27304, by decide⟩ ⟨27305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138213) = [(27303, 2), (27304, 2), (27305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum286 (mem136 Elkies28.K28Q024.datum286 hm0) ⟨27303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum287 (mem136 Elkies28.K28Q024.datum287 hm1) ⟨27304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum288 (mem136 Elkies28.K28Q024.datum288 hm2) ⟨27305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138213

namespace Row138214
local instance : Fact (Nat.Prime 316139) := ⟨Elkies28.K28Q024.datum292.prime⟩
noncomputable def split : SplitData 316139 where
  t0 := Elkies28.K28Q024.datum292.translatedRoot
  t1 := Elkies28.K28Q024.datum293.translatedRoot
  t2 := Elkies28.K28Q024.datum294.translatedRoot
  exponent := Elkies28.K28Q024.datum292.exponent
  root0 := Elkies28.K28Q024.datum292.root
  root1 := Elkies28.K28Q024.datum293.root
  root2 := Elkies28.K28Q024.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27309, by decide⟩ ⟨27310, by decide⟩ ⟨27311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138214) = [(27309, 2), (27310, 2), (27311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum292 (mem136 Elkies28.K28Q024.datum292 hm0) ⟨27309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum293 (mem136 Elkies28.K28Q024.datum293 hm1) ⟨27310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum294 (mem136 Elkies28.K28Q024.datum294 hm2) ⟨27311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138214

namespace Row138215
local instance : Fact (Nat.Prime 316223) := ⟨Elkies28.K28Q024.datum299.prime⟩
noncomputable def split : SplitData 316223 where
  t0 := Elkies28.K28Q024.datum299.translatedRoot
  t1 := Elkies28.K28Q024.datum300.translatedRoot
  t2 := Elkies28.K28Q024.datum301.translatedRoot
  exponent := Elkies28.K28Q024.datum299.exponent
  root0 := Elkies28.K28Q024.datum299.root
  root1 := Elkies28.K28Q024.datum300.root
  root2 := Elkies28.K28Q024.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27316, by decide⟩ ⟨27317, by decide⟩ ⟨27318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138215) = [(27316, 2), (27317, 2), (27318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum299 (mem136 Elkies28.K28Q024.datum299 hm0) ⟨27316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum300 (mem136 Elkies28.K28Q024.datum300 hm1) ⟨27317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum301 (mem136 Elkies28.K28Q024.datum301 hm2) ⟨27318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138215

namespace Row138216
local instance : Fact (Nat.Prime 316243) := ⟨Elkies28.K28Q024.datum303.prime⟩
noncomputable def split : SplitData 316243 where
  t0 := Elkies28.K28Q024.datum303.translatedRoot
  t1 := Elkies28.K28Q024.datum304.translatedRoot
  t2 := Elkies28.K28Q024.datum305.translatedRoot
  exponent := Elkies28.K28Q024.datum303.exponent
  root0 := Elkies28.K28Q024.datum303.root
  root1 := Elkies28.K28Q024.datum304.root
  root2 := Elkies28.K28Q024.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27320, by decide⟩ ⟨27321, by decide⟩ ⟨27322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138216) = [(27320, 2), (27321, 2), (27322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum303 (mem136 Elkies28.K28Q024.datum303 hm0) ⟨27320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum304 (mem136 Elkies28.K28Q024.datum304 hm1) ⟨27321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum305 (mem136 Elkies28.K28Q024.datum305 hm2) ⟨27322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138216

namespace Row138217
local instance : Fact (Nat.Prime 316301) := ⟨Elkies28.K28Q024.datum308.prime⟩
noncomputable def split : SplitData 316301 where
  t0 := Elkies28.K28Q024.datum308.translatedRoot
  t1 := Elkies28.K28Q024.datum309.translatedRoot
  t2 := Elkies28.K28Q024.datum310.translatedRoot
  exponent := Elkies28.K28Q024.datum308.exponent
  root0 := Elkies28.K28Q024.datum308.root
  root1 := Elkies28.K28Q024.datum309.root
  root2 := Elkies28.K28Q024.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27325, by decide⟩ ⟨27326, by decide⟩ ⟨27327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138217) = [(27325, 2), (27326, 2), (27327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum308 (mem136 Elkies28.K28Q024.datum308 hm0) ⟨27325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum309 (mem136 Elkies28.K28Q024.datum309 hm1) ⟨27326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum310 (mem136 Elkies28.K28Q024.datum310 hm2) ⟨27327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138217

namespace Row138218
local instance : Fact (Nat.Prime 316499) := ⟨Elkies28.K28Q024.datum323.prime⟩
noncomputable def split : SplitData 316499 where
  t0 := Elkies28.K28Q024.datum323.translatedRoot
  t1 := Elkies28.K28Q024.datum324.translatedRoot
  t2 := Elkies28.K28Q024.datum325.translatedRoot
  exponent := Elkies28.K28Q024.datum323.exponent
  root0 := Elkies28.K28Q024.datum323.root
  root1 := Elkies28.K28Q024.datum324.root
  root2 := Elkies28.K28Q024.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27340, by decide⟩ ⟨27341, by decide⟩ ⟨27342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138218) = [(27340, 2), (27341, 2), (27342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum323 (mem136 Elkies28.K28Q024.datum323 hm0) ⟨27340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum324 (mem136 Elkies28.K28Q024.datum324 hm1) ⟨27341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum325 (mem136 Elkies28.K28Q024.datum325 hm2) ⟨27342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138218

namespace Row138219
local instance : Fact (Nat.Prime 316649) := ⟨Elkies28.K28Q024.datum334.prime⟩
noncomputable def split : SplitData 316649 where
  t0 := Elkies28.K28Q024.datum334.translatedRoot
  t1 := Elkies28.K28Q024.datum335.translatedRoot
  t2 := Elkies28.K28Q024.datum336.translatedRoot
  exponent := Elkies28.K28Q024.datum334.exponent
  root0 := Elkies28.K28Q024.datum334.root
  root1 := Elkies28.K28Q024.datum335.root
  root2 := Elkies28.K28Q024.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27351, by decide⟩ ⟨27352, by decide⟩ ⟨27353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138219) = [(27351, 2), (27352, 2), (27353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum334 (mem136 Elkies28.K28Q024.datum334 hm0) ⟨27351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum335 (mem136 Elkies28.K28Q024.datum335 hm1) ⟨27352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum336 (mem136 Elkies28.K28Q024.datum336 hm2) ⟨27353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138219

namespace Row138220
local instance : Fact (Nat.Prime 316681) := ⟨Elkies28.K28Q024.datum337.prime⟩
noncomputable def split : SplitData 316681 where
  t0 := Elkies28.K28Q024.datum337.translatedRoot
  t1 := Elkies28.K28Q024.datum338.translatedRoot
  t2 := Elkies28.K28Q024.datum339.translatedRoot
  exponent := Elkies28.K28Q024.datum337.exponent
  root0 := Elkies28.K28Q024.datum337.root
  root1 := Elkies28.K28Q024.datum338.root
  root2 := Elkies28.K28Q024.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27354, by decide⟩ ⟨27355, by decide⟩ ⟨27356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138220) = [(27354, 2), (27355, 2), (27356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum337 (mem136 Elkies28.K28Q024.datum337 hm0) ⟨27354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum338 (mem136 Elkies28.K28Q024.datum338 hm1) ⟨27355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum339 (mem136 Elkies28.K28Q024.datum339 hm2) ⟨27356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138220

namespace Row138221
local instance : Fact (Nat.Prime 316753) := ⟨Elkies28.K28Q024.datum345.prime⟩
noncomputable def split : SplitData 316753 where
  t0 := Elkies28.K28Q024.datum345.translatedRoot
  t1 := Elkies28.K28Q024.datum346.translatedRoot
  t2 := Elkies28.K28Q024.datum347.translatedRoot
  exponent := Elkies28.K28Q024.datum345.exponent
  root0 := Elkies28.K28Q024.datum345.root
  root1 := Elkies28.K28Q024.datum346.root
  root2 := Elkies28.K28Q024.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27362, by decide⟩ ⟨27363, by decide⟩ ⟨27364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138221) = [(27362, 2), (27363, 2), (27364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum345 (mem136 Elkies28.K28Q024.datum345 hm0) ⟨27362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum346 (mem136 Elkies28.K28Q024.datum346 hm1) ⟨27363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum347 (mem136 Elkies28.K28Q024.datum347 hm2) ⟨27364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138221

namespace Row138222
local instance : Fact (Nat.Prime 316793) := ⟨Elkies28.K28Q024.datum350.prime⟩
noncomputable def split : SplitData 316793 where
  t0 := Elkies28.K28Q024.datum350.translatedRoot
  t1 := Elkies28.K28Q024.datum351.translatedRoot
  t2 := Elkies28.K28Q024.datum352.translatedRoot
  exponent := Elkies28.K28Q024.datum350.exponent
  root0 := Elkies28.K28Q024.datum350.root
  root1 := Elkies28.K28Q024.datum351.root
  root2 := Elkies28.K28Q024.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27367, by decide⟩ ⟨27368, by decide⟩ ⟨27369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138222) = [(27367, 2), (27368, 2), (27369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum350 (mem136 Elkies28.K28Q024.datum350 hm0) ⟨27367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum351 (mem136 Elkies28.K28Q024.datum351 hm1) ⟨27368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum352 (mem136 Elkies28.K28Q024.datum352 hm2) ⟨27369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138222

namespace Row138223
local instance : Fact (Nat.Prime 316819) := ⟨Elkies28.K28Q024.datum353.prime⟩
noncomputable def split : SplitData 316819 where
  t0 := Elkies28.K28Q024.datum353.translatedRoot
  t1 := Elkies28.K28Q024.datum354.translatedRoot
  t2 := Elkies28.K28Q024.datum355.translatedRoot
  exponent := Elkies28.K28Q024.datum353.exponent
  root0 := Elkies28.K28Q024.datum353.root
  root1 := Elkies28.K28Q024.datum354.root
  root2 := Elkies28.K28Q024.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27370, by decide⟩ ⟨27371, by decide⟩ ⟨27372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138223) = [(27370, 2), (27371, 2), (27372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum353 (mem136 Elkies28.K28Q024.datum353 hm0) ⟨27370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum354 (mem136 Elkies28.K28Q024.datum354 hm1) ⟨27371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum355 (mem136 Elkies28.K28Q024.datum355 hm2) ⟨27372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138223

namespace Row138224
local instance : Fact (Nat.Prime 316847) := ⟨Elkies28.K28Q024.datum356.prime⟩
noncomputable def split : SplitData 316847 where
  t0 := Elkies28.K28Q024.datum356.translatedRoot
  t1 := Elkies28.K28Q024.datum357.translatedRoot
  t2 := Elkies28.K28Q024.datum358.translatedRoot
  exponent := Elkies28.K28Q024.datum356.exponent
  root0 := Elkies28.K28Q024.datum356.root
  root1 := Elkies28.K28Q024.datum357.root
  root2 := Elkies28.K28Q024.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27373, by decide⟩ ⟨27374, by decide⟩ ⟨27375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138224) = [(27373, 2), (27374, 2), (27375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum356 (mem136 Elkies28.K28Q024.datum356 hm0) ⟨27373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum357 (mem136 Elkies28.K28Q024.datum357 hm1) ⟨27374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum358 (mem136 Elkies28.K28Q024.datum358 hm2) ⟨27375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138224

namespace Row138225
local instance : Fact (Nat.Prime 316951) := ⟨Elkies28.K28Q024.datum363.prime⟩
noncomputable def split : SplitData 316951 where
  t0 := Elkies28.K28Q024.datum363.translatedRoot
  t1 := Elkies28.K28Q024.datum364.translatedRoot
  t2 := Elkies28.K28Q024.datum365.translatedRoot
  exponent := Elkies28.K28Q024.datum363.exponent
  root0 := Elkies28.K28Q024.datum363.root
  root1 := Elkies28.K28Q024.datum364.root
  root2 := Elkies28.K28Q024.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27380, by decide⟩ ⟨27381, by decide⟩ ⟨27382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138225) = [(27380, 2), (27381, 2), (27382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum363 (mem136 Elkies28.K28Q024.datum363 hm0) ⟨27380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum364 (mem136 Elkies28.K28Q024.datum364 hm1) ⟨27381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum365 (mem136 Elkies28.K28Q024.datum365 hm2) ⟨27382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138225

namespace Row138226
local instance : Fact (Nat.Prime 316961) := ⟨Elkies28.K28Q024.datum366.prime⟩
noncomputable def split : SplitData 316961 where
  t0 := Elkies28.K28Q024.datum366.translatedRoot
  t1 := Elkies28.K28Q024.datum367.translatedRoot
  t2 := Elkies28.K28Q024.datum368.translatedRoot
  exponent := Elkies28.K28Q024.datum366.exponent
  root0 := Elkies28.K28Q024.datum366.root
  root1 := Elkies28.K28Q024.datum367.root
  root2 := Elkies28.K28Q024.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27383, by decide⟩ ⟨27384, by decide⟩ ⟨27385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138226) = [(27383, 2), (27384, 2), (27385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum366 (mem136 Elkies28.K28Q024.datum366 hm0) ⟨27383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum367 (mem136 Elkies28.K28Q024.datum367 hm1) ⟨27384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum368 (mem136 Elkies28.K28Q024.datum368 hm2) ⟨27385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138226

namespace Row138227
local instance : Fact (Nat.Prime 317029) := ⟨Elkies28.K28Q024.datum371.prime⟩
noncomputable def split : SplitData 317029 where
  t0 := Elkies28.K28Q024.datum371.translatedRoot
  t1 := Elkies28.K28Q024.datum372.translatedRoot
  t2 := Elkies28.K28Q024.datum373.translatedRoot
  exponent := Elkies28.K28Q024.datum371.exponent
  root0 := Elkies28.K28Q024.datum371.root
  root1 := Elkies28.K28Q024.datum372.root
  root2 := Elkies28.K28Q024.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27388, by decide⟩ ⟨27389, by decide⟩ ⟨27390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138227) = [(27388, 2), (27389, 2), (27390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum371 (mem136 Elkies28.K28Q024.datum371 hm0) ⟨27388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum372 (mem136 Elkies28.K28Q024.datum372 hm1) ⟨27389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum373 (mem136 Elkies28.K28Q024.datum373 hm2) ⟨27390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138227

namespace Row138228
local instance : Fact (Nat.Prime 317063) := ⟨Elkies28.K28Q024.datum375.prime⟩
noncomputable def split : SplitData 317063 where
  t0 := Elkies28.K28Q024.datum375.translatedRoot
  t1 := Elkies28.K28Q024.datum376.translatedRoot
  t2 := Elkies28.K28Q024.datum377.translatedRoot
  exponent := Elkies28.K28Q024.datum375.exponent
  root0 := Elkies28.K28Q024.datum375.root
  root1 := Elkies28.K28Q024.datum376.root
  root2 := Elkies28.K28Q024.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27392, by decide⟩ ⟨27393, by decide⟩ ⟨27394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138228) = [(27392, 2), (27393, 2), (27394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum375 (mem136 Elkies28.K28Q024.datum375 hm0) ⟨27392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum376 (mem136 Elkies28.K28Q024.datum376 hm1) ⟨27393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum377 (mem136 Elkies28.K28Q024.datum377 hm2) ⟨27394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138228

namespace Row138229
local instance : Fact (Nat.Prime 317087) := ⟨Elkies28.K28Q024.datum378.prime⟩
noncomputable def split : SplitData 317087 where
  t0 := Elkies28.K28Q024.datum378.translatedRoot
  t1 := Elkies28.K28Q024.datum379.translatedRoot
  t2 := Elkies28.K28Q024.datum380.translatedRoot
  exponent := Elkies28.K28Q024.datum378.exponent
  root0 := Elkies28.K28Q024.datum378.root
  root1 := Elkies28.K28Q024.datum379.root
  root2 := Elkies28.K28Q024.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27395, by decide⟩ ⟨27396, by decide⟩ ⟨27397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138229) = [(27395, 2), (27396, 2), (27397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ Elkies28.K28C136.rawData := by simp [Elkies28.K28C136.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum378 (mem136 Elkies28.K28Q024.datum378 hm0) ⟨27395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum379 (mem136 Elkies28.K28Q024.datum379 hm1) ⟨27396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum380 (mem136 Elkies28.K28Q024.datum380 hm2) ⟨27397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138229

namespace Row138230
local instance : Fact (Nat.Prime 317227) := ⟨Elkies28.K28Q024.datum385.prime⟩
noncomputable def split : SplitData 317227 where
  t0 := Elkies28.K28Q024.datum385.translatedRoot
  t1 := Elkies28.K28Q024.datum386.translatedRoot
  t2 := Elkies28.K28Q024.datum387.translatedRoot
  exponent := Elkies28.K28Q024.datum385.exponent
  root0 := Elkies28.K28Q024.datum385.root
  root1 := Elkies28.K28Q024.datum386.root
  root2 := Elkies28.K28Q024.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27402, by decide⟩ ⟨27403, by decide⟩ ⟨27404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138230) = [(27402, 2), (27403, 2), (27404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum385 (mem137 Elkies28.K28Q024.datum385 hm0) ⟨27402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum386 (mem137 Elkies28.K28Q024.datum386 hm1) ⟨27403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum387 (mem137 Elkies28.K28Q024.datum387 hm2) ⟨27404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138230

namespace Row138231
local instance : Fact (Nat.Prime 317353) := ⟨Elkies28.K28Q024.datum394.prime⟩
noncomputable def split : SplitData 317353 where
  t0 := Elkies28.K28Q024.datum394.translatedRoot
  t1 := Elkies28.K28Q024.datum395.translatedRoot
  t2 := Elkies28.K28Q024.datum396.translatedRoot
  exponent := Elkies28.K28Q024.datum394.exponent
  root0 := Elkies28.K28Q024.datum394.root
  root1 := Elkies28.K28Q024.datum395.root
  root2 := Elkies28.K28Q024.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27411, by decide⟩ ⟨27412, by decide⟩ ⟨27413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138231) = [(27411, 2), (27412, 2), (27413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum394 (mem137 Elkies28.K28Q024.datum394 hm0) ⟨27411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum395 (mem137 Elkies28.K28Q024.datum395 hm1) ⟨27412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum396 (mem137 Elkies28.K28Q024.datum396 hm2) ⟨27413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138231

namespace Row138232
local instance : Fact (Nat.Prime 317363) := ⟨Elkies28.K28Q024.datum397.prime⟩
noncomputable def split : SplitData 317363 where
  t0 := Elkies28.K28Q024.datum397.translatedRoot
  t1 := Elkies28.K28Q024.datum398.translatedRoot
  t2 := Elkies28.K28Q024.datum399.translatedRoot
  exponent := Elkies28.K28Q024.datum397.exponent
  root0 := Elkies28.K28Q024.datum397.root
  root1 := Elkies28.K28Q024.datum398.root
  root2 := Elkies28.K28Q024.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27414, by decide⟩ ⟨27415, by decide⟩ ⟨27416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138232) = [(27414, 2), (27415, 2), (27416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q024.datum397 (mem137 Elkies28.K28Q024.datum397 hm0) ⟨27414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum398 (mem137 Elkies28.K28Q024.datum398 hm1) ⟨27415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q024.datum399 (mem137 Elkies28.K28Q024.datum399 hm2) ⟨27416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138232

namespace Row138233
local instance : Fact (Nat.Prime 317489) := ⟨Elkies28.K28Q025.datum005.prime⟩
noncomputable def split : SplitData 317489 where
  t0 := Elkies28.K28Q025.datum005.translatedRoot
  t1 := Elkies28.K28Q025.datum006.translatedRoot
  t2 := Elkies28.K28Q025.datum007.translatedRoot
  exponent := Elkies28.K28Q025.datum005.exponent
  root0 := Elkies28.K28Q025.datum005.root
  root1 := Elkies28.K28Q025.datum006.root
  root2 := Elkies28.K28Q025.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27422, by decide⟩ ⟨27423, by decide⟩ ⟨27424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138233) = [(27422, 2), (27423, 2), (27424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum005 (mem137 Elkies28.K28Q025.datum005 hm0) ⟨27422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum006 (mem137 Elkies28.K28Q025.datum006 hm1) ⟨27423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum007 (mem137 Elkies28.K28Q025.datum007 hm2) ⟨27424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138233

namespace Row138234
local instance : Fact (Nat.Prime 317503) := ⟨Elkies28.K28Q025.datum009.prime⟩
noncomputable def split : SplitData 317503 where
  t0 := Elkies28.K28Q025.datum009.translatedRoot
  t1 := Elkies28.K28Q025.datum010.translatedRoot
  t2 := Elkies28.K28Q025.datum011.translatedRoot
  exponent := Elkies28.K28Q025.datum009.exponent
  root0 := Elkies28.K28Q025.datum009.root
  root1 := Elkies28.K28Q025.datum010.root
  root2 := Elkies28.K28Q025.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27426, by decide⟩ ⟨27427, by decide⟩ ⟨27428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138234) = [(27426, 2), (27427, 2), (27428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum009 (mem137 Elkies28.K28Q025.datum009 hm0) ⟨27426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum010 (mem137 Elkies28.K28Q025.datum010 hm1) ⟨27427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum011 (mem137 Elkies28.K28Q025.datum011 hm2) ⟨27428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138234

namespace Row138235
local instance : Fact (Nat.Prime 317539) := ⟨Elkies28.K28Q025.datum012.prime⟩
noncomputable def split : SplitData 317539 where
  t0 := Elkies28.K28Q025.datum012.translatedRoot
  t1 := Elkies28.K28Q025.datum013.translatedRoot
  t2 := Elkies28.K28Q025.datum014.translatedRoot
  exponent := Elkies28.K28Q025.datum012.exponent
  root0 := Elkies28.K28Q025.datum012.root
  root1 := Elkies28.K28Q025.datum013.root
  root2 := Elkies28.K28Q025.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27429, by decide⟩ ⟨27430, by decide⟩ ⟨27431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138235) = [(27429, 2), (27430, 2), (27431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum012 (mem137 Elkies28.K28Q025.datum012 hm0) ⟨27429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum013 (mem137 Elkies28.K28Q025.datum013 hm1) ⟨27430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum014 (mem137 Elkies28.K28Q025.datum014 hm2) ⟨27431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138235

namespace Row138236
local instance : Fact (Nat.Prime 317563) := ⟨Elkies28.K28Q025.datum015.prime⟩
noncomputable def split : SplitData 317563 where
  t0 := Elkies28.K28Q025.datum015.translatedRoot
  t1 := Elkies28.K28Q025.datum016.translatedRoot
  t2 := Elkies28.K28Q025.datum017.translatedRoot
  exponent := Elkies28.K28Q025.datum015.exponent
  root0 := Elkies28.K28Q025.datum015.root
  root1 := Elkies28.K28Q025.datum016.root
  root2 := Elkies28.K28Q025.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27432, by decide⟩ ⟨27433, by decide⟩ ⟨27434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138236) = [(27432, 2), (27433, 2), (27434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum015 (mem137 Elkies28.K28Q025.datum015 hm0) ⟨27432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum016 (mem137 Elkies28.K28Q025.datum016 hm1) ⟨27433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum017 (mem137 Elkies28.K28Q025.datum017 hm2) ⟨27434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138236

namespace Row138237
local instance : Fact (Nat.Prime 317591) := ⟨Elkies28.K28Q025.datum019.prime⟩
noncomputable def split : SplitData 317591 where
  t0 := Elkies28.K28Q025.datum019.translatedRoot
  t1 := Elkies28.K28Q025.datum020.translatedRoot
  t2 := Elkies28.K28Q025.datum021.translatedRoot
  exponent := Elkies28.K28Q025.datum019.exponent
  root0 := Elkies28.K28Q025.datum019.root
  root1 := Elkies28.K28Q025.datum020.root
  root2 := Elkies28.K28Q025.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27436, by decide⟩ ⟨27437, by decide⟩ ⟨27438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138237) = [(27436, 2), (27437, 2), (27438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum019 (mem137 Elkies28.K28Q025.datum019 hm0) ⟨27436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum020 (mem137 Elkies28.K28Q025.datum020 hm1) ⟨27437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum021 (mem137 Elkies28.K28Q025.datum021 hm2) ⟨27438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138237

namespace Row138238
local instance : Fact (Nat.Prime 317593) := ⟨Elkies28.K28Q025.datum022.prime⟩
noncomputable def split : SplitData 317593 where
  t0 := Elkies28.K28Q025.datum022.translatedRoot
  t1 := Elkies28.K28Q025.datum023.translatedRoot
  t2 := Elkies28.K28Q025.datum024.translatedRoot
  exponent := Elkies28.K28Q025.datum022.exponent
  root0 := Elkies28.K28Q025.datum022.root
  root1 := Elkies28.K28Q025.datum023.root
  root2 := Elkies28.K28Q025.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27439, by decide⟩ ⟨27440, by decide⟩ ⟨27441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138238) = [(27439, 2), (27440, 2), (27441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum022 (mem137 Elkies28.K28Q025.datum022 hm0) ⟨27439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum023 (mem137 Elkies28.K28Q025.datum023 hm1) ⟨27440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum024 (mem137 Elkies28.K28Q025.datum024 hm2) ⟨27441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138238

namespace Row138239
local instance : Fact (Nat.Prime 317777) := ⟨Elkies28.K28Q025.datum037.prime⟩
noncomputable def split : SplitData 317777 where
  t0 := Elkies28.K28Q025.datum037.translatedRoot
  t1 := Elkies28.K28Q025.datum038.translatedRoot
  t2 := Elkies28.K28Q025.datum039.translatedRoot
  exponent := Elkies28.K28Q025.datum037.exponent
  root0 := Elkies28.K28Q025.datum037.root
  root1 := Elkies28.K28Q025.datum038.root
  root2 := Elkies28.K28Q025.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27454, by decide⟩ ⟨27455, by decide⟩ ⟨27456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138239) = [(27454, 2), (27455, 2), (27456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum037 (mem137 Elkies28.K28Q025.datum037 hm0) ⟨27454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum038 (mem137 Elkies28.K28Q025.datum038 hm1) ⟨27455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum039 (mem137 Elkies28.K28Q025.datum039 hm2) ⟨27456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138239

namespace Row138240
local instance : Fact (Nat.Prime 317923) := ⟨Elkies28.K28Q025.datum046.prime⟩
noncomputable def split : SplitData 317923 where
  t0 := Elkies28.K28Q025.datum046.translatedRoot
  t1 := Elkies28.K28Q025.datum047.translatedRoot
  t2 := Elkies28.K28Q025.datum048.translatedRoot
  exponent := Elkies28.K28Q025.datum046.exponent
  root0 := Elkies28.K28Q025.datum046.root
  root1 := Elkies28.K28Q025.datum047.root
  root2 := Elkies28.K28Q025.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27463, by decide⟩ ⟨27464, by decide⟩ ⟨27465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138240) = [(27463, 2), (27464, 2), (27465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum046 (mem137 Elkies28.K28Q025.datum046 hm0) ⟨27463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum047 (mem137 Elkies28.K28Q025.datum047 hm1) ⟨27464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum048 (mem137 Elkies28.K28Q025.datum048 hm2) ⟨27465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138240

namespace Row138241
local instance : Fact (Nat.Prime 317969) := ⟨Elkies28.K28Q025.datum051.prime⟩
noncomputable def split : SplitData 317969 where
  t0 := Elkies28.K28Q025.datum051.translatedRoot
  t1 := Elkies28.K28Q025.datum052.translatedRoot
  t2 := Elkies28.K28Q025.datum053.translatedRoot
  exponent := Elkies28.K28Q025.datum051.exponent
  root0 := Elkies28.K28Q025.datum051.root
  root1 := Elkies28.K28Q025.datum052.root
  root2 := Elkies28.K28Q025.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27468, by decide⟩ ⟨27469, by decide⟩ ⟨27470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138241) = [(27468, 2), (27469, 2), (27470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum051 (mem137 Elkies28.K28Q025.datum051 hm0) ⟨27468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum052 (mem137 Elkies28.K28Q025.datum052 hm1) ⟨27469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum053 (mem137 Elkies28.K28Q025.datum053 hm2) ⟨27470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138241

namespace Row138242
local instance : Fact (Nat.Prime 318001) := ⟨Elkies28.K28Q025.datum056.prime⟩
noncomputable def split : SplitData 318001 where
  t0 := Elkies28.K28Q025.datum056.translatedRoot
  t1 := Elkies28.K28Q025.datum057.translatedRoot
  t2 := Elkies28.K28Q025.datum058.translatedRoot
  exponent := Elkies28.K28Q025.datum056.exponent
  root0 := Elkies28.K28Q025.datum056.root
  root1 := Elkies28.K28Q025.datum057.root
  root2 := Elkies28.K28Q025.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27473, by decide⟩ ⟨27474, by decide⟩ ⟨27475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138242) = [(27473, 2), (27474, 2), (27475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum056 (mem137 Elkies28.K28Q025.datum056 hm0) ⟨27473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum057 (mem137 Elkies28.K28Q025.datum057 hm1) ⟨27474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum058 (mem137 Elkies28.K28Q025.datum058 hm2) ⟨27475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138242

namespace Row138243
local instance : Fact (Nat.Prime 318127) := ⟨Elkies28.K28Q025.datum062.prime⟩
noncomputable def split : SplitData 318127 where
  t0 := Elkies28.K28Q025.datum062.translatedRoot
  t1 := Elkies28.K28Q025.datum063.translatedRoot
  t2 := Elkies28.K28Q025.datum064.translatedRoot
  exponent := Elkies28.K28Q025.datum062.exponent
  root0 := Elkies28.K28Q025.datum062.root
  root1 := Elkies28.K28Q025.datum063.root
  root2 := Elkies28.K28Q025.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27479, by decide⟩ ⟨27480, by decide⟩ ⟨27481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138243) = [(27479, 2), (27480, 2), (27481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum062 (mem137 Elkies28.K28Q025.datum062 hm0) ⟨27479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum063 (mem137 Elkies28.K28Q025.datum063 hm1) ⟨27480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum064 (mem137 Elkies28.K28Q025.datum064 hm2) ⟨27481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138243

namespace Row138244
local instance : Fact (Nat.Prime 318211) := ⟨Elkies28.K28Q025.datum070.prime⟩
noncomputable def split : SplitData 318211 where
  t0 := Elkies28.K28Q025.datum070.translatedRoot
  t1 := Elkies28.K28Q025.datum071.translatedRoot
  t2 := Elkies28.K28Q025.datum072.translatedRoot
  exponent := Elkies28.K28Q025.datum070.exponent
  root0 := Elkies28.K28Q025.datum070.root
  root1 := Elkies28.K28Q025.datum071.root
  root2 := Elkies28.K28Q025.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27487, by decide⟩ ⟨27488, by decide⟩ ⟨27489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138244) = [(27487, 2), (27488, 2), (27489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum070 (mem137 Elkies28.K28Q025.datum070 hm0) ⟨27487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum071 (mem137 Elkies28.K28Q025.datum071 hm1) ⟨27488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum072 (mem137 Elkies28.K28Q025.datum072 hm2) ⟨27489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138244

namespace Row138245
local instance : Fact (Nat.Prime 318271) := ⟨Elkies28.K28Q025.datum075.prime⟩
noncomputable def split : SplitData 318271 where
  t0 := Elkies28.K28Q025.datum075.translatedRoot
  t1 := Elkies28.K28Q025.datum076.translatedRoot
  t2 := Elkies28.K28Q025.datum077.translatedRoot
  exponent := Elkies28.K28Q025.datum075.exponent
  root0 := Elkies28.K28Q025.datum075.root
  root1 := Elkies28.K28Q025.datum076.root
  root2 := Elkies28.K28Q025.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27492, by decide⟩ ⟨27493, by decide⟩ ⟨27494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138245) = [(27492, 2), (27493, 2), (27494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum075 (mem137 Elkies28.K28Q025.datum075 hm0) ⟨27492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum076 (mem137 Elkies28.K28Q025.datum076 hm1) ⟨27493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum077 (mem137 Elkies28.K28Q025.datum077 hm2) ⟨27494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138245

namespace Row138246
local instance : Fact (Nat.Prime 318473) := ⟨Elkies28.K28Q025.datum086.prime⟩
noncomputable def split : SplitData 318473 where
  t0 := Elkies28.K28Q025.datum086.translatedRoot
  t1 := Elkies28.K28Q025.datum087.translatedRoot
  t2 := Elkies28.K28Q025.datum088.translatedRoot
  exponent := Elkies28.K28Q025.datum086.exponent
  root0 := Elkies28.K28Q025.datum086.root
  root1 := Elkies28.K28Q025.datum087.root
  root2 := Elkies28.K28Q025.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27503, by decide⟩ ⟨27504, by decide⟩ ⟨27505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138246) = [(27503, 2), (27504, 2), (27505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum086 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum087 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum088 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum086 (mem137 Elkies28.K28Q025.datum086 hm0) ⟨27503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum087 (mem137 Elkies28.K28Q025.datum087 hm1) ⟨27504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum088 (mem137 Elkies28.K28Q025.datum088 hm2) ⟨27505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138246

namespace Row138247
local instance : Fact (Nat.Prime 318559) := ⟨Elkies28.K28Q025.datum091.prime⟩
noncomputable def split : SplitData 318559 where
  t0 := Elkies28.K28Q025.datum091.translatedRoot
  t1 := Elkies28.K28Q025.datum092.translatedRoot
  t2 := Elkies28.K28Q025.datum093.translatedRoot
  exponent := Elkies28.K28Q025.datum091.exponent
  root0 := Elkies28.K28Q025.datum091.root
  root1 := Elkies28.K28Q025.datum092.root
  root2 := Elkies28.K28Q025.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27508, by decide⟩ ⟨27509, by decide⟩ ⟨27510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138247) = [(27508, 2), (27509, 2), (27510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum091 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum092 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum093 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum091 (mem137 Elkies28.K28Q025.datum091 hm0) ⟨27508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum092 (mem137 Elkies28.K28Q025.datum092 hm1) ⟨27509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum093 (mem137 Elkies28.K28Q025.datum093 hm2) ⟨27510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138247

def part000 : List (Fin 149155) := [rowFin 138148, rowFin 138149, rowFin 138150, rowFin 138151, rowFin 138152, rowFin 138153, rowFin 138154, rowFin 138155, rowFin 138156, rowFin 138157]

def part001 : List (Fin 149155) := [rowFin 138158, rowFin 138159, rowFin 138160, rowFin 138161, rowFin 138162, rowFin 138163, rowFin 138164, rowFin 138165, rowFin 138166, rowFin 138167]

def part002 : List (Fin 149155) := [rowFin 138168, rowFin 138169, rowFin 138170, rowFin 138171, rowFin 138172, rowFin 138173, rowFin 138174, rowFin 138175, rowFin 138176, rowFin 138177]

def part003 : List (Fin 149155) := [rowFin 138178, rowFin 138179, rowFin 138180, rowFin 138181, rowFin 138182, rowFin 138183, rowFin 138184, rowFin 138185, rowFin 138186, rowFin 138187]

def part004 : List (Fin 149155) := [rowFin 138188, rowFin 138189, rowFin 138190, rowFin 138191, rowFin 138192, rowFin 138193, rowFin 138194, rowFin 138195, rowFin 138196, rowFin 138197]

def part005 : List (Fin 149155) := [rowFin 138198, rowFin 138199, rowFin 138200, rowFin 138201, rowFin 138202, rowFin 138203, rowFin 138204, rowFin 138205, rowFin 138206, rowFin 138207]

def part006 : List (Fin 149155) := [rowFin 138208, rowFin 138209, rowFin 138210, rowFin 138211, rowFin 138212, rowFin 138213, rowFin 138214, rowFin 138215, rowFin 138216, rowFin 138217]

def part007 : List (Fin 149155) := [rowFin 138218, rowFin 138219, rowFin 138220, rowFin 138221, rowFin 138222, rowFin 138223, rowFin 138224, rowFin 138225, rowFin 138226, rowFin 138227]

def part008 : List (Fin 149155) := [rowFin 138228, rowFin 138229, rowFin 138230, rowFin 138231, rowFin 138232, rowFin 138233, rowFin 138234, rowFin 138235, rowFin 138236, rowFin 138237]

def part009 : List (Fin 149155) := [rowFin 138238, rowFin 138239, rowFin 138240, rowFin 138241, rowFin 138242, rowFin 138243, rowFin 138244, rowFin 138245, rowFin 138246, rowFin 138247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138148.done (And.intro Row138149.done (And.intro Row138150.done (And.intro Row138151.done (And.intro Row138152.done (And.intro Row138153.done (And.intro Row138154.done (And.intro Row138155.done (And.intro Row138156.done (Row138157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138158.done (And.intro Row138159.done (And.intro Row138160.done (And.intro Row138161.done (And.intro Row138162.done (And.intro Row138163.done (And.intro Row138164.done (And.intro Row138165.done (And.intro Row138166.done (Row138167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138168.done (And.intro Row138169.done (And.intro Row138170.done (And.intro Row138171.done (And.intro Row138172.done (And.intro Row138173.done (And.intro Row138174.done (And.intro Row138175.done (And.intro Row138176.done (Row138177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138178.done (And.intro Row138179.done (And.intro Row138180.done (And.intro Row138181.done (And.intro Row138182.done (And.intro Row138183.done (And.intro Row138184.done (And.intro Row138185.done (And.intro Row138186.done (Row138187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138188.done (And.intro Row138189.done (And.intro Row138190.done (And.intro Row138191.done (And.intro Row138192.done (And.intro Row138193.done (And.intro Row138194.done (And.intro Row138195.done (And.intro Row138196.done (Row138197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138198.done (And.intro Row138199.done (And.intro Row138200.done (And.intro Row138201.done (And.intro Row138202.done (And.intro Row138203.done (And.intro Row138204.done (And.intro Row138205.done (And.intro Row138206.done (Row138207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138208.done (And.intro Row138209.done (And.intro Row138210.done (And.intro Row138211.done (And.intro Row138212.done (And.intro Row138213.done (And.intro Row138214.done (And.intro Row138215.done (And.intro Row138216.done (Row138217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138218.done (And.intro Row138219.done (And.intro Row138220.done (And.intro Row138221.done (And.intro Row138222.done (And.intro Row138223.done (And.intro Row138224.done (And.intro Row138225.done (And.intro Row138226.done (Row138227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138228.done (And.intro Row138229.done (And.intro Row138230.done (And.intro Row138231.done (And.intro Row138232.done (And.intro Row138233.done (And.intro Row138234.done (And.intro Row138235.done (And.intro Row138236.done (Row138237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138238.done (And.intro Row138239.done (And.intro Row138240.done (And.intro Row138241.done (And.intro Row138242.done (And.intro Row138243.done (And.intro Row138244.done (And.intro Row138245.done (And.intro Row138246.done (Row138247.done)))))))))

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
end Elkies28.ScalarShards.G046
