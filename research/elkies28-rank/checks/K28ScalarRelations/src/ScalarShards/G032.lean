import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q002
import roots.K28Q003
import roots.K28Q004

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G032
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem092 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C092.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem093 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C093.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem094 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C094.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem095 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C095.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))

namespace Row136748
local instance : Fact (Nat.Prime 207127) := ⟨Elkies28.K28Q002.datum349.prime⟩
noncomputable def split : SplitData 207127 where
  t0 := Elkies28.K28Q002.datum349.translatedRoot
  t1 := Elkies28.K28Q002.datum350.translatedRoot
  t2 := Elkies28.K28Q002.datum351.translatedRoot
  exponent := Elkies28.K28Q002.datum349.exponent
  root0 := Elkies28.K28Q002.datum349.root
  root1 := Elkies28.K28Q002.datum350.root
  root2 := Elkies28.K28Q002.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18566, by decide⟩ ⟨18567, by decide⟩ ⟨18568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136748) = [(18566, 2), (18567, 2), (18568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum349 (mem092 Elkies28.K28Q002.datum349 hm0) ⟨18566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum350 (mem092 Elkies28.K28Q002.datum350 hm1) ⟨18567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum351 (mem092 Elkies28.K28Q002.datum351 hm2) ⟨18568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136748

namespace Row136749
local instance : Fact (Nat.Prime 207139) := ⟨Elkies28.K28Q002.datum352.prime⟩
noncomputable def split : SplitData 207139 where
  t0 := Elkies28.K28Q002.datum352.translatedRoot
  t1 := Elkies28.K28Q002.datum353.translatedRoot
  t2 := Elkies28.K28Q002.datum354.translatedRoot
  exponent := Elkies28.K28Q002.datum352.exponent
  root0 := Elkies28.K28Q002.datum352.root
  root1 := Elkies28.K28Q002.datum353.root
  root2 := Elkies28.K28Q002.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18569, by decide⟩ ⟨18570, by decide⟩ ⟨18571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136749) = [(18569, 2), (18570, 2), (18571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum352 (mem092 Elkies28.K28Q002.datum352 hm0) ⟨18569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum353 (mem092 Elkies28.K28Q002.datum353 hm1) ⟨18570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum354 (mem092 Elkies28.K28Q002.datum354 hm2) ⟨18571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136749

namespace Row136750
local instance : Fact (Nat.Prime 207287) := ⟨Elkies28.K28Q002.datum360.prime⟩
noncomputable def split : SplitData 207287 where
  t0 := Elkies28.K28Q002.datum360.translatedRoot
  t1 := Elkies28.K28Q002.datum361.translatedRoot
  t2 := Elkies28.K28Q002.datum362.translatedRoot
  exponent := Elkies28.K28Q002.datum360.exponent
  root0 := Elkies28.K28Q002.datum360.root
  root1 := Elkies28.K28Q002.datum361.root
  root2 := Elkies28.K28Q002.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18577, by decide⟩ ⟨18578, by decide⟩ ⟨18579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136750) = [(18577, 2), (18578, 2), (18579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum360 (mem092 Elkies28.K28Q002.datum360 hm0) ⟨18577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum361 (mem092 Elkies28.K28Q002.datum361 hm1) ⟨18578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum362 (mem092 Elkies28.K28Q002.datum362 hm2) ⟨18579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136750

namespace Row136751
local instance : Fact (Nat.Prime 207377) := ⟨Elkies28.K28Q002.datum370.prime⟩
noncomputable def split : SplitData 207377 where
  t0 := Elkies28.K28Q002.datum370.translatedRoot
  t1 := Elkies28.K28Q002.datum371.translatedRoot
  t2 := Elkies28.K28Q002.datum372.translatedRoot
  exponent := Elkies28.K28Q002.datum370.exponent
  root0 := Elkies28.K28Q002.datum370.root
  root1 := Elkies28.K28Q002.datum371.root
  root2 := Elkies28.K28Q002.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18587, by decide⟩ ⟨18588, by decide⟩ ⟨18589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136751) = [(18587, 2), (18588, 2), (18589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum370 (mem092 Elkies28.K28Q002.datum370 hm0) ⟨18587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum371 (mem092 Elkies28.K28Q002.datum371 hm1) ⟨18588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum372 (mem092 Elkies28.K28Q002.datum372 hm2) ⟨18589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136751

namespace Row136752
local instance : Fact (Nat.Prime 207433) := ⟨Elkies28.K28Q002.datum374.prime⟩
noncomputable def split : SplitData 207433 where
  t0 := Elkies28.K28Q002.datum374.translatedRoot
  t1 := Elkies28.K28Q002.datum375.translatedRoot
  t2 := Elkies28.K28Q002.datum376.translatedRoot
  exponent := Elkies28.K28Q002.datum374.exponent
  root0 := Elkies28.K28Q002.datum374.root
  root1 := Elkies28.K28Q002.datum375.root
  root2 := Elkies28.K28Q002.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18591, by decide⟩ ⟨18592, by decide⟩ ⟨18593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136752) = [(18591, 2), (18592, 2), (18593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum374 (mem092 Elkies28.K28Q002.datum374 hm0) ⟨18591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum375 (mem092 Elkies28.K28Q002.datum375 hm1) ⟨18592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum376 (mem092 Elkies28.K28Q002.datum376 hm2) ⟨18593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136752

namespace Row136753
local instance : Fact (Nat.Prime 207509) := ⟨Elkies28.K28Q002.datum384.prime⟩
noncomputable def split : SplitData 207509 where
  t0 := Elkies28.K28Q002.datum384.translatedRoot
  t1 := Elkies28.K28Q002.datum385.translatedRoot
  t2 := Elkies28.K28Q002.datum386.translatedRoot
  exponent := Elkies28.K28Q002.datum384.exponent
  root0 := Elkies28.K28Q002.datum384.root
  root1 := Elkies28.K28Q002.datum385.root
  root2 := Elkies28.K28Q002.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18601, by decide⟩ ⟨18602, by decide⟩ ⟨18603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136753) = [(18601, 2), (18602, 2), (18603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum384 (mem093 Elkies28.K28Q002.datum384 hm0) ⟨18601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum385 (mem093 Elkies28.K28Q002.datum385 hm1) ⟨18602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum386 (mem093 Elkies28.K28Q002.datum386 hm2) ⟨18603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136753

namespace Row136754
local instance : Fact (Nat.Prime 207563) := ⟨Elkies28.K28Q002.datum391.prime⟩
noncomputable def split : SplitData 207563 where
  t0 := Elkies28.K28Q002.datum391.translatedRoot
  t1 := Elkies28.K28Q002.datum392.translatedRoot
  t2 := Elkies28.K28Q002.datum393.translatedRoot
  exponent := Elkies28.K28Q002.datum391.exponent
  root0 := Elkies28.K28Q002.datum391.root
  root1 := Elkies28.K28Q002.datum392.root
  root2 := Elkies28.K28Q002.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18608, by decide⟩ ⟨18609, by decide⟩ ⟨18610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136754) = [(18608, 2), (18609, 2), (18610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum391 (mem093 Elkies28.K28Q002.datum391 hm0) ⟨18608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum392 (mem093 Elkies28.K28Q002.datum392 hm1) ⟨18609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum393 (mem093 Elkies28.K28Q002.datum393 hm2) ⟨18610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136754

namespace Row136755
local instance : Fact (Nat.Prime 207629) := ⟨Elkies28.K28Q002.datum396.prime⟩
noncomputable def split : SplitData 207629 where
  t0 := Elkies28.K28Q002.datum396.translatedRoot
  t1 := Elkies28.K28Q002.datum397.translatedRoot
  t2 := Elkies28.K28Q002.datum398.translatedRoot
  exponent := Elkies28.K28Q002.datum396.exponent
  root0 := Elkies28.K28Q002.datum396.root
  root1 := Elkies28.K28Q002.datum397.root
  root2 := Elkies28.K28Q002.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18613, by decide⟩ ⟨18614, by decide⟩ ⟨18615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136755) = [(18613, 2), (18614, 2), (18615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum396 (mem093 Elkies28.K28Q002.datum396 hm0) ⟨18613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum397 (mem093 Elkies28.K28Q002.datum397 hm1) ⟨18614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum398 (mem093 Elkies28.K28Q002.datum398 hm2) ⟨18615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136755

namespace Row136756
local instance : Fact (Nat.Prime 207769) := ⟨Elkies28.K28Q003.datum004.prime⟩
noncomputable def split : SplitData 207769 where
  t0 := Elkies28.K28Q003.datum004.translatedRoot
  t1 := Elkies28.K28Q003.datum005.translatedRoot
  t2 := Elkies28.K28Q003.datum006.translatedRoot
  exponent := Elkies28.K28Q003.datum004.exponent
  root0 := Elkies28.K28Q003.datum004.root
  root1 := Elkies28.K28Q003.datum005.root
  root2 := Elkies28.K28Q003.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18621, by decide⟩ ⟨18622, by decide⟩ ⟨18623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136756) = [(18621, 2), (18622, 2), (18623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum004 (mem093 Elkies28.K28Q003.datum004 hm0) ⟨18621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum005 (mem093 Elkies28.K28Q003.datum005 hm1) ⟨18622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum006 (mem093 Elkies28.K28Q003.datum006 hm2) ⟨18623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136756

namespace Row136757
local instance : Fact (Nat.Prime 207941) := ⟨Elkies28.K28Q003.datum012.prime⟩
noncomputable def split : SplitData 207941 where
  t0 := Elkies28.K28Q003.datum012.translatedRoot
  t1 := Elkies28.K28Q003.datum013.translatedRoot
  t2 := Elkies28.K28Q003.datum014.translatedRoot
  exponent := Elkies28.K28Q003.datum012.exponent
  root0 := Elkies28.K28Q003.datum012.root
  root1 := Elkies28.K28Q003.datum013.root
  root2 := Elkies28.K28Q003.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18629, by decide⟩ ⟨18630, by decide⟩ ⟨18631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136757) = [(18629, 2), (18630, 2), (18631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum012 (mem093 Elkies28.K28Q003.datum012 hm0) ⟨18629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum013 (mem093 Elkies28.K28Q003.datum013 hm1) ⟨18630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum014 (mem093 Elkies28.K28Q003.datum014 hm2) ⟨18631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136757

namespace Row136758
local instance : Fact (Nat.Prime 207973) := ⟨Elkies28.K28Q003.datum018.prime⟩
noncomputable def split : SplitData 207973 where
  t0 := Elkies28.K28Q003.datum018.translatedRoot
  t1 := Elkies28.K28Q003.datum019.translatedRoot
  t2 := Elkies28.K28Q003.datum020.translatedRoot
  exponent := Elkies28.K28Q003.datum018.exponent
  root0 := Elkies28.K28Q003.datum018.root
  root1 := Elkies28.K28Q003.datum019.root
  root2 := Elkies28.K28Q003.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18635, by decide⟩ ⟨18636, by decide⟩ ⟨18637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136758) = [(18635, 2), (18636, 2), (18637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum018 (mem093 Elkies28.K28Q003.datum018 hm0) ⟨18635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum019 (mem093 Elkies28.K28Q003.datum019 hm1) ⟨18636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum020 (mem093 Elkies28.K28Q003.datum020 hm2) ⟨18637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136758

namespace Row136759
local instance : Fact (Nat.Prime 208073) := ⟨Elkies28.K28Q003.datum026.prime⟩
noncomputable def split : SplitData 208073 where
  t0 := Elkies28.K28Q003.datum026.translatedRoot
  t1 := Elkies28.K28Q003.datum027.translatedRoot
  t2 := Elkies28.K28Q003.datum028.translatedRoot
  exponent := Elkies28.K28Q003.datum026.exponent
  root0 := Elkies28.K28Q003.datum026.root
  root1 := Elkies28.K28Q003.datum027.root
  root2 := Elkies28.K28Q003.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18643, by decide⟩ ⟨18644, by decide⟩ ⟨18645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136759) = [(18643, 2), (18644, 2), (18645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum026 (mem093 Elkies28.K28Q003.datum026 hm0) ⟨18643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum027 (mem093 Elkies28.K28Q003.datum027 hm1) ⟨18644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum028 (mem093 Elkies28.K28Q003.datum028 hm2) ⟨18645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136759

namespace Row136760
local instance : Fact (Nat.Prime 208121) := ⟨Elkies28.K28Q003.datum029.prime⟩
noncomputable def split : SplitData 208121 where
  t0 := Elkies28.K28Q003.datum029.translatedRoot
  t1 := Elkies28.K28Q003.datum030.translatedRoot
  t2 := Elkies28.K28Q003.datum031.translatedRoot
  exponent := Elkies28.K28Q003.datum029.exponent
  root0 := Elkies28.K28Q003.datum029.root
  root1 := Elkies28.K28Q003.datum030.root
  root2 := Elkies28.K28Q003.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18646, by decide⟩ ⟨18647, by decide⟩ ⟨18648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136760) = [(18646, 2), (18647, 2), (18648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum029 (mem093 Elkies28.K28Q003.datum029 hm0) ⟨18646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum030 (mem093 Elkies28.K28Q003.datum030 hm1) ⟨18647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum031 (mem093 Elkies28.K28Q003.datum031 hm2) ⟨18648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136760

namespace Row136761
local instance : Fact (Nat.Prime 208223) := ⟨Elkies28.K28Q003.datum038.prime⟩
noncomputable def split : SplitData 208223 where
  t0 := Elkies28.K28Q003.datum038.translatedRoot
  t1 := Elkies28.K28Q003.datum039.translatedRoot
  t2 := Elkies28.K28Q003.datum040.translatedRoot
  exponent := Elkies28.K28Q003.datum038.exponent
  root0 := Elkies28.K28Q003.datum038.root
  root1 := Elkies28.K28Q003.datum039.root
  root2 := Elkies28.K28Q003.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18655, by decide⟩ ⟨18656, by decide⟩ ⟨18657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136761) = [(18655, 2), (18656, 2), (18657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum038 (mem093 Elkies28.K28Q003.datum038 hm0) ⟨18655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum039 (mem093 Elkies28.K28Q003.datum039 hm1) ⟨18656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum040 (mem093 Elkies28.K28Q003.datum040 hm2) ⟨18657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136761

namespace Row136762
local instance : Fact (Nat.Prime 208231) := ⟨Elkies28.K28Q003.datum041.prime⟩
noncomputable def split : SplitData 208231 where
  t0 := Elkies28.K28Q003.datum041.translatedRoot
  t1 := Elkies28.K28Q003.datum042.translatedRoot
  t2 := Elkies28.K28Q003.datum043.translatedRoot
  exponent := Elkies28.K28Q003.datum041.exponent
  root0 := Elkies28.K28Q003.datum041.root
  root1 := Elkies28.K28Q003.datum042.root
  root2 := Elkies28.K28Q003.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18658, by decide⟩ ⟨18659, by decide⟩ ⟨18660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136762) = [(18658, 2), (18659, 2), (18660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum041 (mem093 Elkies28.K28Q003.datum041 hm0) ⟨18658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum042 (mem093 Elkies28.K28Q003.datum042 hm1) ⟨18659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum043 (mem093 Elkies28.K28Q003.datum043 hm2) ⟨18660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136762

namespace Row136763
local instance : Fact (Nat.Prime 208291) := ⟨Elkies28.K28Q003.datum046.prime⟩
noncomputable def split : SplitData 208291 where
  t0 := Elkies28.K28Q003.datum046.translatedRoot
  t1 := Elkies28.K28Q003.datum047.translatedRoot
  t2 := Elkies28.K28Q003.datum048.translatedRoot
  exponent := Elkies28.K28Q003.datum046.exponent
  root0 := Elkies28.K28Q003.datum046.root
  root1 := Elkies28.K28Q003.datum047.root
  root2 := Elkies28.K28Q003.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18663, by decide⟩ ⟨18664, by decide⟩ ⟨18665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136763) = [(18663, 2), (18664, 2), (18665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum046 (mem093 Elkies28.K28Q003.datum046 hm0) ⟨18663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum047 (mem093 Elkies28.K28Q003.datum047 hm1) ⟨18664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum048 (mem093 Elkies28.K28Q003.datum048 hm2) ⟨18665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136763

namespace Row136764
local instance : Fact (Nat.Prime 208387) := ⟨Elkies28.K28Q003.datum052.prime⟩
noncomputable def split : SplitData 208387 where
  t0 := Elkies28.K28Q003.datum052.translatedRoot
  t1 := Elkies28.K28Q003.datum053.translatedRoot
  t2 := Elkies28.K28Q003.datum054.translatedRoot
  exponent := Elkies28.K28Q003.datum052.exponent
  root0 := Elkies28.K28Q003.datum052.root
  root1 := Elkies28.K28Q003.datum053.root
  root2 := Elkies28.K28Q003.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18669, by decide⟩ ⟨18670, by decide⟩ ⟨18671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136764) = [(18669, 2), (18670, 2), (18671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum052 (mem093 Elkies28.K28Q003.datum052 hm0) ⟨18669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum053 (mem093 Elkies28.K28Q003.datum053 hm1) ⟨18670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum054 (mem093 Elkies28.K28Q003.datum054 hm2) ⟨18671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136764

namespace Row136765
local instance : Fact (Nat.Prime 208409) := ⟨Elkies28.K28Q003.datum056.prime⟩
noncomputable def split : SplitData 208409 where
  t0 := Elkies28.K28Q003.datum056.translatedRoot
  t1 := Elkies28.K28Q003.datum057.translatedRoot
  t2 := Elkies28.K28Q003.datum058.translatedRoot
  exponent := Elkies28.K28Q003.datum056.exponent
  root0 := Elkies28.K28Q003.datum056.root
  root1 := Elkies28.K28Q003.datum057.root
  root2 := Elkies28.K28Q003.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18673, by decide⟩ ⟨18674, by decide⟩ ⟨18675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136765) = [(18673, 2), (18674, 2), (18675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum056 (mem093 Elkies28.K28Q003.datum056 hm0) ⟨18673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum057 (mem093 Elkies28.K28Q003.datum057 hm1) ⟨18674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum058 (mem093 Elkies28.K28Q003.datum058 hm2) ⟨18675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136765

namespace Row136766
local instance : Fact (Nat.Prime 208489) := ⟨Elkies28.K28Q003.datum060.prime⟩
noncomputable def split : SplitData 208489 where
  t0 := Elkies28.K28Q003.datum060.translatedRoot
  t1 := Elkies28.K28Q003.datum061.translatedRoot
  t2 := Elkies28.K28Q003.datum062.translatedRoot
  exponent := Elkies28.K28Q003.datum060.exponent
  root0 := Elkies28.K28Q003.datum060.root
  root1 := Elkies28.K28Q003.datum061.root
  root2 := Elkies28.K28Q003.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18677, by decide⟩ ⟨18678, by decide⟩ ⟨18679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136766) = [(18677, 2), (18678, 2), (18679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum060 (mem093 Elkies28.K28Q003.datum060 hm0) ⟨18677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum061 (mem093 Elkies28.K28Q003.datum061 hm1) ⟨18678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum062 (mem093 Elkies28.K28Q003.datum062 hm2) ⟨18679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136766

namespace Row136767
local instance : Fact (Nat.Prime 208511) := ⟨Elkies28.K28Q003.datum065.prime⟩
noncomputable def split : SplitData 208511 where
  t0 := Elkies28.K28Q003.datum065.translatedRoot
  t1 := Elkies28.K28Q003.datum066.translatedRoot
  t2 := Elkies28.K28Q003.datum067.translatedRoot
  exponent := Elkies28.K28Q003.datum065.exponent
  root0 := Elkies28.K28Q003.datum065.root
  root1 := Elkies28.K28Q003.datum066.root
  root2 := Elkies28.K28Q003.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18682, by decide⟩ ⟨18683, by decide⟩ ⟨18684, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136767) = [(18682, 2), (18683, 2), (18684, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum065 (mem093 Elkies28.K28Q003.datum065 hm0) ⟨18682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum066 (mem093 Elkies28.K28Q003.datum066 hm1) ⟨18683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum067 (mem093 Elkies28.K28Q003.datum067 hm2) ⟨18684, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136767

namespace Row136768
local instance : Fact (Nat.Prime 208519) := ⟨Elkies28.K28Q003.datum069.prime⟩
noncomputable def split : SplitData 208519 where
  t0 := Elkies28.K28Q003.datum069.translatedRoot
  t1 := Elkies28.K28Q003.datum070.translatedRoot
  t2 := Elkies28.K28Q003.datum071.translatedRoot
  exponent := Elkies28.K28Q003.datum069.exponent
  root0 := Elkies28.K28Q003.datum069.root
  root1 := Elkies28.K28Q003.datum070.root
  root2 := Elkies28.K28Q003.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18686, by decide⟩ ⟨18687, by decide⟩ ⟨18688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136768) = [(18686, 2), (18687, 2), (18688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum069 (mem093 Elkies28.K28Q003.datum069 hm0) ⟨18686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum070 (mem093 Elkies28.K28Q003.datum070 hm1) ⟨18687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum071 (mem093 Elkies28.K28Q003.datum071 hm2) ⟨18688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136768

namespace Row136769
local instance : Fact (Nat.Prime 208577) := ⟨Elkies28.K28Q003.datum072.prime⟩
noncomputable def split : SplitData 208577 where
  t0 := Elkies28.K28Q003.datum072.translatedRoot
  t1 := Elkies28.K28Q003.datum073.translatedRoot
  t2 := Elkies28.K28Q003.datum074.translatedRoot
  exponent := Elkies28.K28Q003.datum072.exponent
  root0 := Elkies28.K28Q003.datum072.root
  root1 := Elkies28.K28Q003.datum073.root
  root2 := Elkies28.K28Q003.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18689, by decide⟩ ⟨18690, by decide⟩ ⟨18691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136769) = [(18689, 2), (18690, 2), (18691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum072 (mem093 Elkies28.K28Q003.datum072 hm0) ⟨18689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum073 (mem093 Elkies28.K28Q003.datum073 hm1) ⟨18690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum074 (mem093 Elkies28.K28Q003.datum074 hm2) ⟨18691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136769

namespace Row136770
local instance : Fact (Nat.Prime 208591) := ⟨Elkies28.K28Q003.datum076.prime⟩
noncomputable def split : SplitData 208591 where
  t0 := Elkies28.K28Q003.datum076.translatedRoot
  t1 := Elkies28.K28Q003.datum077.translatedRoot
  t2 := Elkies28.K28Q003.datum078.translatedRoot
  exponent := Elkies28.K28Q003.datum076.exponent
  root0 := Elkies28.K28Q003.datum076.root
  root1 := Elkies28.K28Q003.datum077.root
  root2 := Elkies28.K28Q003.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18693, by decide⟩ ⟨18694, by decide⟩ ⟨18695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136770) = [(18693, 2), (18694, 2), (18695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum076 (mem093 Elkies28.K28Q003.datum076 hm0) ⟨18693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum077 (mem093 Elkies28.K28Q003.datum077 hm1) ⟨18694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum078 (mem093 Elkies28.K28Q003.datum078 hm2) ⟨18695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136770

namespace Row136771
local instance : Fact (Nat.Prime 208843) := ⟨Elkies28.K28Q003.datum088.prime⟩
noncomputable def split : SplitData 208843 where
  t0 := Elkies28.K28Q003.datum088.translatedRoot
  t1 := Elkies28.K28Q003.datum089.translatedRoot
  t2 := Elkies28.K28Q003.datum090.translatedRoot
  exponent := Elkies28.K28Q003.datum088.exponent
  root0 := Elkies28.K28Q003.datum088.root
  root1 := Elkies28.K28Q003.datum089.root
  root2 := Elkies28.K28Q003.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18705, by decide⟩ ⟨18706, by decide⟩ ⟨18707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136771) = [(18705, 2), (18706, 2), (18707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum088 (mem093 Elkies28.K28Q003.datum088 hm0) ⟨18705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum089 (mem093 Elkies28.K28Q003.datum089 hm1) ⟨18706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum090 (mem093 Elkies28.K28Q003.datum090 hm2) ⟨18707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136771

namespace Row136772
local instance : Fact (Nat.Prime 208889) := ⟨Elkies28.K28Q003.datum092.prime⟩
noncomputable def split : SplitData 208889 where
  t0 := Elkies28.K28Q003.datum092.translatedRoot
  t1 := Elkies28.K28Q003.datum093.translatedRoot
  t2 := Elkies28.K28Q003.datum094.translatedRoot
  exponent := Elkies28.K28Q003.datum092.exponent
  root0 := Elkies28.K28Q003.datum092.root
  root1 := Elkies28.K28Q003.datum093.root
  root2 := Elkies28.K28Q003.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18709, by decide⟩ ⟨18710, by decide⟩ ⟨18711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136772) = [(18709, 2), (18710, 2), (18711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum092 (mem093 Elkies28.K28Q003.datum092 hm0) ⟨18709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum093 (mem093 Elkies28.K28Q003.datum093 hm1) ⟨18710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum094 (mem093 Elkies28.K28Q003.datum094 hm2) ⟨18711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136772

namespace Row136773
local instance : Fact (Nat.Prime 208997) := ⟨Elkies28.K28Q003.datum102.prime⟩
noncomputable def split : SplitData 208997 where
  t0 := Elkies28.K28Q003.datum102.translatedRoot
  t1 := Elkies28.K28Q003.datum103.translatedRoot
  t2 := Elkies28.K28Q003.datum104.translatedRoot
  exponent := Elkies28.K28Q003.datum102.exponent
  root0 := Elkies28.K28Q003.datum102.root
  root1 := Elkies28.K28Q003.datum103.root
  root2 := Elkies28.K28Q003.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18719, by decide⟩ ⟨18720, by decide⟩ ⟨18721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136773) = [(18719, 2), (18720, 2), (18721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum102 (mem093 Elkies28.K28Q003.datum102 hm0) ⟨18719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum103 (mem093 Elkies28.K28Q003.datum103 hm1) ⟨18720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum104 (mem093 Elkies28.K28Q003.datum104 hm2) ⟨18721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136773

namespace Row136774
local instance : Fact (Nat.Prime 209063) := ⟨Elkies28.K28Q003.datum107.prime⟩
noncomputable def split : SplitData 209063 where
  t0 := Elkies28.K28Q003.datum107.translatedRoot
  t1 := Elkies28.K28Q003.datum108.translatedRoot
  t2 := Elkies28.K28Q003.datum109.translatedRoot
  exponent := Elkies28.K28Q003.datum107.exponent
  root0 := Elkies28.K28Q003.datum107.root
  root1 := Elkies28.K28Q003.datum108.root
  root2 := Elkies28.K28Q003.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18724, by decide⟩ ⟨18725, by decide⟩ ⟨18726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136774) = [(18724, 2), (18725, 2), (18726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum107 (mem093 Elkies28.K28Q003.datum107 hm0) ⟨18724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum108 (mem093 Elkies28.K28Q003.datum108 hm1) ⟨18725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum109 (mem093 Elkies28.K28Q003.datum109 hm2) ⟨18726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136774

namespace Row136775
local instance : Fact (Nat.Prime 209123) := ⟨Elkies28.K28Q003.datum110.prime⟩
noncomputable def split : SplitData 209123 where
  t0 := Elkies28.K28Q003.datum110.translatedRoot
  t1 := Elkies28.K28Q003.datum111.translatedRoot
  t2 := Elkies28.K28Q003.datum112.translatedRoot
  exponent := Elkies28.K28Q003.datum110.exponent
  root0 := Elkies28.K28Q003.datum110.root
  root1 := Elkies28.K28Q003.datum111.root
  root2 := Elkies28.K28Q003.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18727, by decide⟩ ⟨18728, by decide⟩ ⟨18729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136775) = [(18727, 2), (18728, 2), (18729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum110 (mem093 Elkies28.K28Q003.datum110 hm0) ⟨18727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum111 (mem093 Elkies28.K28Q003.datum111 hm1) ⟨18728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum112 (mem093 Elkies28.K28Q003.datum112 hm2) ⟨18729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136775

namespace Row136776
local instance : Fact (Nat.Prime 209257) := ⟨Elkies28.K28Q003.datum119.prime⟩
noncomputable def split : SplitData 209257 where
  t0 := Elkies28.K28Q003.datum119.translatedRoot
  t1 := Elkies28.K28Q003.datum120.translatedRoot
  t2 := Elkies28.K28Q003.datum121.translatedRoot
  exponent := Elkies28.K28Q003.datum119.exponent
  root0 := Elkies28.K28Q003.datum119.root
  root1 := Elkies28.K28Q003.datum120.root
  root2 := Elkies28.K28Q003.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18736, by decide⟩ ⟨18737, by decide⟩ ⟨18738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136776) = [(18736, 2), (18737, 2), (18738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum119 (mem093 Elkies28.K28Q003.datum119 hm0) ⟨18736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum120 (mem093 Elkies28.K28Q003.datum120 hm1) ⟨18737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum121 (mem093 Elkies28.K28Q003.datum121 hm2) ⟨18738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136776

namespace Row136777
local instance : Fact (Nat.Prime 209353) := ⟨Elkies28.K28Q003.datum124.prime⟩
noncomputable def split : SplitData 209353 where
  t0 := Elkies28.K28Q003.datum124.translatedRoot
  t1 := Elkies28.K28Q003.datum125.translatedRoot
  t2 := Elkies28.K28Q003.datum126.translatedRoot
  exponent := Elkies28.K28Q003.datum124.exponent
  root0 := Elkies28.K28Q003.datum124.root
  root1 := Elkies28.K28Q003.datum125.root
  root2 := Elkies28.K28Q003.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18741, by decide⟩ ⟨18742, by decide⟩ ⟨18743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136777) = [(18741, 2), (18742, 2), (18743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum124 (mem093 Elkies28.K28Q003.datum124 hm0) ⟨18741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum125 (mem093 Elkies28.K28Q003.datum125 hm1) ⟨18742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum126 (mem093 Elkies28.K28Q003.datum126 hm2) ⟨18743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136777

namespace Row136778
local instance : Fact (Nat.Prime 209371) := ⟨Elkies28.K28Q003.datum128.prime⟩
noncomputable def split : SplitData 209371 where
  t0 := Elkies28.K28Q003.datum128.translatedRoot
  t1 := Elkies28.K28Q003.datum129.translatedRoot
  t2 := Elkies28.K28Q003.datum130.translatedRoot
  exponent := Elkies28.K28Q003.datum128.exponent
  root0 := Elkies28.K28Q003.datum128.root
  root1 := Elkies28.K28Q003.datum129.root
  root2 := Elkies28.K28Q003.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18745, by decide⟩ ⟨18746, by decide⟩ ⟨18747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136778) = [(18745, 2), (18746, 2), (18747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum128 (mem093 Elkies28.K28Q003.datum128 hm0) ⟨18745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum129 (mem093 Elkies28.K28Q003.datum129 hm1) ⟨18746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum130 (mem093 Elkies28.K28Q003.datum130 hm2) ⟨18747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136778

namespace Row136779
local instance : Fact (Nat.Prime 209401) := ⟨Elkies28.K28Q003.datum133.prime⟩
noncomputable def split : SplitData 209401 where
  t0 := Elkies28.K28Q003.datum133.translatedRoot
  t1 := Elkies28.K28Q003.datum134.translatedRoot
  t2 := Elkies28.K28Q003.datum135.translatedRoot
  exponent := Elkies28.K28Q003.datum133.exponent
  root0 := Elkies28.K28Q003.datum133.root
  root1 := Elkies28.K28Q003.datum134.root
  root2 := Elkies28.K28Q003.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18750, by decide⟩ ⟨18751, by decide⟩ ⟨18752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136779) = [(18750, 2), (18751, 2), (18752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum133 (mem093 Elkies28.K28Q003.datum133 hm0) ⟨18750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum134 (mem093 Elkies28.K28Q003.datum134 hm1) ⟨18751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum135 (mem093 Elkies28.K28Q003.datum135 hm2) ⟨18752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136779

namespace Row136780
local instance : Fact (Nat.Prime 209471) := ⟨Elkies28.K28Q003.datum138.prime⟩
noncomputable def split : SplitData 209471 where
  t0 := Elkies28.K28Q003.datum138.translatedRoot
  t1 := Elkies28.K28Q003.datum139.translatedRoot
  t2 := Elkies28.K28Q003.datum140.translatedRoot
  exponent := Elkies28.K28Q003.datum138.exponent
  root0 := Elkies28.K28Q003.datum138.root
  root1 := Elkies28.K28Q003.datum139.root
  root2 := Elkies28.K28Q003.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18755, by decide⟩ ⟨18756, by decide⟩ ⟨18757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136780) = [(18755, 2), (18756, 2), (18757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum138 (mem093 Elkies28.K28Q003.datum138 hm0) ⟨18755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum139 (mem093 Elkies28.K28Q003.datum139 hm1) ⟨18756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum140 (mem093 Elkies28.K28Q003.datum140 hm2) ⟨18757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136780

namespace Row136781
local instance : Fact (Nat.Prime 209497) := ⟨Elkies28.K28Q003.datum142.prime⟩
noncomputable def split : SplitData 209497 where
  t0 := Elkies28.K28Q003.datum142.translatedRoot
  t1 := Elkies28.K28Q003.datum143.translatedRoot
  t2 := Elkies28.K28Q003.datum144.translatedRoot
  exponent := Elkies28.K28Q003.datum142.exponent
  root0 := Elkies28.K28Q003.datum142.root
  root1 := Elkies28.K28Q003.datum143.root
  root2 := Elkies28.K28Q003.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18759, by decide⟩ ⟨18760, by decide⟩ ⟨18761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136781) = [(18759, 2), (18760, 2), (18761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum142 (mem093 Elkies28.K28Q003.datum142 hm0) ⟨18759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum143 (mem093 Elkies28.K28Q003.datum143 hm1) ⟨18760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum144 (mem093 Elkies28.K28Q003.datum144 hm2) ⟨18761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136781

namespace Row136782
local instance : Fact (Nat.Prime 209567) := ⟨Elkies28.K28Q003.datum148.prime⟩
noncomputable def split : SplitData 209567 where
  t0 := Elkies28.K28Q003.datum148.translatedRoot
  t1 := Elkies28.K28Q003.datum149.translatedRoot
  t2 := Elkies28.K28Q003.datum150.translatedRoot
  exponent := Elkies28.K28Q003.datum148.exponent
  root0 := Elkies28.K28Q003.datum148.root
  root1 := Elkies28.K28Q003.datum149.root
  root2 := Elkies28.K28Q003.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18765, by decide⟩ ⟨18766, by decide⟩ ⟨18767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136782) = [(18765, 2), (18766, 2), (18767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum148 (mem093 Elkies28.K28Q003.datum148 hm0) ⟨18765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum149 (mem093 Elkies28.K28Q003.datum149 hm1) ⟨18766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum150 (mem093 Elkies28.K28Q003.datum150 hm2) ⟨18767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136782

namespace Row136783
local instance : Fact (Nat.Prime 209579) := ⟨Elkies28.K28Q003.datum151.prime⟩
noncomputable def split : SplitData 209579 where
  t0 := Elkies28.K28Q003.datum151.translatedRoot
  t1 := Elkies28.K28Q003.datum152.translatedRoot
  t2 := Elkies28.K28Q003.datum153.translatedRoot
  exponent := Elkies28.K28Q003.datum151.exponent
  root0 := Elkies28.K28Q003.datum151.root
  root1 := Elkies28.K28Q003.datum152.root
  root2 := Elkies28.K28Q003.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18768, by decide⟩ ⟨18769, by decide⟩ ⟨18770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136783) = [(18768, 2), (18769, 2), (18770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum151 (mem093 Elkies28.K28Q003.datum151 hm0) ⟨18768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum152 (mem093 Elkies28.K28Q003.datum152 hm1) ⟨18769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum153 (mem093 Elkies28.K28Q003.datum153 hm2) ⟨18770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136783

namespace Row136784
local instance : Fact (Nat.Prime 209669) := ⟨Elkies28.K28Q003.datum156.prime⟩
noncomputable def split : SplitData 209669 where
  t0 := Elkies28.K28Q003.datum156.translatedRoot
  t1 := Elkies28.K28Q003.datum157.translatedRoot
  t2 := Elkies28.K28Q003.datum158.translatedRoot
  exponent := Elkies28.K28Q003.datum156.exponent
  root0 := Elkies28.K28Q003.datum156.root
  root1 := Elkies28.K28Q003.datum157.root
  root2 := Elkies28.K28Q003.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18773, by decide⟩ ⟨18774, by decide⟩ ⟨18775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136784) = [(18773, 2), (18774, 2), (18775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum156 (mem093 Elkies28.K28Q003.datum156 hm0) ⟨18773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum157 (mem093 Elkies28.K28Q003.datum157 hm1) ⟨18774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum158 (mem093 Elkies28.K28Q003.datum158 hm2) ⟨18775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136784

namespace Row136785
local instance : Fact (Nat.Prime 209819) := ⟨Elkies28.K28Q003.datum167.prime⟩
noncomputable def split : SplitData 209819 where
  t0 := Elkies28.K28Q003.datum167.translatedRoot
  t1 := Elkies28.K28Q003.datum168.translatedRoot
  t2 := Elkies28.K28Q003.datum169.translatedRoot
  exponent := Elkies28.K28Q003.datum167.exponent
  root0 := Elkies28.K28Q003.datum167.root
  root1 := Elkies28.K28Q003.datum168.root
  root2 := Elkies28.K28Q003.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18784, by decide⟩ ⟨18785, by decide⟩ ⟨18786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136785) = [(18784, 2), (18785, 2), (18786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum167 (mem093 Elkies28.K28Q003.datum167 hm0) ⟨18784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum168 (mem093 Elkies28.K28Q003.datum168 hm1) ⟨18785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum169 (mem093 Elkies28.K28Q003.datum169 hm2) ⟨18786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136785

namespace Row136786
local instance : Fact (Nat.Prime 209939) := ⟨Elkies28.K28Q003.datum173.prime⟩
noncomputable def split : SplitData 209939 where
  t0 := Elkies28.K28Q003.datum173.translatedRoot
  t1 := Elkies28.K28Q003.datum174.translatedRoot
  t2 := Elkies28.K28Q003.datum175.translatedRoot
  exponent := Elkies28.K28Q003.datum173.exponent
  root0 := Elkies28.K28Q003.datum173.root
  root1 := Elkies28.K28Q003.datum174.root
  root2 := Elkies28.K28Q003.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18790, by decide⟩ ⟨18791, by decide⟩ ⟨18792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136786) = [(18790, 2), (18791, 2), (18792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum173 (mem093 Elkies28.K28Q003.datum173 hm0) ⟨18790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum174 (mem093 Elkies28.K28Q003.datum174 hm1) ⟨18791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum175 (mem093 Elkies28.K28Q003.datum175 hm2) ⟨18792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136786

namespace Row136787
local instance : Fact (Nat.Prime 209977) := ⟨Elkies28.K28Q003.datum177.prime⟩
noncomputable def split : SplitData 209977 where
  t0 := Elkies28.K28Q003.datum177.translatedRoot
  t1 := Elkies28.K28Q003.datum178.translatedRoot
  t2 := Elkies28.K28Q003.datum179.translatedRoot
  exponent := Elkies28.K28Q003.datum177.exponent
  root0 := Elkies28.K28Q003.datum177.root
  root1 := Elkies28.K28Q003.datum178.root
  root2 := Elkies28.K28Q003.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18794, by decide⟩ ⟨18795, by decide⟩ ⟨18796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136787) = [(18794, 2), (18795, 2), (18796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ Elkies28.K28C093.rawData := by simp [Elkies28.K28C093.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum177 (mem093 Elkies28.K28Q003.datum177 hm0) ⟨18794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum178 (mem093 Elkies28.K28Q003.datum178 hm1) ⟨18795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum179 (mem093 Elkies28.K28Q003.datum179 hm2) ⟨18796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136787

namespace Row136788
local instance : Fact (Nat.Prime 210053) := ⟨Elkies28.K28Q003.datum185.prime⟩
noncomputable def split : SplitData 210053 where
  t0 := Elkies28.K28Q003.datum185.translatedRoot
  t1 := Elkies28.K28Q003.datum186.translatedRoot
  t2 := Elkies28.K28Q003.datum187.translatedRoot
  exponent := Elkies28.K28Q003.datum185.exponent
  root0 := Elkies28.K28Q003.datum185.root
  root1 := Elkies28.K28Q003.datum186.root
  root2 := Elkies28.K28Q003.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18802, by decide⟩ ⟨18803, by decide⟩ ⟨18804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136788) = [(18802, 2), (18803, 2), (18804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum185 (mem094 Elkies28.K28Q003.datum185 hm0) ⟨18802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum186 (mem094 Elkies28.K28Q003.datum186 hm1) ⟨18803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum187 (mem094 Elkies28.K28Q003.datum187 hm2) ⟨18804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136788

namespace Row136789
local instance : Fact (Nat.Prime 210127) := ⟨Elkies28.K28Q003.datum193.prime⟩
noncomputable def split : SplitData 210127 where
  t0 := Elkies28.K28Q003.datum193.translatedRoot
  t1 := Elkies28.K28Q003.datum194.translatedRoot
  t2 := Elkies28.K28Q003.datum195.translatedRoot
  exponent := Elkies28.K28Q003.datum193.exponent
  root0 := Elkies28.K28Q003.datum193.root
  root1 := Elkies28.K28Q003.datum194.root
  root2 := Elkies28.K28Q003.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18810, by decide⟩ ⟨18811, by decide⟩ ⟨18812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136789) = [(18810, 2), (18811, 2), (18812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum193 (mem094 Elkies28.K28Q003.datum193 hm0) ⟨18810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum194 (mem094 Elkies28.K28Q003.datum194 hm1) ⟨18811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum195 (mem094 Elkies28.K28Q003.datum195 hm2) ⟨18812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136789

namespace Row136790
local instance : Fact (Nat.Prime 210143) := ⟨Elkies28.K28Q003.datum196.prime⟩
noncomputable def split : SplitData 210143 where
  t0 := Elkies28.K28Q003.datum196.translatedRoot
  t1 := Elkies28.K28Q003.datum197.translatedRoot
  t2 := Elkies28.K28Q003.datum198.translatedRoot
  exponent := Elkies28.K28Q003.datum196.exponent
  root0 := Elkies28.K28Q003.datum196.root
  root1 := Elkies28.K28Q003.datum197.root
  root2 := Elkies28.K28Q003.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18813, by decide⟩ ⟨18814, by decide⟩ ⟨18815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136790) = [(18813, 2), (18814, 2), (18815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum196 (mem094 Elkies28.K28Q003.datum196 hm0) ⟨18813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum197 (mem094 Elkies28.K28Q003.datum197 hm1) ⟨18814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum198 (mem094 Elkies28.K28Q003.datum198 hm2) ⟨18815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136790

namespace Row136791
local instance : Fact (Nat.Prime 210187) := ⟨Elkies28.K28Q003.datum201.prime⟩
noncomputable def split : SplitData 210187 where
  t0 := Elkies28.K28Q003.datum201.translatedRoot
  t1 := Elkies28.K28Q003.datum202.translatedRoot
  t2 := Elkies28.K28Q003.datum203.translatedRoot
  exponent := Elkies28.K28Q003.datum201.exponent
  root0 := Elkies28.K28Q003.datum201.root
  root1 := Elkies28.K28Q003.datum202.root
  root2 := Elkies28.K28Q003.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18818, by decide⟩ ⟨18819, by decide⟩ ⟨18820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136791) = [(18818, 2), (18819, 2), (18820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum201 (mem094 Elkies28.K28Q003.datum201 hm0) ⟨18818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum202 (mem094 Elkies28.K28Q003.datum202 hm1) ⟨18819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum203 (mem094 Elkies28.K28Q003.datum203 hm2) ⟨18820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136791

namespace Row136792
local instance : Fact (Nat.Prime 210229) := ⟨Elkies28.K28Q003.datum205.prime⟩
noncomputable def split : SplitData 210229 where
  t0 := Elkies28.K28Q003.datum205.translatedRoot
  t1 := Elkies28.K28Q003.datum206.translatedRoot
  t2 := Elkies28.K28Q003.datum207.translatedRoot
  exponent := Elkies28.K28Q003.datum205.exponent
  root0 := Elkies28.K28Q003.datum205.root
  root1 := Elkies28.K28Q003.datum206.root
  root2 := Elkies28.K28Q003.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18822, by decide⟩ ⟨18823, by decide⟩ ⟨18824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136792) = [(18822, 2), (18823, 2), (18824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum205 (mem094 Elkies28.K28Q003.datum205 hm0) ⟨18822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum206 (mem094 Elkies28.K28Q003.datum206 hm1) ⟨18823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum207 (mem094 Elkies28.K28Q003.datum207 hm2) ⟨18824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136792

namespace Row136793
local instance : Fact (Nat.Prime 210467) := ⟨Elkies28.K28Q003.datum222.prime⟩
noncomputable def split : SplitData 210467 where
  t0 := Elkies28.K28Q003.datum222.translatedRoot
  t1 := Elkies28.K28Q003.datum223.translatedRoot
  t2 := Elkies28.K28Q003.datum224.translatedRoot
  exponent := Elkies28.K28Q003.datum222.exponent
  root0 := Elkies28.K28Q003.datum222.root
  root1 := Elkies28.K28Q003.datum223.root
  root2 := Elkies28.K28Q003.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18839, by decide⟩ ⟨18840, by decide⟩ ⟨18841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136793) = [(18839, 2), (18840, 2), (18841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum222 (mem094 Elkies28.K28Q003.datum222 hm0) ⟨18839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum223 (mem094 Elkies28.K28Q003.datum223 hm1) ⟨18840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum224 (mem094 Elkies28.K28Q003.datum224 hm2) ⟨18841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136793

namespace Row136794
local instance : Fact (Nat.Prime 210533) := ⟨Elkies28.K28Q003.datum228.prime⟩
noncomputable def split : SplitData 210533 where
  t0 := Elkies28.K28Q003.datum228.translatedRoot
  t1 := Elkies28.K28Q003.datum229.translatedRoot
  t2 := Elkies28.K28Q003.datum230.translatedRoot
  exponent := Elkies28.K28Q003.datum228.exponent
  root0 := Elkies28.K28Q003.datum228.root
  root1 := Elkies28.K28Q003.datum229.root
  root2 := Elkies28.K28Q003.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18845, by decide⟩ ⟨18846, by decide⟩ ⟨18847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136794) = [(18845, 2), (18846, 2), (18847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum228 (mem094 Elkies28.K28Q003.datum228 hm0) ⟨18845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum229 (mem094 Elkies28.K28Q003.datum229 hm1) ⟨18846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum230 (mem094 Elkies28.K28Q003.datum230 hm2) ⟨18847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136794

namespace Row136795
local instance : Fact (Nat.Prime 210709) := ⟨Elkies28.K28Q003.datum236.prime⟩
noncomputable def split : SplitData 210709 where
  t0 := Elkies28.K28Q003.datum236.translatedRoot
  t1 := Elkies28.K28Q003.datum237.translatedRoot
  t2 := Elkies28.K28Q003.datum238.translatedRoot
  exponent := Elkies28.K28Q003.datum236.exponent
  root0 := Elkies28.K28Q003.datum236.root
  root1 := Elkies28.K28Q003.datum237.root
  root2 := Elkies28.K28Q003.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18853, by decide⟩ ⟨18854, by decide⟩ ⟨18855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136795) = [(18853, 2), (18854, 2), (18855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum236 (mem094 Elkies28.K28Q003.datum236 hm0) ⟨18853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum237 (mem094 Elkies28.K28Q003.datum237 hm1) ⟨18854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum238 (mem094 Elkies28.K28Q003.datum238 hm2) ⟨18855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136795

namespace Row136796
local instance : Fact (Nat.Prime 210719) := ⟨Elkies28.K28Q003.datum239.prime⟩
noncomputable def split : SplitData 210719 where
  t0 := Elkies28.K28Q003.datum239.translatedRoot
  t1 := Elkies28.K28Q003.datum240.translatedRoot
  t2 := Elkies28.K28Q003.datum241.translatedRoot
  exponent := Elkies28.K28Q003.datum239.exponent
  root0 := Elkies28.K28Q003.datum239.root
  root1 := Elkies28.K28Q003.datum240.root
  root2 := Elkies28.K28Q003.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18856, by decide⟩ ⟨18857, by decide⟩ ⟨18858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136796) = [(18856, 2), (18857, 2), (18858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum239 (mem094 Elkies28.K28Q003.datum239 hm0) ⟨18856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum240 (mem094 Elkies28.K28Q003.datum240 hm1) ⟨18857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum241 (mem094 Elkies28.K28Q003.datum241 hm2) ⟨18858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136796

namespace Row136797
local instance : Fact (Nat.Prime 210761) := ⟨Elkies28.K28Q003.datum243.prime⟩
noncomputable def split : SplitData 210761 where
  t0 := Elkies28.K28Q003.datum243.translatedRoot
  t1 := Elkies28.K28Q003.datum244.translatedRoot
  t2 := Elkies28.K28Q003.datum245.translatedRoot
  exponent := Elkies28.K28Q003.datum243.exponent
  root0 := Elkies28.K28Q003.datum243.root
  root1 := Elkies28.K28Q003.datum244.root
  root2 := Elkies28.K28Q003.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18860, by decide⟩ ⟨18861, by decide⟩ ⟨18862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136797) = [(18860, 2), (18861, 2), (18862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum243 (mem094 Elkies28.K28Q003.datum243 hm0) ⟨18860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum244 (mem094 Elkies28.K28Q003.datum244 hm1) ⟨18861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum245 (mem094 Elkies28.K28Q003.datum245 hm2) ⟨18862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136797

namespace Row136798
local instance : Fact (Nat.Prime 210773) := ⟨Elkies28.K28Q003.datum246.prime⟩
noncomputable def split : SplitData 210773 where
  t0 := Elkies28.K28Q003.datum246.translatedRoot
  t1 := Elkies28.K28Q003.datum247.translatedRoot
  t2 := Elkies28.K28Q003.datum248.translatedRoot
  exponent := Elkies28.K28Q003.datum246.exponent
  root0 := Elkies28.K28Q003.datum246.root
  root1 := Elkies28.K28Q003.datum247.root
  root2 := Elkies28.K28Q003.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18863, by decide⟩ ⟨18864, by decide⟩ ⟨18865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136798) = [(18863, 2), (18864, 2), (18865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum246 (mem094 Elkies28.K28Q003.datum246 hm0) ⟨18863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum247 (mem094 Elkies28.K28Q003.datum247 hm1) ⟨18864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum248 (mem094 Elkies28.K28Q003.datum248 hm2) ⟨18865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136798

namespace Row136799
local instance : Fact (Nat.Prime 210857) := ⟨Elkies28.K28Q003.datum251.prime⟩
noncomputable def split : SplitData 210857 where
  t0 := Elkies28.K28Q003.datum251.translatedRoot
  t1 := Elkies28.K28Q003.datum252.translatedRoot
  t2 := Elkies28.K28Q003.datum253.translatedRoot
  exponent := Elkies28.K28Q003.datum251.exponent
  root0 := Elkies28.K28Q003.datum251.root
  root1 := Elkies28.K28Q003.datum252.root
  root2 := Elkies28.K28Q003.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18868, by decide⟩ ⟨18869, by decide⟩ ⟨18870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136799) = [(18868, 2), (18869, 2), (18870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum251 (mem094 Elkies28.K28Q003.datum251 hm0) ⟨18868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum252 (mem094 Elkies28.K28Q003.datum252 hm1) ⟨18869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum253 (mem094 Elkies28.K28Q003.datum253 hm2) ⟨18870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136799

namespace Row136800
local instance : Fact (Nat.Prime 210907) := ⟨Elkies28.K28Q003.datum256.prime⟩
noncomputable def split : SplitData 210907 where
  t0 := Elkies28.K28Q003.datum256.translatedRoot
  t1 := Elkies28.K28Q003.datum257.translatedRoot
  t2 := Elkies28.K28Q003.datum258.translatedRoot
  exponent := Elkies28.K28Q003.datum256.exponent
  root0 := Elkies28.K28Q003.datum256.root
  root1 := Elkies28.K28Q003.datum257.root
  root2 := Elkies28.K28Q003.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18873, by decide⟩ ⟨18874, by decide⟩ ⟨18875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136800) = [(18873, 2), (18874, 2), (18875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum256 (mem094 Elkies28.K28Q003.datum256 hm0) ⟨18873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum257 (mem094 Elkies28.K28Q003.datum257 hm1) ⟨18874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum258 (mem094 Elkies28.K28Q003.datum258 hm2) ⟨18875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136800

namespace Row136801
local instance : Fact (Nat.Prime 210913) := ⟨Elkies28.K28Q003.datum259.prime⟩
noncomputable def split : SplitData 210913 where
  t0 := Elkies28.K28Q003.datum259.translatedRoot
  t1 := Elkies28.K28Q003.datum260.translatedRoot
  t2 := Elkies28.K28Q003.datum261.translatedRoot
  exponent := Elkies28.K28Q003.datum259.exponent
  root0 := Elkies28.K28Q003.datum259.root
  root1 := Elkies28.K28Q003.datum260.root
  root2 := Elkies28.K28Q003.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18876, by decide⟩ ⟨18877, by decide⟩ ⟨18878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136801) = [(18876, 2), (18877, 2), (18878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum259 (mem094 Elkies28.K28Q003.datum259 hm0) ⟨18876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum260 (mem094 Elkies28.K28Q003.datum260 hm1) ⟨18877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum261 (mem094 Elkies28.K28Q003.datum261 hm2) ⟨18878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136801

namespace Row136802
local instance : Fact (Nat.Prime 210943) := ⟨Elkies28.K28Q003.datum263.prime⟩
noncomputable def split : SplitData 210943 where
  t0 := Elkies28.K28Q003.datum263.translatedRoot
  t1 := Elkies28.K28Q003.datum264.translatedRoot
  t2 := Elkies28.K28Q003.datum265.translatedRoot
  exponent := Elkies28.K28Q003.datum263.exponent
  root0 := Elkies28.K28Q003.datum263.root
  root1 := Elkies28.K28Q003.datum264.root
  root2 := Elkies28.K28Q003.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18880, by decide⟩ ⟨18881, by decide⟩ ⟨18882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136802) = [(18880, 2), (18881, 2), (18882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum263 (mem094 Elkies28.K28Q003.datum263 hm0) ⟨18880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum264 (mem094 Elkies28.K28Q003.datum264 hm1) ⟨18881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum265 (mem094 Elkies28.K28Q003.datum265 hm2) ⟨18882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136802

namespace Row136803
local instance : Fact (Nat.Prime 211007) := ⟨Elkies28.K28Q003.datum266.prime⟩
noncomputable def split : SplitData 211007 where
  t0 := Elkies28.K28Q003.datum266.translatedRoot
  t1 := Elkies28.K28Q003.datum267.translatedRoot
  t2 := Elkies28.K28Q003.datum268.translatedRoot
  exponent := Elkies28.K28Q003.datum266.exponent
  root0 := Elkies28.K28Q003.datum266.root
  root1 := Elkies28.K28Q003.datum267.root
  root2 := Elkies28.K28Q003.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18883, by decide⟩ ⟨18884, by decide⟩ ⟨18885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136803) = [(18883, 2), (18884, 2), (18885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum266 (mem094 Elkies28.K28Q003.datum266 hm0) ⟨18883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum267 (mem094 Elkies28.K28Q003.datum267 hm1) ⟨18884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum268 (mem094 Elkies28.K28Q003.datum268 hm2) ⟨18885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136803

namespace Row136804
local instance : Fact (Nat.Prime 211151) := ⟨Elkies28.K28Q003.datum274.prime⟩
noncomputable def split : SplitData 211151 where
  t0 := Elkies28.K28Q003.datum274.translatedRoot
  t1 := Elkies28.K28Q003.datum275.translatedRoot
  t2 := Elkies28.K28Q003.datum276.translatedRoot
  exponent := Elkies28.K28Q003.datum274.exponent
  root0 := Elkies28.K28Q003.datum274.root
  root1 := Elkies28.K28Q003.datum275.root
  root2 := Elkies28.K28Q003.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18891, by decide⟩ ⟨18892, by decide⟩ ⟨18893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136804) = [(18891, 2), (18892, 2), (18893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum274 (mem094 Elkies28.K28Q003.datum274 hm0) ⟨18891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum275 (mem094 Elkies28.K28Q003.datum275 hm1) ⟨18892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum276 (mem094 Elkies28.K28Q003.datum276 hm2) ⟨18893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136804

namespace Row136805
local instance : Fact (Nat.Prime 211241) := ⟨Elkies28.K28Q003.datum284.prime⟩
noncomputable def split : SplitData 211241 where
  t0 := Elkies28.K28Q003.datum284.translatedRoot
  t1 := Elkies28.K28Q003.datum285.translatedRoot
  t2 := Elkies28.K28Q003.datum286.translatedRoot
  exponent := Elkies28.K28Q003.datum284.exponent
  root0 := Elkies28.K28Q003.datum284.root
  root1 := Elkies28.K28Q003.datum285.root
  root2 := Elkies28.K28Q003.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18901, by decide⟩ ⟨18902, by decide⟩ ⟨18903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136805) = [(18901, 2), (18902, 2), (18903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum284 (mem094 Elkies28.K28Q003.datum284 hm0) ⟨18901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum285 (mem094 Elkies28.K28Q003.datum285 hm1) ⟨18902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum286 (mem094 Elkies28.K28Q003.datum286 hm2) ⟨18903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136805

namespace Row136806
local instance : Fact (Nat.Prime 211283) := ⟨Elkies28.K28Q003.datum289.prime⟩
noncomputable def split : SplitData 211283 where
  t0 := Elkies28.K28Q003.datum289.translatedRoot
  t1 := Elkies28.K28Q003.datum290.translatedRoot
  t2 := Elkies28.K28Q003.datum291.translatedRoot
  exponent := Elkies28.K28Q003.datum289.exponent
  root0 := Elkies28.K28Q003.datum289.root
  root1 := Elkies28.K28Q003.datum290.root
  root2 := Elkies28.K28Q003.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18906, by decide⟩ ⟨18907, by decide⟩ ⟨18908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136806) = [(18906, 2), (18907, 2), (18908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum289 (mem094 Elkies28.K28Q003.datum289 hm0) ⟨18906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum290 (mem094 Elkies28.K28Q003.datum290 hm1) ⟨18907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum291 (mem094 Elkies28.K28Q003.datum291 hm2) ⟨18908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136806

namespace Row136807
local instance : Fact (Nat.Prime 211333) := ⟨Elkies28.K28Q003.datum295.prime⟩
noncomputable def split : SplitData 211333 where
  t0 := Elkies28.K28Q003.datum295.translatedRoot
  t1 := Elkies28.K28Q003.datum296.translatedRoot
  t2 := Elkies28.K28Q003.datum297.translatedRoot
  exponent := Elkies28.K28Q003.datum295.exponent
  root0 := Elkies28.K28Q003.datum295.root
  root1 := Elkies28.K28Q003.datum296.root
  root2 := Elkies28.K28Q003.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18912, by decide⟩ ⟨18913, by decide⟩ ⟨18914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136807) = [(18912, 2), (18913, 2), (18914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum295 (mem094 Elkies28.K28Q003.datum295 hm0) ⟨18912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum296 (mem094 Elkies28.K28Q003.datum296 hm1) ⟨18913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum297 (mem094 Elkies28.K28Q003.datum297 hm2) ⟨18914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136807

namespace Row136808
local instance : Fact (Nat.Prime 211433) := ⟨Elkies28.K28Q003.datum301.prime⟩
noncomputable def split : SplitData 211433 where
  t0 := Elkies28.K28Q003.datum301.translatedRoot
  t1 := Elkies28.K28Q003.datum302.translatedRoot
  t2 := Elkies28.K28Q003.datum303.translatedRoot
  exponent := Elkies28.K28Q003.datum301.exponent
  root0 := Elkies28.K28Q003.datum301.root
  root1 := Elkies28.K28Q003.datum302.root
  root2 := Elkies28.K28Q003.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18918, by decide⟩ ⟨18919, by decide⟩ ⟨18920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136808) = [(18918, 2), (18919, 2), (18920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum301 (mem094 Elkies28.K28Q003.datum301 hm0) ⟨18918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum302 (mem094 Elkies28.K28Q003.datum302 hm1) ⟨18919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum303 (mem094 Elkies28.K28Q003.datum303 hm2) ⟨18920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136808

namespace Row136809
local instance : Fact (Nat.Prime 211501) := ⟨Elkies28.K28Q003.datum306.prime⟩
noncomputable def split : SplitData 211501 where
  t0 := Elkies28.K28Q003.datum306.translatedRoot
  t1 := Elkies28.K28Q003.datum307.translatedRoot
  t2 := Elkies28.K28Q003.datum308.translatedRoot
  exponent := Elkies28.K28Q003.datum306.exponent
  root0 := Elkies28.K28Q003.datum306.root
  root1 := Elkies28.K28Q003.datum307.root
  root2 := Elkies28.K28Q003.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18923, by decide⟩ ⟨18924, by decide⟩ ⟨18925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136809) = [(18923, 2), (18924, 2), (18925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum306 (mem094 Elkies28.K28Q003.datum306 hm0) ⟨18923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum307 (mem094 Elkies28.K28Q003.datum307 hm1) ⟨18924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum308 (mem094 Elkies28.K28Q003.datum308 hm2) ⟨18925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136809

namespace Row136810
local instance : Fact (Nat.Prime 211559) := ⟨Elkies28.K28Q003.datum310.prime⟩
noncomputable def split : SplitData 211559 where
  t0 := Elkies28.K28Q003.datum310.translatedRoot
  t1 := Elkies28.K28Q003.datum311.translatedRoot
  t2 := Elkies28.K28Q003.datum312.translatedRoot
  exponent := Elkies28.K28Q003.datum310.exponent
  root0 := Elkies28.K28Q003.datum310.root
  root1 := Elkies28.K28Q003.datum311.root
  root2 := Elkies28.K28Q003.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18927, by decide⟩ ⟨18928, by decide⟩ ⟨18929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136810) = [(18927, 2), (18928, 2), (18929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum310 (mem094 Elkies28.K28Q003.datum310 hm0) ⟨18927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum311 (mem094 Elkies28.K28Q003.datum311 hm1) ⟨18928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum312 (mem094 Elkies28.K28Q003.datum312 hm2) ⟨18929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136810

namespace Row136811
local instance : Fact (Nat.Prime 211639) := ⟨Elkies28.K28Q003.datum314.prime⟩
noncomputable def split : SplitData 211639 where
  t0 := Elkies28.K28Q003.datum314.translatedRoot
  t1 := Elkies28.K28Q003.datum315.translatedRoot
  t2 := Elkies28.K28Q003.datum316.translatedRoot
  exponent := Elkies28.K28Q003.datum314.exponent
  root0 := Elkies28.K28Q003.datum314.root
  root1 := Elkies28.K28Q003.datum315.root
  root2 := Elkies28.K28Q003.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18931, by decide⟩ ⟨18932, by decide⟩ ⟨18933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136811) = [(18931, 2), (18932, 2), (18933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum314 (mem094 Elkies28.K28Q003.datum314 hm0) ⟨18931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum315 (mem094 Elkies28.K28Q003.datum315 hm1) ⟨18932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum316 (mem094 Elkies28.K28Q003.datum316 hm2) ⟨18933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136811

namespace Row136812
local instance : Fact (Nat.Prime 211777) := ⟨Elkies28.K28Q003.datum327.prime⟩
noncomputable def split : SplitData 211777 where
  t0 := Elkies28.K28Q003.datum327.translatedRoot
  t1 := Elkies28.K28Q003.datum328.translatedRoot
  t2 := Elkies28.K28Q003.datum329.translatedRoot
  exponent := Elkies28.K28Q003.datum327.exponent
  root0 := Elkies28.K28Q003.datum327.root
  root1 := Elkies28.K28Q003.datum328.root
  root2 := Elkies28.K28Q003.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18944, by decide⟩ ⟨18945, by decide⟩ ⟨18946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136812) = [(18944, 2), (18945, 2), (18946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum327 (mem094 Elkies28.K28Q003.datum327 hm0) ⟨18944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum328 (mem094 Elkies28.K28Q003.datum328 hm1) ⟨18945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum329 (mem094 Elkies28.K28Q003.datum329 hm2) ⟨18946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136812

namespace Row136813
local instance : Fact (Nat.Prime 211867) := ⟨Elkies28.K28Q003.datum334.prime⟩
noncomputable def split : SplitData 211867 where
  t0 := Elkies28.K28Q003.datum334.translatedRoot
  t1 := Elkies28.K28Q003.datum335.translatedRoot
  t2 := Elkies28.K28Q003.datum336.translatedRoot
  exponent := Elkies28.K28Q003.datum334.exponent
  root0 := Elkies28.K28Q003.datum334.root
  root1 := Elkies28.K28Q003.datum335.root
  root2 := Elkies28.K28Q003.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18951, by decide⟩ ⟨18952, by decide⟩ ⟨18953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136813) = [(18951, 2), (18952, 2), (18953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum334 (mem094 Elkies28.K28Q003.datum334 hm0) ⟨18951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum335 (mem094 Elkies28.K28Q003.datum335 hm1) ⟨18952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum336 (mem094 Elkies28.K28Q003.datum336 hm2) ⟨18953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136813

namespace Row136814
local instance : Fact (Nat.Prime 211979) := ⟨Elkies28.K28Q003.datum343.prime⟩
noncomputable def split : SplitData 211979 where
  t0 := Elkies28.K28Q003.datum343.translatedRoot
  t1 := Elkies28.K28Q003.datum344.translatedRoot
  t2 := Elkies28.K28Q003.datum345.translatedRoot
  exponent := Elkies28.K28Q003.datum343.exponent
  root0 := Elkies28.K28Q003.datum343.root
  root1 := Elkies28.K28Q003.datum344.root
  root2 := Elkies28.K28Q003.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18960, by decide⟩ ⟨18961, by decide⟩ ⟨18962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136814) = [(18960, 2), (18961, 2), (18962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum343 (mem094 Elkies28.K28Q003.datum343 hm0) ⟨18960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum344 (mem094 Elkies28.K28Q003.datum344 hm1) ⟨18961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum345 (mem094 Elkies28.K28Q003.datum345 hm2) ⟨18962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136814

namespace Row136815
local instance : Fact (Nat.Prime 212039) := ⟨Elkies28.K28Q003.datum348.prime⟩
noncomputable def split : SplitData 212039 where
  t0 := Elkies28.K28Q003.datum348.translatedRoot
  t1 := Elkies28.K28Q003.datum349.translatedRoot
  t2 := Elkies28.K28Q003.datum350.translatedRoot
  exponent := Elkies28.K28Q003.datum348.exponent
  root0 := Elkies28.K28Q003.datum348.root
  root1 := Elkies28.K28Q003.datum349.root
  root2 := Elkies28.K28Q003.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18965, by decide⟩ ⟨18966, by decide⟩ ⟨18967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136815) = [(18965, 2), (18966, 2), (18967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum348 (mem094 Elkies28.K28Q003.datum348 hm0) ⟨18965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum349 (mem094 Elkies28.K28Q003.datum349 hm1) ⟨18966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum350 (mem094 Elkies28.K28Q003.datum350 hm2) ⟨18967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136815

namespace Row136816
local instance : Fact (Nat.Prime 212117) := ⟨Elkies28.K28Q003.datum354.prime⟩
noncomputable def split : SplitData 212117 where
  t0 := Elkies28.K28Q003.datum354.translatedRoot
  t1 := Elkies28.K28Q003.datum355.translatedRoot
  t2 := Elkies28.K28Q003.datum356.translatedRoot
  exponent := Elkies28.K28Q003.datum354.exponent
  root0 := Elkies28.K28Q003.datum354.root
  root1 := Elkies28.K28Q003.datum355.root
  root2 := Elkies28.K28Q003.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18971, by decide⟩ ⟨18972, by decide⟩ ⟨18973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136816) = [(18971, 2), (18972, 2), (18973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum354 (mem094 Elkies28.K28Q003.datum354 hm0) ⟨18971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum355 (mem094 Elkies28.K28Q003.datum355 hm1) ⟨18972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum356 (mem094 Elkies28.K28Q003.datum356 hm2) ⟨18973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136816

namespace Row136817
local instance : Fact (Nat.Prime 212183) := ⟨Elkies28.K28Q003.datum360.prime⟩
noncomputable def split : SplitData 212183 where
  t0 := Elkies28.K28Q003.datum360.translatedRoot
  t1 := Elkies28.K28Q003.datum361.translatedRoot
  t2 := Elkies28.K28Q003.datum362.translatedRoot
  exponent := Elkies28.K28Q003.datum360.exponent
  root0 := Elkies28.K28Q003.datum360.root
  root1 := Elkies28.K28Q003.datum361.root
  root2 := Elkies28.K28Q003.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18977, by decide⟩ ⟨18978, by decide⟩ ⟨18979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136817) = [(18977, 2), (18978, 2), (18979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum360 (mem094 Elkies28.K28Q003.datum360 hm0) ⟨18977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum361 (mem094 Elkies28.K28Q003.datum361 hm1) ⟨18978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum362 (mem094 Elkies28.K28Q003.datum362 hm2) ⟨18979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136817

namespace Row136818
local instance : Fact (Nat.Prime 212207) := ⟨Elkies28.K28Q003.datum363.prime⟩
noncomputable def split : SplitData 212207 where
  t0 := Elkies28.K28Q003.datum363.translatedRoot
  t1 := Elkies28.K28Q003.datum364.translatedRoot
  t2 := Elkies28.K28Q003.datum365.translatedRoot
  exponent := Elkies28.K28Q003.datum363.exponent
  root0 := Elkies28.K28Q003.datum363.root
  root1 := Elkies28.K28Q003.datum364.root
  root2 := Elkies28.K28Q003.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18980, by decide⟩ ⟨18981, by decide⟩ ⟨18982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136818) = [(18980, 2), (18981, 2), (18982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum363 (mem094 Elkies28.K28Q003.datum363 hm0) ⟨18980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum364 (mem094 Elkies28.K28Q003.datum364 hm1) ⟨18981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum365 (mem094 Elkies28.K28Q003.datum365 hm2) ⟨18982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136818

namespace Row136819
local instance : Fact (Nat.Prime 212227) := ⟨Elkies28.K28Q003.datum367.prime⟩
noncomputable def split : SplitData 212227 where
  t0 := Elkies28.K28Q003.datum367.translatedRoot
  t1 := Elkies28.K28Q003.datum368.translatedRoot
  t2 := Elkies28.K28Q003.datum369.translatedRoot
  exponent := Elkies28.K28Q003.datum367.exponent
  root0 := Elkies28.K28Q003.datum367.root
  root1 := Elkies28.K28Q003.datum368.root
  root2 := Elkies28.K28Q003.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18984, by decide⟩ ⟨18985, by decide⟩ ⟨18986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136819) = [(18984, 2), (18985, 2), (18986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum367 (mem094 Elkies28.K28Q003.datum367 hm0) ⟨18984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum368 (mem094 Elkies28.K28Q003.datum368 hm1) ⟨18985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum369 (mem094 Elkies28.K28Q003.datum369 hm2) ⟨18986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136819

namespace Row136820
local instance : Fact (Nat.Prime 212383) := ⟨Elkies28.K28Q003.datum374.prime⟩
noncomputable def split : SplitData 212383 where
  t0 := Elkies28.K28Q003.datum374.translatedRoot
  t1 := Elkies28.K28Q003.datum375.translatedRoot
  t2 := Elkies28.K28Q003.datum376.translatedRoot
  exponent := Elkies28.K28Q003.datum374.exponent
  root0 := Elkies28.K28Q003.datum374.root
  root1 := Elkies28.K28Q003.datum375.root
  root2 := Elkies28.K28Q003.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18991, by decide⟩ ⟨18992, by decide⟩ ⟨18993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136820) = [(18991, 2), (18992, 2), (18993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum374 (mem094 Elkies28.K28Q003.datum374 hm0) ⟨18991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum375 (mem094 Elkies28.K28Q003.datum375 hm1) ⟨18992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum376 (mem094 Elkies28.K28Q003.datum376 hm2) ⟨18993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136820

namespace Row136821
local instance : Fact (Nat.Prime 212423) := ⟨Elkies28.K28Q003.datum379.prime⟩
noncomputable def split : SplitData 212423 where
  t0 := Elkies28.K28Q003.datum379.translatedRoot
  t1 := Elkies28.K28Q003.datum380.translatedRoot
  t2 := Elkies28.K28Q003.datum381.translatedRoot
  exponent := Elkies28.K28Q003.datum379.exponent
  root0 := Elkies28.K28Q003.datum379.root
  root1 := Elkies28.K28Q003.datum380.root
  root2 := Elkies28.K28Q003.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18996, by decide⟩ ⟨18997, by decide⟩ ⟨18998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136821) = [(18996, 2), (18997, 2), (18998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ Elkies28.K28C094.rawData := by simp [Elkies28.K28C094.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum379 (mem094 Elkies28.K28Q003.datum379 hm0) ⟨18996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum380 (mem094 Elkies28.K28Q003.datum380 hm1) ⟨18997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum381 (mem094 Elkies28.K28Q003.datum381 hm2) ⟨18998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136821

namespace Row136822
local instance : Fact (Nat.Prime 212507) := ⟨Elkies28.K28Q003.datum385.prime⟩
noncomputable def split : SplitData 212507 where
  t0 := Elkies28.K28Q003.datum385.translatedRoot
  t1 := Elkies28.K28Q003.datum386.translatedRoot
  t2 := Elkies28.K28Q003.datum387.translatedRoot
  exponent := Elkies28.K28Q003.datum385.exponent
  root0 := Elkies28.K28Q003.datum385.root
  root1 := Elkies28.K28Q003.datum386.root
  root2 := Elkies28.K28Q003.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19002, by decide⟩ ⟨19003, by decide⟩ ⟨19004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136822) = [(19002, 2), (19003, 2), (19004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum385 (mem095 Elkies28.K28Q003.datum385 hm0) ⟨19002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum386 (mem095 Elkies28.K28Q003.datum386 hm1) ⟨19003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum387 (mem095 Elkies28.K28Q003.datum387 hm2) ⟨19004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136822

namespace Row136823
local instance : Fact (Nat.Prime 212561) := ⟨Elkies28.K28Q003.datum389.prime⟩
noncomputable def split : SplitData 212561 where
  t0 := Elkies28.K28Q003.datum389.translatedRoot
  t1 := Elkies28.K28Q003.datum390.translatedRoot
  t2 := Elkies28.K28Q003.datum391.translatedRoot
  exponent := Elkies28.K28Q003.datum389.exponent
  root0 := Elkies28.K28Q003.datum389.root
  root1 := Elkies28.K28Q003.datum390.root
  root2 := Elkies28.K28Q003.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19006, by decide⟩ ⟨19007, by decide⟩ ⟨19008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136823) = [(19006, 2), (19007, 2), (19008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum389 (mem095 Elkies28.K28Q003.datum389 hm0) ⟨19006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum390 (mem095 Elkies28.K28Q003.datum390 hm1) ⟨19007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum391 (mem095 Elkies28.K28Q003.datum391 hm2) ⟨19008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136823

namespace Row136824
local instance : Fact (Nat.Prime 212587) := ⟨Elkies28.K28Q003.datum392.prime⟩
noncomputable def split : SplitData 212587 where
  t0 := Elkies28.K28Q003.datum392.translatedRoot
  t1 := Elkies28.K28Q003.datum393.translatedRoot
  t2 := Elkies28.K28Q003.datum394.translatedRoot
  exponent := Elkies28.K28Q003.datum392.exponent
  root0 := Elkies28.K28Q003.datum392.root
  root1 := Elkies28.K28Q003.datum393.root
  root2 := Elkies28.K28Q003.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19009, by decide⟩ ⟨19010, by decide⟩ ⟨19011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136824) = [(19009, 2), (19010, 2), (19011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q003.datum392 (mem095 Elkies28.K28Q003.datum392 hm0) ⟨19009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum393 (mem095 Elkies28.K28Q003.datum393 hm1) ⟨19010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q003.datum394 (mem095 Elkies28.K28Q003.datum394 hm2) ⟨19011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136824

namespace Row136825
local instance : Fact (Nat.Prime 212671) := ⟨Elkies28.K28Q004.datum000.prime⟩
noncomputable def split : SplitData 212671 where
  t0 := Elkies28.K28Q004.datum000.translatedRoot
  t1 := Elkies28.K28Q004.datum001.translatedRoot
  t2 := Elkies28.K28Q004.datum002.translatedRoot
  exponent := Elkies28.K28Q004.datum000.exponent
  root0 := Elkies28.K28Q004.datum000.root
  root1 := Elkies28.K28Q004.datum001.root
  root2 := Elkies28.K28Q004.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19017, by decide⟩ ⟨19018, by decide⟩ ⟨19019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136825) = [(19017, 2), (19018, 2), (19019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum000 (mem095 Elkies28.K28Q004.datum000 hm0) ⟨19017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum001 (mem095 Elkies28.K28Q004.datum001 hm1) ⟨19018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum002 (mem095 Elkies28.K28Q004.datum002 hm2) ⟨19019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136825

namespace Row136826
local instance : Fact (Nat.Prime 212677) := ⟨Elkies28.K28Q004.datum003.prime⟩
noncomputable def split : SplitData 212677 where
  t0 := Elkies28.K28Q004.datum003.translatedRoot
  t1 := Elkies28.K28Q004.datum004.translatedRoot
  t2 := Elkies28.K28Q004.datum005.translatedRoot
  exponent := Elkies28.K28Q004.datum003.exponent
  root0 := Elkies28.K28Q004.datum003.root
  root1 := Elkies28.K28Q004.datum004.root
  root2 := Elkies28.K28Q004.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19020, by decide⟩ ⟨19021, by decide⟩ ⟨19022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136826) = [(19020, 2), (19021, 2), (19022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum003 (mem095 Elkies28.K28Q004.datum003 hm0) ⟨19020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum004 (mem095 Elkies28.K28Q004.datum004 hm1) ⟨19021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum005 (mem095 Elkies28.K28Q004.datum005 hm2) ⟨19022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136826

namespace Row136827
local instance : Fact (Nat.Prime 212881) := ⟨Elkies28.K28Q004.datum013.prime⟩
noncomputable def split : SplitData 212881 where
  t0 := Elkies28.K28Q004.datum013.translatedRoot
  t1 := Elkies28.K28Q004.datum014.translatedRoot
  t2 := Elkies28.K28Q004.datum015.translatedRoot
  exponent := Elkies28.K28Q004.datum013.exponent
  root0 := Elkies28.K28Q004.datum013.root
  root1 := Elkies28.K28Q004.datum014.root
  root2 := Elkies28.K28Q004.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19030, by decide⟩ ⟨19031, by decide⟩ ⟨19032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136827) = [(19030, 2), (19031, 2), (19032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum013 (mem095 Elkies28.K28Q004.datum013 hm0) ⟨19030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum014 (mem095 Elkies28.K28Q004.datum014 hm1) ⟨19031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum015 (mem095 Elkies28.K28Q004.datum015 hm2) ⟨19032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136827

namespace Row136828
local instance : Fact (Nat.Prime 213043) := ⟨Elkies28.K28Q004.datum021.prime⟩
noncomputable def split : SplitData 213043 where
  t0 := Elkies28.K28Q004.datum021.translatedRoot
  t1 := Elkies28.K28Q004.datum022.translatedRoot
  t2 := Elkies28.K28Q004.datum023.translatedRoot
  exponent := Elkies28.K28Q004.datum021.exponent
  root0 := Elkies28.K28Q004.datum021.root
  root1 := Elkies28.K28Q004.datum022.root
  root2 := Elkies28.K28Q004.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19038, by decide⟩ ⟨19039, by decide⟩ ⟨19040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136828) = [(19038, 2), (19039, 2), (19040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum021 (mem095 Elkies28.K28Q004.datum021 hm0) ⟨19038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum022 (mem095 Elkies28.K28Q004.datum022 hm1) ⟨19039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum023 (mem095 Elkies28.K28Q004.datum023 hm2) ⟨19040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136828

namespace Row136829
local instance : Fact (Nat.Prime 213067) := ⟨Elkies28.K28Q004.datum024.prime⟩
noncomputable def split : SplitData 213067 where
  t0 := Elkies28.K28Q004.datum024.translatedRoot
  t1 := Elkies28.K28Q004.datum025.translatedRoot
  t2 := Elkies28.K28Q004.datum026.translatedRoot
  exponent := Elkies28.K28Q004.datum024.exponent
  root0 := Elkies28.K28Q004.datum024.root
  root1 := Elkies28.K28Q004.datum025.root
  root2 := Elkies28.K28Q004.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19041, by decide⟩ ⟨19042, by decide⟩ ⟨19043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136829) = [(19041, 2), (19042, 2), (19043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum024 (mem095 Elkies28.K28Q004.datum024 hm0) ⟨19041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum025 (mem095 Elkies28.K28Q004.datum025 hm1) ⟨19042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum026 (mem095 Elkies28.K28Q004.datum026 hm2) ⟨19043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136829

namespace Row136830
local instance : Fact (Nat.Prime 213253) := ⟨Elkies28.K28Q004.datum039.prime⟩
noncomputable def split : SplitData 213253 where
  t0 := Elkies28.K28Q004.datum039.translatedRoot
  t1 := Elkies28.K28Q004.datum040.translatedRoot
  t2 := Elkies28.K28Q004.datum041.translatedRoot
  exponent := Elkies28.K28Q004.datum039.exponent
  root0 := Elkies28.K28Q004.datum039.root
  root1 := Elkies28.K28Q004.datum040.root
  root2 := Elkies28.K28Q004.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19056, by decide⟩ ⟨19057, by decide⟩ ⟨19058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136830) = [(19056, 2), (19057, 2), (19058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum039 (mem095 Elkies28.K28Q004.datum039 hm0) ⟨19056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum040 (mem095 Elkies28.K28Q004.datum040 hm1) ⟨19057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum041 (mem095 Elkies28.K28Q004.datum041 hm2) ⟨19058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136830

namespace Row136831
local instance : Fact (Nat.Prime 213361) := ⟨Elkies28.K28Q004.datum048.prime⟩
noncomputable def split : SplitData 213361 where
  t0 := Elkies28.K28Q004.datum048.translatedRoot
  t1 := Elkies28.K28Q004.datum049.translatedRoot
  t2 := Elkies28.K28Q004.datum050.translatedRoot
  exponent := Elkies28.K28Q004.datum048.exponent
  root0 := Elkies28.K28Q004.datum048.root
  root1 := Elkies28.K28Q004.datum049.root
  root2 := Elkies28.K28Q004.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19065, by decide⟩ ⟨19066, by decide⟩ ⟨19067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136831) = [(19065, 2), (19066, 2), (19067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum048 (mem095 Elkies28.K28Q004.datum048 hm0) ⟨19065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum049 (mem095 Elkies28.K28Q004.datum049 hm1) ⟨19066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum050 (mem095 Elkies28.K28Q004.datum050 hm2) ⟨19067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136831

namespace Row136832
local instance : Fact (Nat.Prime 213649) := ⟨Elkies28.K28Q004.datum068.prime⟩
noncomputable def split : SplitData 213649 where
  t0 := Elkies28.K28Q004.datum068.translatedRoot
  t1 := Elkies28.K28Q004.datum069.translatedRoot
  t2 := Elkies28.K28Q004.datum070.translatedRoot
  exponent := Elkies28.K28Q004.datum068.exponent
  root0 := Elkies28.K28Q004.datum068.root
  root1 := Elkies28.K28Q004.datum069.root
  root2 := Elkies28.K28Q004.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19085, by decide⟩ ⟨19086, by decide⟩ ⟨19087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136832) = [(19085, 2), (19086, 2), (19087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum068 (mem095 Elkies28.K28Q004.datum068 hm0) ⟨19085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum069 (mem095 Elkies28.K28Q004.datum069 hm1) ⟨19086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum070 (mem095 Elkies28.K28Q004.datum070 hm2) ⟨19087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136832

namespace Row136833
local instance : Fact (Nat.Prime 213737) := ⟨Elkies28.K28Q004.datum073.prime⟩
noncomputable def split : SplitData 213737 where
  t0 := Elkies28.K28Q004.datum073.translatedRoot
  t1 := Elkies28.K28Q004.datum074.translatedRoot
  t2 := Elkies28.K28Q004.datum075.translatedRoot
  exponent := Elkies28.K28Q004.datum073.exponent
  root0 := Elkies28.K28Q004.datum073.root
  root1 := Elkies28.K28Q004.datum074.root
  root2 := Elkies28.K28Q004.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19090, by decide⟩ ⟨19091, by decide⟩ ⟨19092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136833) = [(19090, 2), (19091, 2), (19092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum073 (mem095 Elkies28.K28Q004.datum073 hm0) ⟨19090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum074 (mem095 Elkies28.K28Q004.datum074 hm1) ⟨19091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum075 (mem095 Elkies28.K28Q004.datum075 hm2) ⟨19092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136833

namespace Row136834
local instance : Fact (Nat.Prime 213751) := ⟨Elkies28.K28Q004.datum076.prime⟩
noncomputable def split : SplitData 213751 where
  t0 := Elkies28.K28Q004.datum076.translatedRoot
  t1 := Elkies28.K28Q004.datum077.translatedRoot
  t2 := Elkies28.K28Q004.datum078.translatedRoot
  exponent := Elkies28.K28Q004.datum076.exponent
  root0 := Elkies28.K28Q004.datum076.root
  root1 := Elkies28.K28Q004.datum077.root
  root2 := Elkies28.K28Q004.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19093, by decide⟩ ⟨19094, by decide⟩ ⟨19095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136834) = [(19093, 2), (19094, 2), (19095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum076 (mem095 Elkies28.K28Q004.datum076 hm0) ⟨19093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum077 (mem095 Elkies28.K28Q004.datum077 hm1) ⟨19094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum078 (mem095 Elkies28.K28Q004.datum078 hm2) ⟨19095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136834

namespace Row136835
local instance : Fact (Nat.Prime 213881) := ⟨Elkies28.K28Q004.datum084.prime⟩
noncomputable def split : SplitData 213881 where
  t0 := Elkies28.K28Q004.datum084.translatedRoot
  t1 := Elkies28.K28Q004.datum085.translatedRoot
  t2 := Elkies28.K28Q004.datum086.translatedRoot
  exponent := Elkies28.K28Q004.datum084.exponent
  root0 := Elkies28.K28Q004.datum084.root
  root1 := Elkies28.K28Q004.datum085.root
  root2 := Elkies28.K28Q004.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19101, by decide⟩ ⟨19102, by decide⟩ ⟨19103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136835) = [(19101, 2), (19102, 2), (19103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum084 (mem095 Elkies28.K28Q004.datum084 hm0) ⟨19101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum085 (mem095 Elkies28.K28Q004.datum085 hm1) ⟨19102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum086 (mem095 Elkies28.K28Q004.datum086 hm2) ⟨19103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136835

namespace Row136836
local instance : Fact (Nat.Prime 213953) := ⟨Elkies28.K28Q004.datum092.prime⟩
noncomputable def split : SplitData 213953 where
  t0 := Elkies28.K28Q004.datum092.translatedRoot
  t1 := Elkies28.K28Q004.datum093.translatedRoot
  t2 := Elkies28.K28Q004.datum094.translatedRoot
  exponent := Elkies28.K28Q004.datum092.exponent
  root0 := Elkies28.K28Q004.datum092.root
  root1 := Elkies28.K28Q004.datum093.root
  root2 := Elkies28.K28Q004.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19109, by decide⟩ ⟨19110, by decide⟩ ⟨19111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136836) = [(19109, 2), (19110, 2), (19111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum092 (mem095 Elkies28.K28Q004.datum092 hm0) ⟨19109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum093 (mem095 Elkies28.K28Q004.datum093 hm1) ⟨19110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum094 (mem095 Elkies28.K28Q004.datum094 hm2) ⟨19111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136836

namespace Row136837
local instance : Fact (Nat.Prime 214003) := ⟨Elkies28.K28Q004.datum097.prime⟩
noncomputable def split : SplitData 214003 where
  t0 := Elkies28.K28Q004.datum097.translatedRoot
  t1 := Elkies28.K28Q004.datum098.translatedRoot
  t2 := Elkies28.K28Q004.datum099.translatedRoot
  exponent := Elkies28.K28Q004.datum097.exponent
  root0 := Elkies28.K28Q004.datum097.root
  root1 := Elkies28.K28Q004.datum098.root
  root2 := Elkies28.K28Q004.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19114, by decide⟩ ⟨19115, by decide⟩ ⟨19116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136837) = [(19114, 2), (19115, 2), (19116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum097 (mem095 Elkies28.K28Q004.datum097 hm0) ⟨19114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum098 (mem095 Elkies28.K28Q004.datum098 hm1) ⟨19115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum099 (mem095 Elkies28.K28Q004.datum099 hm2) ⟨19116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136837

namespace Row136838
local instance : Fact (Nat.Prime 214031) := ⟨Elkies28.K28Q004.datum102.prime⟩
noncomputable def split : SplitData 214031 where
  t0 := Elkies28.K28Q004.datum102.translatedRoot
  t1 := Elkies28.K28Q004.datum103.translatedRoot
  t2 := Elkies28.K28Q004.datum104.translatedRoot
  exponent := Elkies28.K28Q004.datum102.exponent
  root0 := Elkies28.K28Q004.datum102.root
  root1 := Elkies28.K28Q004.datum103.root
  root2 := Elkies28.K28Q004.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19119, by decide⟩ ⟨19120, by decide⟩ ⟨19121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136838) = [(19119, 2), (19120, 2), (19121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum102 (mem095 Elkies28.K28Q004.datum102 hm0) ⟨19119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum103 (mem095 Elkies28.K28Q004.datum103 hm1) ⟨19120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum104 (mem095 Elkies28.K28Q004.datum104 hm2) ⟨19121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136838

namespace Row136839
local instance : Fact (Nat.Prime 214043) := ⟨Elkies28.K28Q004.datum105.prime⟩
noncomputable def split : SplitData 214043 where
  t0 := Elkies28.K28Q004.datum105.translatedRoot
  t1 := Elkies28.K28Q004.datum106.translatedRoot
  t2 := Elkies28.K28Q004.datum107.translatedRoot
  exponent := Elkies28.K28Q004.datum105.exponent
  root0 := Elkies28.K28Q004.datum105.root
  root1 := Elkies28.K28Q004.datum106.root
  root2 := Elkies28.K28Q004.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19122, by decide⟩ ⟨19123, by decide⟩ ⟨19124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136839) = [(19122, 2), (19123, 2), (19124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum105 (mem095 Elkies28.K28Q004.datum105 hm0) ⟨19122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum106 (mem095 Elkies28.K28Q004.datum106 hm1) ⟨19123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum107 (mem095 Elkies28.K28Q004.datum107 hm2) ⟨19124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136839

namespace Row136840
local instance : Fact (Nat.Prime 214051) := ⟨Elkies28.K28Q004.datum108.prime⟩
noncomputable def split : SplitData 214051 where
  t0 := Elkies28.K28Q004.datum108.translatedRoot
  t1 := Elkies28.K28Q004.datum109.translatedRoot
  t2 := Elkies28.K28Q004.datum110.translatedRoot
  exponent := Elkies28.K28Q004.datum108.exponent
  root0 := Elkies28.K28Q004.datum108.root
  root1 := Elkies28.K28Q004.datum109.root
  root2 := Elkies28.K28Q004.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19125, by decide⟩ ⟨19126, by decide⟩ ⟨19127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136840) = [(19125, 2), (19126, 2), (19127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum108 (mem095 Elkies28.K28Q004.datum108 hm0) ⟨19125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum109 (mem095 Elkies28.K28Q004.datum109 hm1) ⟨19126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum110 (mem095 Elkies28.K28Q004.datum110 hm2) ⟨19127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136840

namespace Row136841
local instance : Fact (Nat.Prime 214063) := ⟨Elkies28.K28Q004.datum111.prime⟩
noncomputable def split : SplitData 214063 where
  t0 := Elkies28.K28Q004.datum111.translatedRoot
  t1 := Elkies28.K28Q004.datum112.translatedRoot
  t2 := Elkies28.K28Q004.datum113.translatedRoot
  exponent := Elkies28.K28Q004.datum111.exponent
  root0 := Elkies28.K28Q004.datum111.root
  root1 := Elkies28.K28Q004.datum112.root
  root2 := Elkies28.K28Q004.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19128, by decide⟩ ⟨19129, by decide⟩ ⟨19130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136841) = [(19128, 2), (19129, 2), (19130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum111 (mem095 Elkies28.K28Q004.datum111 hm0) ⟨19128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum112 (mem095 Elkies28.K28Q004.datum112 hm1) ⟨19129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum113 (mem095 Elkies28.K28Q004.datum113 hm2) ⟨19130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136841

namespace Row136842
local instance : Fact (Nat.Prime 214163) := ⟨Elkies28.K28Q004.datum116.prime⟩
noncomputable def split : SplitData 214163 where
  t0 := Elkies28.K28Q004.datum116.translatedRoot
  t1 := Elkies28.K28Q004.datum117.translatedRoot
  t2 := Elkies28.K28Q004.datum118.translatedRoot
  exponent := Elkies28.K28Q004.datum116.exponent
  root0 := Elkies28.K28Q004.datum116.root
  root1 := Elkies28.K28Q004.datum117.root
  root2 := Elkies28.K28Q004.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19133, by decide⟩ ⟨19134, by decide⟩ ⟨19135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136842) = [(19133, 2), (19134, 2), (19135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum116 (mem095 Elkies28.K28Q004.datum116 hm0) ⟨19133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum117 (mem095 Elkies28.K28Q004.datum117 hm1) ⟨19134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum118 (mem095 Elkies28.K28Q004.datum118 hm2) ⟨19135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136842

namespace Row136843
local instance : Fact (Nat.Prime 214211) := ⟨Elkies28.K28Q004.datum121.prime⟩
noncomputable def split : SplitData 214211 where
  t0 := Elkies28.K28Q004.datum121.translatedRoot
  t1 := Elkies28.K28Q004.datum122.translatedRoot
  t2 := Elkies28.K28Q004.datum123.translatedRoot
  exponent := Elkies28.K28Q004.datum121.exponent
  root0 := Elkies28.K28Q004.datum121.root
  root1 := Elkies28.K28Q004.datum122.root
  root2 := Elkies28.K28Q004.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19138, by decide⟩ ⟨19139, by decide⟩ ⟨19140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136843) = [(19138, 2), (19139, 2), (19140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum121 (mem095 Elkies28.K28Q004.datum121 hm0) ⟨19138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum122 (mem095 Elkies28.K28Q004.datum122 hm1) ⟨19139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum123 (mem095 Elkies28.K28Q004.datum123 hm2) ⟨19140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136843

namespace Row136844
local instance : Fact (Nat.Prime 214213) := ⟨Elkies28.K28Q004.datum124.prime⟩
noncomputable def split : SplitData 214213 where
  t0 := Elkies28.K28Q004.datum124.translatedRoot
  t1 := Elkies28.K28Q004.datum125.translatedRoot
  t2 := Elkies28.K28Q004.datum126.translatedRoot
  exponent := Elkies28.K28Q004.datum124.exponent
  root0 := Elkies28.K28Q004.datum124.root
  root1 := Elkies28.K28Q004.datum125.root
  root2 := Elkies28.K28Q004.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19141, by decide⟩ ⟨19142, by decide⟩ ⟨19143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136844) = [(19141, 2), (19142, 2), (19143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum124 (mem095 Elkies28.K28Q004.datum124 hm0) ⟨19141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum125 (mem095 Elkies28.K28Q004.datum125 hm1) ⟨19142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum126 (mem095 Elkies28.K28Q004.datum126 hm2) ⟨19143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136844

namespace Row136845
local instance : Fact (Nat.Prime 214243) := ⟨Elkies28.K28Q004.datum128.prime⟩
noncomputable def split : SplitData 214243 where
  t0 := Elkies28.K28Q004.datum128.translatedRoot
  t1 := Elkies28.K28Q004.datum129.translatedRoot
  t2 := Elkies28.K28Q004.datum130.translatedRoot
  exponent := Elkies28.K28Q004.datum128.exponent
  root0 := Elkies28.K28Q004.datum128.root
  root1 := Elkies28.K28Q004.datum129.root
  root2 := Elkies28.K28Q004.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19145, by decide⟩ ⟨19146, by decide⟩ ⟨19147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136845) = [(19145, 2), (19146, 2), (19147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum128 (mem095 Elkies28.K28Q004.datum128 hm0) ⟨19145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum129 (mem095 Elkies28.K28Q004.datum129 hm1) ⟨19146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum130 (mem095 Elkies28.K28Q004.datum130 hm2) ⟨19147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136845

namespace Row136846
local instance : Fact (Nat.Prime 214283) := ⟨Elkies28.K28Q004.datum131.prime⟩
noncomputable def split : SplitData 214283 where
  t0 := Elkies28.K28Q004.datum131.translatedRoot
  t1 := Elkies28.K28Q004.datum132.translatedRoot
  t2 := Elkies28.K28Q004.datum133.translatedRoot
  exponent := Elkies28.K28Q004.datum131.exponent
  root0 := Elkies28.K28Q004.datum131.root
  root1 := Elkies28.K28Q004.datum132.root
  root2 := Elkies28.K28Q004.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19148, by decide⟩ ⟨19149, by decide⟩ ⟨19150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136846) = [(19148, 2), (19149, 2), (19150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum131 (mem095 Elkies28.K28Q004.datum131 hm0) ⟨19148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum132 (mem095 Elkies28.K28Q004.datum132 hm1) ⟨19149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum133 (mem095 Elkies28.K28Q004.datum133 hm2) ⟨19150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136846

namespace Row136847
local instance : Fact (Nat.Prime 214309) := ⟨Elkies28.K28Q004.datum135.prime⟩
noncomputable def split : SplitData 214309 where
  t0 := Elkies28.K28Q004.datum135.translatedRoot
  t1 := Elkies28.K28Q004.datum136.translatedRoot
  t2 := Elkies28.K28Q004.datum137.translatedRoot
  exponent := Elkies28.K28Q004.datum135.exponent
  root0 := Elkies28.K28Q004.datum135.root
  root1 := Elkies28.K28Q004.datum136.root
  root2 := Elkies28.K28Q004.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19152, by decide⟩ ⟨19153, by decide⟩ ⟨19154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136847) = [(19152, 2), (19153, 2), (19154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum135 (mem095 Elkies28.K28Q004.datum135 hm0) ⟨19152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum136 (mem095 Elkies28.K28Q004.datum136 hm1) ⟨19153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum137 (mem095 Elkies28.K28Q004.datum137 hm2) ⟨19154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136847

def part000 : List (Fin 149155) := [rowFin 136748, rowFin 136749, rowFin 136750, rowFin 136751, rowFin 136752, rowFin 136753, rowFin 136754, rowFin 136755, rowFin 136756, rowFin 136757]

def part001 : List (Fin 149155) := [rowFin 136758, rowFin 136759, rowFin 136760, rowFin 136761, rowFin 136762, rowFin 136763, rowFin 136764, rowFin 136765, rowFin 136766, rowFin 136767]

def part002 : List (Fin 149155) := [rowFin 136768, rowFin 136769, rowFin 136770, rowFin 136771, rowFin 136772, rowFin 136773, rowFin 136774, rowFin 136775, rowFin 136776, rowFin 136777]

def part003 : List (Fin 149155) := [rowFin 136778, rowFin 136779, rowFin 136780, rowFin 136781, rowFin 136782, rowFin 136783, rowFin 136784, rowFin 136785, rowFin 136786, rowFin 136787]

def part004 : List (Fin 149155) := [rowFin 136788, rowFin 136789, rowFin 136790, rowFin 136791, rowFin 136792, rowFin 136793, rowFin 136794, rowFin 136795, rowFin 136796, rowFin 136797]

def part005 : List (Fin 149155) := [rowFin 136798, rowFin 136799, rowFin 136800, rowFin 136801, rowFin 136802, rowFin 136803, rowFin 136804, rowFin 136805, rowFin 136806, rowFin 136807]

def part006 : List (Fin 149155) := [rowFin 136808, rowFin 136809, rowFin 136810, rowFin 136811, rowFin 136812, rowFin 136813, rowFin 136814, rowFin 136815, rowFin 136816, rowFin 136817]

def part007 : List (Fin 149155) := [rowFin 136818, rowFin 136819, rowFin 136820, rowFin 136821, rowFin 136822, rowFin 136823, rowFin 136824, rowFin 136825, rowFin 136826, rowFin 136827]

def part008 : List (Fin 149155) := [rowFin 136828, rowFin 136829, rowFin 136830, rowFin 136831, rowFin 136832, rowFin 136833, rowFin 136834, rowFin 136835, rowFin 136836, rowFin 136837]

def part009 : List (Fin 149155) := [rowFin 136838, rowFin 136839, rowFin 136840, rowFin 136841, rowFin 136842, rowFin 136843, rowFin 136844, rowFin 136845, rowFin 136846, rowFin 136847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136748.done (And.intro Row136749.done (And.intro Row136750.done (And.intro Row136751.done (And.intro Row136752.done (And.intro Row136753.done (And.intro Row136754.done (And.intro Row136755.done (And.intro Row136756.done (Row136757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136758.done (And.intro Row136759.done (And.intro Row136760.done (And.intro Row136761.done (And.intro Row136762.done (And.intro Row136763.done (And.intro Row136764.done (And.intro Row136765.done (And.intro Row136766.done (Row136767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136768.done (And.intro Row136769.done (And.intro Row136770.done (And.intro Row136771.done (And.intro Row136772.done (And.intro Row136773.done (And.intro Row136774.done (And.intro Row136775.done (And.intro Row136776.done (Row136777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136778.done (And.intro Row136779.done (And.intro Row136780.done (And.intro Row136781.done (And.intro Row136782.done (And.intro Row136783.done (And.intro Row136784.done (And.intro Row136785.done (And.intro Row136786.done (Row136787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136788.done (And.intro Row136789.done (And.intro Row136790.done (And.intro Row136791.done (And.intro Row136792.done (And.intro Row136793.done (And.intro Row136794.done (And.intro Row136795.done (And.intro Row136796.done (Row136797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136798.done (And.intro Row136799.done (And.intro Row136800.done (And.intro Row136801.done (And.intro Row136802.done (And.intro Row136803.done (And.intro Row136804.done (And.intro Row136805.done (And.intro Row136806.done (Row136807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136808.done (And.intro Row136809.done (And.intro Row136810.done (And.intro Row136811.done (And.intro Row136812.done (And.intro Row136813.done (And.intro Row136814.done (And.intro Row136815.done (And.intro Row136816.done (Row136817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136818.done (And.intro Row136819.done (And.intro Row136820.done (And.intro Row136821.done (And.intro Row136822.done (And.intro Row136823.done (And.intro Row136824.done (And.intro Row136825.done (And.intro Row136826.done (Row136827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136828.done (And.intro Row136829.done (And.intro Row136830.done (And.intro Row136831.done (And.intro Row136832.done (And.intro Row136833.done (And.intro Row136834.done (And.intro Row136835.done (And.intro Row136836.done (Row136837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136838.done (And.intro Row136839.done (And.intro Row136840.done (And.intro Row136841.done (And.intro Row136842.done (And.intro Row136843.done (And.intro Row136844.done (And.intro Row136845.done (And.intro Row136846.done (Row136847.done)))))))))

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
end Elkies28.ScalarShards.G032
