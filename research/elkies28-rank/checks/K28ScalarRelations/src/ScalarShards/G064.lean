import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q050
import roots.K28Q051
import roots.K28Q052

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G064
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem188 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C188.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem189 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C189.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem190 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C190.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem191 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C191.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

namespace Row139948
local instance : Fact (Nat.Prime 451753) := ⟨Elkies28.K28Q050.datum341.prime⟩
noncomputable def split : SplitData 451753 where
  t0 := Elkies28.K28Q050.datum341.translatedRoot
  t1 := Elkies28.K28Q050.datum342.translatedRoot
  t2 := Elkies28.K28Q050.datum343.translatedRoot
  exponent := Elkies28.K28Q050.datum341.exponent
  root0 := Elkies28.K28Q050.datum341.root
  root1 := Elkies28.K28Q050.datum342.root
  root2 := Elkies28.K28Q050.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37758, by decide⟩ ⟨37759, by decide⟩ ⟨37760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139948) = [(37758, 2), (37759, 2), (37760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum341 (mem188 Elkies28.K28Q050.datum341 hm0) ⟨37758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum342 (mem188 Elkies28.K28Q050.datum342 hm1) ⟨37759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum343 (mem188 Elkies28.K28Q050.datum343 hm2) ⟨37760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139948

namespace Row139949
local instance : Fact (Nat.Prime 451771) := ⟨Elkies28.K28Q050.datum344.prime⟩
noncomputable def split : SplitData 451771 where
  t0 := Elkies28.K28Q050.datum344.translatedRoot
  t1 := Elkies28.K28Q050.datum345.translatedRoot
  t2 := Elkies28.K28Q050.datum346.translatedRoot
  exponent := Elkies28.K28Q050.datum344.exponent
  root0 := Elkies28.K28Q050.datum344.root
  root1 := Elkies28.K28Q050.datum345.root
  root2 := Elkies28.K28Q050.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37761, by decide⟩ ⟨37762, by decide⟩ ⟨37763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139949) = [(37761, 2), (37762, 2), (37763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum344 (mem188 Elkies28.K28Q050.datum344 hm0) ⟨37761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum345 (mem188 Elkies28.K28Q050.datum345 hm1) ⟨37762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum346 (mem188 Elkies28.K28Q050.datum346 hm2) ⟨37763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139949

namespace Row139950
local instance : Fact (Nat.Prime 451783) := ⟨Elkies28.K28Q050.datum347.prime⟩
noncomputable def split : SplitData 451783 where
  t0 := Elkies28.K28Q050.datum347.translatedRoot
  t1 := Elkies28.K28Q050.datum348.translatedRoot
  t2 := Elkies28.K28Q050.datum349.translatedRoot
  exponent := Elkies28.K28Q050.datum347.exponent
  root0 := Elkies28.K28Q050.datum347.root
  root1 := Elkies28.K28Q050.datum348.root
  root2 := Elkies28.K28Q050.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37764, by decide⟩ ⟨37765, by decide⟩ ⟨37766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139950) = [(37764, 2), (37765, 2), (37766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum347 (mem188 Elkies28.K28Q050.datum347 hm0) ⟨37764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum348 (mem188 Elkies28.K28Q050.datum348 hm1) ⟨37765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum349 (mem188 Elkies28.K28Q050.datum349 hm2) ⟨37766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139950

namespace Row139951
local instance : Fact (Nat.Prime 451793) := ⟨Elkies28.K28Q050.datum350.prime⟩
noncomputable def split : SplitData 451793 where
  t0 := Elkies28.K28Q050.datum350.translatedRoot
  t1 := Elkies28.K28Q050.datum351.translatedRoot
  t2 := Elkies28.K28Q050.datum352.translatedRoot
  exponent := Elkies28.K28Q050.datum350.exponent
  root0 := Elkies28.K28Q050.datum350.root
  root1 := Elkies28.K28Q050.datum351.root
  root2 := Elkies28.K28Q050.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37767, by decide⟩ ⟨37768, by decide⟩ ⟨37769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139951) = [(37767, 2), (37768, 2), (37769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum350 (mem188 Elkies28.K28Q050.datum350 hm0) ⟨37767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum351 (mem188 Elkies28.K28Q050.datum351 hm1) ⟨37768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum352 (mem188 Elkies28.K28Q050.datum352 hm2) ⟨37769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139951

namespace Row139952
local instance : Fact (Nat.Prime 451903) := ⟨Elkies28.K28Q050.datum359.prime⟩
noncomputable def split : SplitData 451903 where
  t0 := Elkies28.K28Q050.datum359.translatedRoot
  t1 := Elkies28.K28Q050.datum360.translatedRoot
  t2 := Elkies28.K28Q050.datum361.translatedRoot
  exponent := Elkies28.K28Q050.datum359.exponent
  root0 := Elkies28.K28Q050.datum359.root
  root1 := Elkies28.K28Q050.datum360.root
  root2 := Elkies28.K28Q050.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37776, by decide⟩ ⟨37777, by decide⟩ ⟨37778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139952) = [(37776, 2), (37777, 2), (37778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum359 (mem188 Elkies28.K28Q050.datum359 hm0) ⟨37776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum360 (mem188 Elkies28.K28Q050.datum360 hm1) ⟨37777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum361 (mem188 Elkies28.K28Q050.datum361 hm2) ⟨37778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139952

namespace Row139953
local instance : Fact (Nat.Prime 451933) := ⟨Elkies28.K28Q050.datum364.prime⟩
noncomputable def split : SplitData 451933 where
  t0 := Elkies28.K28Q050.datum364.translatedRoot
  t1 := Elkies28.K28Q050.datum365.translatedRoot
  t2 := Elkies28.K28Q050.datum366.translatedRoot
  exponent := Elkies28.K28Q050.datum364.exponent
  root0 := Elkies28.K28Q050.datum364.root
  root1 := Elkies28.K28Q050.datum365.root
  root2 := Elkies28.K28Q050.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37781, by decide⟩ ⟨37782, by decide⟩ ⟨37783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139953) = [(37781, 2), (37782, 2), (37783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum364 (mem188 Elkies28.K28Q050.datum364 hm0) ⟨37781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum365 (mem188 Elkies28.K28Q050.datum365 hm1) ⟨37782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum366 (mem188 Elkies28.K28Q050.datum366 hm2) ⟨37783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139953

namespace Row139954
local instance : Fact (Nat.Prime 451961) := ⟨Elkies28.K28Q050.datum368.prime⟩
noncomputable def split : SplitData 451961 where
  t0 := Elkies28.K28Q050.datum368.translatedRoot
  t1 := Elkies28.K28Q050.datum369.translatedRoot
  t2 := Elkies28.K28Q050.datum370.translatedRoot
  exponent := Elkies28.K28Q050.datum368.exponent
  root0 := Elkies28.K28Q050.datum368.root
  root1 := Elkies28.K28Q050.datum369.root
  root2 := Elkies28.K28Q050.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37785, by decide⟩ ⟨37786, by decide⟩ ⟨37787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139954) = [(37785, 2), (37786, 2), (37787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum368 (mem188 Elkies28.K28Q050.datum368 hm0) ⟨37785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum369 (mem188 Elkies28.K28Q050.datum369 hm1) ⟨37786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum370 (mem188 Elkies28.K28Q050.datum370 hm2) ⟨37787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139954

namespace Row139955
local instance : Fact (Nat.Prime 451967) := ⟨Elkies28.K28Q050.datum371.prime⟩
noncomputable def split : SplitData 451967 where
  t0 := Elkies28.K28Q050.datum371.translatedRoot
  t1 := Elkies28.K28Q050.datum372.translatedRoot
  t2 := Elkies28.K28Q050.datum373.translatedRoot
  exponent := Elkies28.K28Q050.datum371.exponent
  root0 := Elkies28.K28Q050.datum371.root
  root1 := Elkies28.K28Q050.datum372.root
  root2 := Elkies28.K28Q050.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37788, by decide⟩ ⟨37789, by decide⟩ ⟨37790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139955) = [(37788, 2), (37789, 2), (37790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum371 (mem188 Elkies28.K28Q050.datum371 hm0) ⟨37788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum372 (mem188 Elkies28.K28Q050.datum372 hm1) ⟨37789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum373 (mem188 Elkies28.K28Q050.datum373 hm2) ⟨37790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139955

namespace Row139956
local instance : Fact (Nat.Prime 451987) := ⟨Elkies28.K28Q050.datum374.prime⟩
noncomputable def split : SplitData 451987 where
  t0 := Elkies28.K28Q050.datum374.translatedRoot
  t1 := Elkies28.K28Q050.datum375.translatedRoot
  t2 := Elkies28.K28Q050.datum376.translatedRoot
  exponent := Elkies28.K28Q050.datum374.exponent
  root0 := Elkies28.K28Q050.datum374.root
  root1 := Elkies28.K28Q050.datum375.root
  root2 := Elkies28.K28Q050.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37791, by decide⟩ ⟨37792, by decide⟩ ⟨37793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139956) = [(37791, 2), (37792, 2), (37793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum374 (mem188 Elkies28.K28Q050.datum374 hm0) ⟨37791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum375 (mem188 Elkies28.K28Q050.datum375 hm1) ⟨37792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum376 (mem188 Elkies28.K28Q050.datum376 hm2) ⟨37793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139956

namespace Row139957
local instance : Fact (Nat.Prime 452033) := ⟨Elkies28.K28Q050.datum378.prime⟩
noncomputable def split : SplitData 452033 where
  t0 := Elkies28.K28Q050.datum378.translatedRoot
  t1 := Elkies28.K28Q050.datum379.translatedRoot
  t2 := Elkies28.K28Q050.datum380.translatedRoot
  exponent := Elkies28.K28Q050.datum378.exponent
  root0 := Elkies28.K28Q050.datum378.root
  root1 := Elkies28.K28Q050.datum379.root
  root2 := Elkies28.K28Q050.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37795, by decide⟩ ⟨37796, by decide⟩ ⟨37797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139957) = [(37795, 2), (37796, 2), (37797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum378 (mem188 Elkies28.K28Q050.datum378 hm0) ⟨37795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum379 (mem188 Elkies28.K28Q050.datum379 hm1) ⟨37796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum380 (mem188 Elkies28.K28Q050.datum380 hm2) ⟨37797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139957

namespace Row139958
local instance : Fact (Nat.Prime 452041) := ⟨Elkies28.K28Q050.datum381.prime⟩
noncomputable def split : SplitData 452041 where
  t0 := Elkies28.K28Q050.datum381.translatedRoot
  t1 := Elkies28.K28Q050.datum382.translatedRoot
  t2 := Elkies28.K28Q050.datum383.translatedRoot
  exponent := Elkies28.K28Q050.datum381.exponent
  root0 := Elkies28.K28Q050.datum381.root
  root1 := Elkies28.K28Q050.datum382.root
  root2 := Elkies28.K28Q050.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37798, by decide⟩ ⟨37799, by decide⟩ ⟨37800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139958) = [(37798, 2), (37799, 2), (37800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum381 (mem188 Elkies28.K28Q050.datum381 hm0) ⟨37798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum382 (mem188 Elkies28.K28Q050.datum382 hm1) ⟨37799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum383 (mem189 Elkies28.K28Q050.datum383 hm2) ⟨37800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139958

namespace Row139959
local instance : Fact (Nat.Prime 452297) := ⟨Elkies28.K28Q050.datum397.prime⟩
noncomputable def split : SplitData 452297 where
  t0 := Elkies28.K28Q050.datum397.translatedRoot
  t1 := Elkies28.K28Q050.datum398.translatedRoot
  t2 := Elkies28.K28Q050.datum399.translatedRoot
  exponent := Elkies28.K28Q050.datum397.exponent
  root0 := Elkies28.K28Q050.datum397.root
  root1 := Elkies28.K28Q050.datum398.root
  root2 := Elkies28.K28Q050.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37814, by decide⟩ ⟨37815, by decide⟩ ⟨37816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139959) = [(37814, 2), (37815, 2), (37816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum397 (mem189 Elkies28.K28Q050.datum397 hm0) ⟨37814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum398 (mem189 Elkies28.K28Q050.datum398 hm1) ⟨37815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum399 (mem189 Elkies28.K28Q050.datum399 hm2) ⟨37816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139959

namespace Row139960
local instance : Fact (Nat.Prime 452329) := ⟨Elkies28.K28Q051.datum000.prime⟩
noncomputable def split : SplitData 452329 where
  t0 := Elkies28.K28Q051.datum000.translatedRoot
  t1 := Elkies28.K28Q051.datum001.translatedRoot
  t2 := Elkies28.K28Q051.datum002.translatedRoot
  exponent := Elkies28.K28Q051.datum000.exponent
  root0 := Elkies28.K28Q051.datum000.root
  root1 := Elkies28.K28Q051.datum001.root
  root2 := Elkies28.K28Q051.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37817, by decide⟩ ⟨37818, by decide⟩ ⟨37819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139960) = [(37817, 2), (37818, 2), (37819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum000 (mem189 Elkies28.K28Q051.datum000 hm0) ⟨37817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum001 (mem189 Elkies28.K28Q051.datum001 hm1) ⟨37818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum002 (mem189 Elkies28.K28Q051.datum002 hm2) ⟨37819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139960

namespace Row139961
local instance : Fact (Nat.Prime 452579) := ⟨Elkies28.K28Q051.datum009.prime⟩
noncomputable def split : SplitData 452579 where
  t0 := Elkies28.K28Q051.datum009.translatedRoot
  t1 := Elkies28.K28Q051.datum010.translatedRoot
  t2 := Elkies28.K28Q051.datum011.translatedRoot
  exponent := Elkies28.K28Q051.datum009.exponent
  root0 := Elkies28.K28Q051.datum009.root
  root1 := Elkies28.K28Q051.datum010.root
  root2 := Elkies28.K28Q051.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37826, by decide⟩ ⟨37827, by decide⟩ ⟨37828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139961) = [(37826, 2), (37827, 2), (37828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum009 (mem189 Elkies28.K28Q051.datum009 hm0) ⟨37826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum010 (mem189 Elkies28.K28Q051.datum010 hm1) ⟨37827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum011 (mem189 Elkies28.K28Q051.datum011 hm2) ⟨37828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139961

namespace Row139962
local instance : Fact (Nat.Prime 452597) := ⟨Elkies28.K28Q051.datum013.prime⟩
noncomputable def split : SplitData 452597 where
  t0 := Elkies28.K28Q051.datum013.translatedRoot
  t1 := Elkies28.K28Q051.datum014.translatedRoot
  t2 := Elkies28.K28Q051.datum015.translatedRoot
  exponent := Elkies28.K28Q051.datum013.exponent
  root0 := Elkies28.K28Q051.datum013.root
  root1 := Elkies28.K28Q051.datum014.root
  root2 := Elkies28.K28Q051.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37830, by decide⟩ ⟨37831, by decide⟩ ⟨37832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139962) = [(37830, 2), (37831, 2), (37832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum013 (mem189 Elkies28.K28Q051.datum013 hm0) ⟨37830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum014 (mem189 Elkies28.K28Q051.datum014 hm1) ⟨37831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum015 (mem189 Elkies28.K28Q051.datum015 hm2) ⟨37832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139962

namespace Row139963
local instance : Fact (Nat.Prime 452687) := ⟨Elkies28.K28Q051.datum018.prime⟩
noncomputable def split : SplitData 452687 where
  t0 := Elkies28.K28Q051.datum018.translatedRoot
  t1 := Elkies28.K28Q051.datum019.translatedRoot
  t2 := Elkies28.K28Q051.datum020.translatedRoot
  exponent := Elkies28.K28Q051.datum018.exponent
  root0 := Elkies28.K28Q051.datum018.root
  root1 := Elkies28.K28Q051.datum019.root
  root2 := Elkies28.K28Q051.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37835, by decide⟩ ⟨37836, by decide⟩ ⟨37837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139963) = [(37835, 2), (37836, 2), (37837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum018 (mem189 Elkies28.K28Q051.datum018 hm0) ⟨37835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum019 (mem189 Elkies28.K28Q051.datum019 hm1) ⟨37836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum020 (mem189 Elkies28.K28Q051.datum020 hm2) ⟨37837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139963

namespace Row139964
local instance : Fact (Nat.Prime 452689) := ⟨Elkies28.K28Q051.datum021.prime⟩
noncomputable def split : SplitData 452689 where
  t0 := Elkies28.K28Q051.datum021.translatedRoot
  t1 := Elkies28.K28Q051.datum022.translatedRoot
  t2 := Elkies28.K28Q051.datum023.translatedRoot
  exponent := Elkies28.K28Q051.datum021.exponent
  root0 := Elkies28.K28Q051.datum021.root
  root1 := Elkies28.K28Q051.datum022.root
  root2 := Elkies28.K28Q051.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37838, by decide⟩ ⟨37839, by decide⟩ ⟨37840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139964) = [(37838, 2), (37839, 2), (37840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum021 (mem189 Elkies28.K28Q051.datum021 hm0) ⟨37838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum022 (mem189 Elkies28.K28Q051.datum022 hm1) ⟨37839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum023 (mem189 Elkies28.K28Q051.datum023 hm2) ⟨37840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139964

namespace Row139965
local instance : Fact (Nat.Prime 452731) := ⟨Elkies28.K28Q051.datum025.prime⟩
noncomputable def split : SplitData 452731 where
  t0 := Elkies28.K28Q051.datum025.translatedRoot
  t1 := Elkies28.K28Q051.datum026.translatedRoot
  t2 := Elkies28.K28Q051.datum027.translatedRoot
  exponent := Elkies28.K28Q051.datum025.exponent
  root0 := Elkies28.K28Q051.datum025.root
  root1 := Elkies28.K28Q051.datum026.root
  root2 := Elkies28.K28Q051.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37842, by decide⟩ ⟨37843, by decide⟩ ⟨37844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139965) = [(37842, 2), (37843, 2), (37844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum025 (mem189 Elkies28.K28Q051.datum025 hm0) ⟨37842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum026 (mem189 Elkies28.K28Q051.datum026 hm1) ⟨37843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum027 (mem189 Elkies28.K28Q051.datum027 hm2) ⟨37844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139965

namespace Row139966
local instance : Fact (Nat.Prime 452873) := ⟨Elkies28.K28Q051.datum032.prime⟩
noncomputable def split : SplitData 452873 where
  t0 := Elkies28.K28Q051.datum032.translatedRoot
  t1 := Elkies28.K28Q051.datum033.translatedRoot
  t2 := Elkies28.K28Q051.datum034.translatedRoot
  exponent := Elkies28.K28Q051.datum032.exponent
  root0 := Elkies28.K28Q051.datum032.root
  root1 := Elkies28.K28Q051.datum033.root
  root2 := Elkies28.K28Q051.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37849, by decide⟩ ⟨37850, by decide⟩ ⟨37851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139966) = [(37849, 2), (37850, 2), (37851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum032 (mem189 Elkies28.K28Q051.datum032 hm0) ⟨37849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum033 (mem189 Elkies28.K28Q051.datum033 hm1) ⟨37850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum034 (mem189 Elkies28.K28Q051.datum034 hm2) ⟨37851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139966

namespace Row139967
local instance : Fact (Nat.Prime 453119) := ⟨Elkies28.K28Q051.datum043.prime⟩
noncomputable def split : SplitData 453119 where
  t0 := Elkies28.K28Q051.datum043.translatedRoot
  t1 := Elkies28.K28Q051.datum044.translatedRoot
  t2 := Elkies28.K28Q051.datum045.translatedRoot
  exponent := Elkies28.K28Q051.datum043.exponent
  root0 := Elkies28.K28Q051.datum043.root
  root1 := Elkies28.K28Q051.datum044.root
  root2 := Elkies28.K28Q051.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37860, by decide⟩ ⟨37861, by decide⟩ ⟨37862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139967) = [(37860, 2), (37861, 2), (37862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum043 (mem189 Elkies28.K28Q051.datum043 hm0) ⟨37860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum044 (mem189 Elkies28.K28Q051.datum044 hm1) ⟨37861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum045 (mem189 Elkies28.K28Q051.datum045 hm2) ⟨37862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139967

namespace Row139968
local instance : Fact (Nat.Prime 453143) := ⟨Elkies28.K28Q051.datum048.prime⟩
noncomputable def split : SplitData 453143 where
  t0 := Elkies28.K28Q051.datum048.translatedRoot
  t1 := Elkies28.K28Q051.datum049.translatedRoot
  t2 := Elkies28.K28Q051.datum050.translatedRoot
  exponent := Elkies28.K28Q051.datum048.exponent
  root0 := Elkies28.K28Q051.datum048.root
  root1 := Elkies28.K28Q051.datum049.root
  root2 := Elkies28.K28Q051.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37865, by decide⟩ ⟨37866, by decide⟩ ⟨37867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139968) = [(37865, 2), (37866, 2), (37867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum048 (mem189 Elkies28.K28Q051.datum048 hm0) ⟨37865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum049 (mem189 Elkies28.K28Q051.datum049 hm1) ⟨37866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum050 (mem189 Elkies28.K28Q051.datum050 hm2) ⟨37867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139968

namespace Row139969
local instance : Fact (Nat.Prime 453157) := ⟨Elkies28.K28Q051.datum051.prime⟩
noncomputable def split : SplitData 453157 where
  t0 := Elkies28.K28Q051.datum051.translatedRoot
  t1 := Elkies28.K28Q051.datum052.translatedRoot
  t2 := Elkies28.K28Q051.datum053.translatedRoot
  exponent := Elkies28.K28Q051.datum051.exponent
  root0 := Elkies28.K28Q051.datum051.root
  root1 := Elkies28.K28Q051.datum052.root
  root2 := Elkies28.K28Q051.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37868, by decide⟩ ⟨37869, by decide⟩ ⟨37870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139969) = [(37868, 2), (37869, 2), (37870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum051 (mem189 Elkies28.K28Q051.datum051 hm0) ⟨37868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum052 (mem189 Elkies28.K28Q051.datum052 hm1) ⟨37869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum053 (mem189 Elkies28.K28Q051.datum053 hm2) ⟨37870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139969

namespace Row139970
local instance : Fact (Nat.Prime 453199) := ⟨Elkies28.K28Q051.datum056.prime⟩
noncomputable def split : SplitData 453199 where
  t0 := Elkies28.K28Q051.datum056.translatedRoot
  t1 := Elkies28.K28Q051.datum057.translatedRoot
  t2 := Elkies28.K28Q051.datum058.translatedRoot
  exponent := Elkies28.K28Q051.datum056.exponent
  root0 := Elkies28.K28Q051.datum056.root
  root1 := Elkies28.K28Q051.datum057.root
  root2 := Elkies28.K28Q051.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37873, by decide⟩ ⟨37874, by decide⟩ ⟨37875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139970) = [(37873, 2), (37874, 2), (37875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum056 (mem189 Elkies28.K28Q051.datum056 hm0) ⟨37873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum057 (mem189 Elkies28.K28Q051.datum057 hm1) ⟨37874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum058 (mem189 Elkies28.K28Q051.datum058 hm2) ⟨37875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139970

namespace Row139971
local instance : Fact (Nat.Prime 453239) := ⟨Elkies28.K28Q051.datum062.prime⟩
noncomputable def split : SplitData 453239 where
  t0 := Elkies28.K28Q051.datum062.translatedRoot
  t1 := Elkies28.K28Q051.datum063.translatedRoot
  t2 := Elkies28.K28Q051.datum064.translatedRoot
  exponent := Elkies28.K28Q051.datum062.exponent
  root0 := Elkies28.K28Q051.datum062.root
  root1 := Elkies28.K28Q051.datum063.root
  root2 := Elkies28.K28Q051.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37879, by decide⟩ ⟨37880, by decide⟩ ⟨37881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139971) = [(37879, 2), (37880, 2), (37881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum062 (mem189 Elkies28.K28Q051.datum062 hm0) ⟨37879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum063 (mem189 Elkies28.K28Q051.datum063 hm1) ⟨37880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum064 (mem189 Elkies28.K28Q051.datum064 hm2) ⟨37881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139971

namespace Row139972
local instance : Fact (Nat.Prime 453311) := ⟨Elkies28.K28Q051.datum067.prime⟩
noncomputable def split : SplitData 453311 where
  t0 := Elkies28.K28Q051.datum067.translatedRoot
  t1 := Elkies28.K28Q051.datum068.translatedRoot
  t2 := Elkies28.K28Q051.datum069.translatedRoot
  exponent := Elkies28.K28Q051.datum067.exponent
  root0 := Elkies28.K28Q051.datum067.root
  root1 := Elkies28.K28Q051.datum068.root
  root2 := Elkies28.K28Q051.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37884, by decide⟩ ⟨37885, by decide⟩ ⟨37886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139972) = [(37884, 2), (37885, 2), (37886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum067 (mem189 Elkies28.K28Q051.datum067 hm0) ⟨37884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum068 (mem189 Elkies28.K28Q051.datum068 hm1) ⟨37885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum069 (mem189 Elkies28.K28Q051.datum069 hm2) ⟨37886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139972

namespace Row139973
local instance : Fact (Nat.Prime 453329) := ⟨Elkies28.K28Q051.datum070.prime⟩
noncomputable def split : SplitData 453329 where
  t0 := Elkies28.K28Q051.datum070.translatedRoot
  t1 := Elkies28.K28Q051.datum071.translatedRoot
  t2 := Elkies28.K28Q051.datum072.translatedRoot
  exponent := Elkies28.K28Q051.datum070.exponent
  root0 := Elkies28.K28Q051.datum070.root
  root1 := Elkies28.K28Q051.datum071.root
  root2 := Elkies28.K28Q051.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37887, by decide⟩ ⟨37888, by decide⟩ ⟨37889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139973) = [(37887, 2), (37888, 2), (37889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum070 (mem189 Elkies28.K28Q051.datum070 hm0) ⟨37887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum071 (mem189 Elkies28.K28Q051.datum071 hm1) ⟨37888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum072 (mem189 Elkies28.K28Q051.datum072 hm2) ⟨37889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139973

namespace Row139974
local instance : Fact (Nat.Prime 453527) := ⟨Elkies28.K28Q051.datum078.prime⟩
noncomputable def split : SplitData 453527 where
  t0 := Elkies28.K28Q051.datum078.translatedRoot
  t1 := Elkies28.K28Q051.datum079.translatedRoot
  t2 := Elkies28.K28Q051.datum080.translatedRoot
  exponent := Elkies28.K28Q051.datum078.exponent
  root0 := Elkies28.K28Q051.datum078.root
  root1 := Elkies28.K28Q051.datum079.root
  root2 := Elkies28.K28Q051.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37895, by decide⟩ ⟨37896, by decide⟩ ⟨37897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139974) = [(37895, 2), (37896, 2), (37897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum078 (mem189 Elkies28.K28Q051.datum078 hm0) ⟨37895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum079 (mem189 Elkies28.K28Q051.datum079 hm1) ⟨37896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum080 (mem189 Elkies28.K28Q051.datum080 hm2) ⟨37897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139974

namespace Row139975
local instance : Fact (Nat.Prime 453553) := ⟨Elkies28.K28Q051.datum081.prime⟩
noncomputable def split : SplitData 453553 where
  t0 := Elkies28.K28Q051.datum081.translatedRoot
  t1 := Elkies28.K28Q051.datum082.translatedRoot
  t2 := Elkies28.K28Q051.datum083.translatedRoot
  exponent := Elkies28.K28Q051.datum081.exponent
  root0 := Elkies28.K28Q051.datum081.root
  root1 := Elkies28.K28Q051.datum082.root
  root2 := Elkies28.K28Q051.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37898, by decide⟩ ⟨37899, by decide⟩ ⟨37900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139975) = [(37898, 2), (37899, 2), (37900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum081 (mem189 Elkies28.K28Q051.datum081 hm0) ⟨37898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum082 (mem189 Elkies28.K28Q051.datum082 hm1) ⟨37899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum083 (mem189 Elkies28.K28Q051.datum083 hm2) ⟨37900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139975

namespace Row139976
local instance : Fact (Nat.Prime 453641) := ⟨Elkies28.K28Q051.datum089.prime⟩
noncomputable def split : SplitData 453641 where
  t0 := Elkies28.K28Q051.datum089.translatedRoot
  t1 := Elkies28.K28Q051.datum090.translatedRoot
  t2 := Elkies28.K28Q051.datum091.translatedRoot
  exponent := Elkies28.K28Q051.datum089.exponent
  root0 := Elkies28.K28Q051.datum089.root
  root1 := Elkies28.K28Q051.datum090.root
  root2 := Elkies28.K28Q051.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37906, by decide⟩ ⟨37907, by decide⟩ ⟨37908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139976) = [(37906, 2), (37907, 2), (37908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum089 (mem189 Elkies28.K28Q051.datum089 hm0) ⟨37906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum090 (mem189 Elkies28.K28Q051.datum090 hm1) ⟨37907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum091 (mem189 Elkies28.K28Q051.datum091 hm2) ⟨37908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139976

namespace Row139977
local instance : Fact (Nat.Prime 453707) := ⟨Elkies28.K28Q051.datum095.prime⟩
noncomputable def split : SplitData 453707 where
  t0 := Elkies28.K28Q051.datum095.translatedRoot
  t1 := Elkies28.K28Q051.datum096.translatedRoot
  t2 := Elkies28.K28Q051.datum097.translatedRoot
  exponent := Elkies28.K28Q051.datum095.exponent
  root0 := Elkies28.K28Q051.datum095.root
  root1 := Elkies28.K28Q051.datum096.root
  root2 := Elkies28.K28Q051.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37912, by decide⟩ ⟨37913, by decide⟩ ⟨37914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139977) = [(37912, 2), (37913, 2), (37914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum095 (mem189 Elkies28.K28Q051.datum095 hm0) ⟨37912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum096 (mem189 Elkies28.K28Q051.datum096 hm1) ⟨37913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum097 (mem189 Elkies28.K28Q051.datum097 hm2) ⟨37914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139977

namespace Row139978
local instance : Fact (Nat.Prime 453799) := ⟨Elkies28.K28Q051.datum101.prime⟩
noncomputable def split : SplitData 453799 where
  t0 := Elkies28.K28Q051.datum101.translatedRoot
  t1 := Elkies28.K28Q051.datum102.translatedRoot
  t2 := Elkies28.K28Q051.datum103.translatedRoot
  exponent := Elkies28.K28Q051.datum101.exponent
  root0 := Elkies28.K28Q051.datum101.root
  root1 := Elkies28.K28Q051.datum102.root
  root2 := Elkies28.K28Q051.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37918, by decide⟩ ⟨37919, by decide⟩ ⟨37920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139978) = [(37918, 2), (37919, 2), (37920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum101 (mem189 Elkies28.K28Q051.datum101 hm0) ⟨37918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum102 (mem189 Elkies28.K28Q051.datum102 hm1) ⟨37919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum103 (mem189 Elkies28.K28Q051.datum103 hm2) ⟨37920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139978

namespace Row139979
local instance : Fact (Nat.Prime 453851) := ⟨Elkies28.K28Q051.datum106.prime⟩
noncomputable def split : SplitData 453851 where
  t0 := Elkies28.K28Q051.datum106.translatedRoot
  t1 := Elkies28.K28Q051.datum107.translatedRoot
  t2 := Elkies28.K28Q051.datum108.translatedRoot
  exponent := Elkies28.K28Q051.datum106.exponent
  root0 := Elkies28.K28Q051.datum106.root
  root1 := Elkies28.K28Q051.datum107.root
  root2 := Elkies28.K28Q051.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37923, by decide⟩ ⟨37924, by decide⟩ ⟨37925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139979) = [(37923, 2), (37924, 2), (37925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum106 (mem189 Elkies28.K28Q051.datum106 hm0) ⟨37923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum107 (mem189 Elkies28.K28Q051.datum107 hm1) ⟨37924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum108 (mem189 Elkies28.K28Q051.datum108 hm2) ⟨37925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139979

namespace Row139980
local instance : Fact (Nat.Prime 453913) := ⟨Elkies28.K28Q051.datum111.prime⟩
noncomputable def split : SplitData 453913 where
  t0 := Elkies28.K28Q051.datum111.translatedRoot
  t1 := Elkies28.K28Q051.datum112.translatedRoot
  t2 := Elkies28.K28Q051.datum113.translatedRoot
  exponent := Elkies28.K28Q051.datum111.exponent
  root0 := Elkies28.K28Q051.datum111.root
  root1 := Elkies28.K28Q051.datum112.root
  root2 := Elkies28.K28Q051.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37928, by decide⟩ ⟨37929, by decide⟩ ⟨37930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139980) = [(37928, 2), (37929, 2), (37930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum111 (mem189 Elkies28.K28Q051.datum111 hm0) ⟨37928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum112 (mem189 Elkies28.K28Q051.datum112 hm1) ⟨37929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum113 (mem189 Elkies28.K28Q051.datum113 hm2) ⟨37930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139980

namespace Row139981
local instance : Fact (Nat.Prime 453977) := ⟨Elkies28.K28Q051.datum117.prime⟩
noncomputable def split : SplitData 453977 where
  t0 := Elkies28.K28Q051.datum117.translatedRoot
  t1 := Elkies28.K28Q051.datum118.translatedRoot
  t2 := Elkies28.K28Q051.datum119.translatedRoot
  exponent := Elkies28.K28Q051.datum117.exponent
  root0 := Elkies28.K28Q051.datum117.root
  root1 := Elkies28.K28Q051.datum118.root
  root2 := Elkies28.K28Q051.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37934, by decide⟩ ⟨37935, by decide⟩ ⟨37936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139981) = [(37934, 2), (37935, 2), (37936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum117 (mem189 Elkies28.K28Q051.datum117 hm0) ⟨37934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum118 (mem189 Elkies28.K28Q051.datum118 hm1) ⟨37935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum119 (mem189 Elkies28.K28Q051.datum119 hm2) ⟨37936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139981

namespace Row139982
local instance : Fact (Nat.Prime 453983) := ⟨Elkies28.K28Q051.datum120.prime⟩
noncomputable def split : SplitData 453983 where
  t0 := Elkies28.K28Q051.datum120.translatedRoot
  t1 := Elkies28.K28Q051.datum121.translatedRoot
  t2 := Elkies28.K28Q051.datum122.translatedRoot
  exponent := Elkies28.K28Q051.datum120.exponent
  root0 := Elkies28.K28Q051.datum120.root
  root1 := Elkies28.K28Q051.datum121.root
  root2 := Elkies28.K28Q051.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37937, by decide⟩ ⟨37938, by decide⟩ ⟨37939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139982) = [(37937, 2), (37938, 2), (37939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum120 (mem189 Elkies28.K28Q051.datum120 hm0) ⟨37937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum121 (mem189 Elkies28.K28Q051.datum121 hm1) ⟨37938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum122 (mem189 Elkies28.K28Q051.datum122 hm2) ⟨37939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139982

namespace Row139983
local instance : Fact (Nat.Prime 454039) := ⟨Elkies28.K28Q051.datum127.prime⟩
noncomputable def split : SplitData 454039 where
  t0 := Elkies28.K28Q051.datum127.translatedRoot
  t1 := Elkies28.K28Q051.datum128.translatedRoot
  t2 := Elkies28.K28Q051.datum129.translatedRoot
  exponent := Elkies28.K28Q051.datum127.exponent
  root0 := Elkies28.K28Q051.datum127.root
  root1 := Elkies28.K28Q051.datum128.root
  root2 := Elkies28.K28Q051.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37944, by decide⟩ ⟨37945, by decide⟩ ⟨37946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139983) = [(37944, 2), (37945, 2), (37946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum127 (mem189 Elkies28.K28Q051.datum127 hm0) ⟨37944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum128 (mem189 Elkies28.K28Q051.datum128 hm1) ⟨37945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum129 (mem189 Elkies28.K28Q051.datum129 hm2) ⟨37946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139983

namespace Row139984
local instance : Fact (Nat.Prime 454061) := ⟨Elkies28.K28Q051.datum130.prime⟩
noncomputable def split : SplitData 454061 where
  t0 := Elkies28.K28Q051.datum130.translatedRoot
  t1 := Elkies28.K28Q051.datum131.translatedRoot
  t2 := Elkies28.K28Q051.datum132.translatedRoot
  exponent := Elkies28.K28Q051.datum130.exponent
  root0 := Elkies28.K28Q051.datum130.root
  root1 := Elkies28.K28Q051.datum131.root
  root2 := Elkies28.K28Q051.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37947, by decide⟩ ⟨37948, by decide⟩ ⟨37949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139984) = [(37947, 2), (37948, 2), (37949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum130 (mem189 Elkies28.K28Q051.datum130 hm0) ⟨37947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum131 (mem189 Elkies28.K28Q051.datum131 hm1) ⟨37948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum132 (mem189 Elkies28.K28Q051.datum132 hm2) ⟨37949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139984

namespace Row139985
local instance : Fact (Nat.Prime 454141) := ⟨Elkies28.K28Q051.datum136.prime⟩
noncomputable def split : SplitData 454141 where
  t0 := Elkies28.K28Q051.datum136.translatedRoot
  t1 := Elkies28.K28Q051.datum137.translatedRoot
  t2 := Elkies28.K28Q051.datum138.translatedRoot
  exponent := Elkies28.K28Q051.datum136.exponent
  root0 := Elkies28.K28Q051.datum136.root
  root1 := Elkies28.K28Q051.datum137.root
  root2 := Elkies28.K28Q051.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37953, by decide⟩ ⟨37954, by decide⟩ ⟨37955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139985) = [(37953, 2), (37954, 2), (37955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum136 (mem189 Elkies28.K28Q051.datum136 hm0) ⟨37953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum137 (mem189 Elkies28.K28Q051.datum137 hm1) ⟨37954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum138 (mem189 Elkies28.K28Q051.datum138 hm2) ⟨37955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139985

namespace Row139986
local instance : Fact (Nat.Prime 454229) := ⟨Elkies28.K28Q051.datum141.prime⟩
noncomputable def split : SplitData 454229 where
  t0 := Elkies28.K28Q051.datum141.translatedRoot
  t1 := Elkies28.K28Q051.datum142.translatedRoot
  t2 := Elkies28.K28Q051.datum143.translatedRoot
  exponent := Elkies28.K28Q051.datum141.exponent
  root0 := Elkies28.K28Q051.datum141.root
  root1 := Elkies28.K28Q051.datum142.root
  root2 := Elkies28.K28Q051.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37958, by decide⟩ ⟨37959, by decide⟩ ⟨37960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139986) = [(37958, 2), (37959, 2), (37960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum141 (mem189 Elkies28.K28Q051.datum141 hm0) ⟨37958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum142 (mem189 Elkies28.K28Q051.datum142 hm1) ⟨37959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum143 (mem189 Elkies28.K28Q051.datum143 hm2) ⟨37960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139986

namespace Row139987
local instance : Fact (Nat.Prime 454379) := ⟨Elkies28.K28Q051.datum151.prime⟩
noncomputable def split : SplitData 454379 where
  t0 := Elkies28.K28Q051.datum151.translatedRoot
  t1 := Elkies28.K28Q051.datum152.translatedRoot
  t2 := Elkies28.K28Q051.datum153.translatedRoot
  exponent := Elkies28.K28Q051.datum151.exponent
  root0 := Elkies28.K28Q051.datum151.root
  root1 := Elkies28.K28Q051.datum152.root
  root2 := Elkies28.K28Q051.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37968, by decide⟩ ⟨37969, by decide⟩ ⟨37970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139987) = [(37968, 2), (37969, 2), (37970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum151 (mem189 Elkies28.K28Q051.datum151 hm0) ⟨37968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum152 (mem189 Elkies28.K28Q051.datum152 hm1) ⟨37969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum153 (mem189 Elkies28.K28Q051.datum153 hm2) ⟨37970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139987

namespace Row139988
local instance : Fact (Nat.Prime 454507) := ⟨Elkies28.K28Q051.datum157.prime⟩
noncomputable def split : SplitData 454507 where
  t0 := Elkies28.K28Q051.datum157.translatedRoot
  t1 := Elkies28.K28Q051.datum158.translatedRoot
  t2 := Elkies28.K28Q051.datum159.translatedRoot
  exponent := Elkies28.K28Q051.datum157.exponent
  root0 := Elkies28.K28Q051.datum157.root
  root1 := Elkies28.K28Q051.datum158.root
  root2 := Elkies28.K28Q051.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37974, by decide⟩ ⟨37975, by decide⟩ ⟨37976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139988) = [(37974, 2), (37975, 2), (37976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum157 (mem189 Elkies28.K28Q051.datum157 hm0) ⟨37974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum158 (mem189 Elkies28.K28Q051.datum158 hm1) ⟨37975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum159 (mem189 Elkies28.K28Q051.datum159 hm2) ⟨37976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139988

namespace Row139989
local instance : Fact (Nat.Prime 454609) := ⟨Elkies28.K28Q051.datum164.prime⟩
noncomputable def split : SplitData 454609 where
  t0 := Elkies28.K28Q051.datum164.translatedRoot
  t1 := Elkies28.K28Q051.datum165.translatedRoot
  t2 := Elkies28.K28Q051.datum166.translatedRoot
  exponent := Elkies28.K28Q051.datum164.exponent
  root0 := Elkies28.K28Q051.datum164.root
  root1 := Elkies28.K28Q051.datum165.root
  root2 := Elkies28.K28Q051.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37981, by decide⟩ ⟨37982, by decide⟩ ⟨37983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139989) = [(37981, 2), (37982, 2), (37983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum164 (mem189 Elkies28.K28Q051.datum164 hm0) ⟨37981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum165 (mem189 Elkies28.K28Q051.datum165 hm1) ⟨37982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum166 (mem189 Elkies28.K28Q051.datum166 hm2) ⟨37983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139989

namespace Row139990
local instance : Fact (Nat.Prime 454673) := ⟨Elkies28.K28Q051.datum169.prime⟩
noncomputable def split : SplitData 454673 where
  t0 := Elkies28.K28Q051.datum169.translatedRoot
  t1 := Elkies28.K28Q051.datum170.translatedRoot
  t2 := Elkies28.K28Q051.datum171.translatedRoot
  exponent := Elkies28.K28Q051.datum169.exponent
  root0 := Elkies28.K28Q051.datum169.root
  root1 := Elkies28.K28Q051.datum170.root
  root2 := Elkies28.K28Q051.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37986, by decide⟩ ⟨37987, by decide⟩ ⟨37988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139990) = [(37986, 2), (37987, 2), (37988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum169 (mem189 Elkies28.K28Q051.datum169 hm0) ⟨37986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum170 (mem189 Elkies28.K28Q051.datum170 hm1) ⟨37987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum171 (mem189 Elkies28.K28Q051.datum171 hm2) ⟨37988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139990

namespace Row139991
local instance : Fact (Nat.Prime 454721) := ⟨Elkies28.K28Q051.datum174.prime⟩
noncomputable def split : SplitData 454721 where
  t0 := Elkies28.K28Q051.datum174.translatedRoot
  t1 := Elkies28.K28Q051.datum175.translatedRoot
  t2 := Elkies28.K28Q051.datum176.translatedRoot
  exponent := Elkies28.K28Q051.datum174.exponent
  root0 := Elkies28.K28Q051.datum174.root
  root1 := Elkies28.K28Q051.datum175.root
  root2 := Elkies28.K28Q051.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37991, by decide⟩ ⟨37992, by decide⟩ ⟨37993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139991) = [(37991, 2), (37992, 2), (37993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ Elkies28.K28C189.rawData := by simp [Elkies28.K28C189.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum174 (mem189 Elkies28.K28Q051.datum174 hm0) ⟨37991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum175 (mem189 Elkies28.K28Q051.datum175 hm1) ⟨37992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum176 (mem189 Elkies28.K28Q051.datum176 hm2) ⟨37993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139991

namespace Row139992
local instance : Fact (Nat.Prime 455003) := ⟨Elkies28.K28Q051.datum189.prime⟩
noncomputable def split : SplitData 455003 where
  t0 := Elkies28.K28Q051.datum189.translatedRoot
  t1 := Elkies28.K28Q051.datum190.translatedRoot
  t2 := Elkies28.K28Q051.datum191.translatedRoot
  exponent := Elkies28.K28Q051.datum189.exponent
  root0 := Elkies28.K28Q051.datum189.root
  root1 := Elkies28.K28Q051.datum190.root
  root2 := Elkies28.K28Q051.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38006, by decide⟩ ⟨38007, by decide⟩ ⟨38008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139992) = [(38006, 2), (38007, 2), (38008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum189 (mem190 Elkies28.K28Q051.datum189 hm0) ⟨38006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum190 (mem190 Elkies28.K28Q051.datum190 hm1) ⟨38007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum191 (mem190 Elkies28.K28Q051.datum191 hm2) ⟨38008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139992

namespace Row139993
local instance : Fact (Nat.Prime 455227) := ⟨Elkies28.K28Q051.datum203.prime⟩
noncomputable def split : SplitData 455227 where
  t0 := Elkies28.K28Q051.datum203.translatedRoot
  t1 := Elkies28.K28Q051.datum204.translatedRoot
  t2 := Elkies28.K28Q051.datum205.translatedRoot
  exponent := Elkies28.K28Q051.datum203.exponent
  root0 := Elkies28.K28Q051.datum203.root
  root1 := Elkies28.K28Q051.datum204.root
  root2 := Elkies28.K28Q051.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38020, by decide⟩ ⟨38021, by decide⟩ ⟨38022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139993) = [(38020, 2), (38021, 2), (38022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum203 (mem190 Elkies28.K28Q051.datum203 hm0) ⟨38020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum204 (mem190 Elkies28.K28Q051.datum204 hm1) ⟨38021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum205 (mem190 Elkies28.K28Q051.datum205 hm2) ⟨38022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139993

namespace Row139994
local instance : Fact (Nat.Prime 455317) := ⟨Elkies28.K28Q051.datum211.prime⟩
noncomputable def split : SplitData 455317 where
  t0 := Elkies28.K28Q051.datum211.translatedRoot
  t1 := Elkies28.K28Q051.datum212.translatedRoot
  t2 := Elkies28.K28Q051.datum213.translatedRoot
  exponent := Elkies28.K28Q051.datum211.exponent
  root0 := Elkies28.K28Q051.datum211.root
  root1 := Elkies28.K28Q051.datum212.root
  root2 := Elkies28.K28Q051.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38028, by decide⟩ ⟨38029, by decide⟩ ⟨38030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139994) = [(38028, 2), (38029, 2), (38030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum211 (mem190 Elkies28.K28Q051.datum211 hm0) ⟨38028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum212 (mem190 Elkies28.K28Q051.datum212 hm1) ⟨38029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum213 (mem190 Elkies28.K28Q051.datum213 hm2) ⟨38030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139994

namespace Row139995
local instance : Fact (Nat.Prime 455341) := ⟨Elkies28.K28Q051.datum216.prime⟩
noncomputable def split : SplitData 455341 where
  t0 := Elkies28.K28Q051.datum216.translatedRoot
  t1 := Elkies28.K28Q051.datum217.translatedRoot
  t2 := Elkies28.K28Q051.datum218.translatedRoot
  exponent := Elkies28.K28Q051.datum216.exponent
  root0 := Elkies28.K28Q051.datum216.root
  root1 := Elkies28.K28Q051.datum217.root
  root2 := Elkies28.K28Q051.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38033, by decide⟩ ⟨38034, by decide⟩ ⟨38035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139995) = [(38033, 2), (38034, 2), (38035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum216 (mem190 Elkies28.K28Q051.datum216 hm0) ⟨38033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum217 (mem190 Elkies28.K28Q051.datum217 hm1) ⟨38034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum218 (mem190 Elkies28.K28Q051.datum218 hm2) ⟨38035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139995

namespace Row139996
local instance : Fact (Nat.Prime 455431) := ⟨Elkies28.K28Q051.datum221.prime⟩
noncomputable def split : SplitData 455431 where
  t0 := Elkies28.K28Q051.datum221.translatedRoot
  t1 := Elkies28.K28Q051.datum222.translatedRoot
  t2 := Elkies28.K28Q051.datum223.translatedRoot
  exponent := Elkies28.K28Q051.datum221.exponent
  root0 := Elkies28.K28Q051.datum221.root
  root1 := Elkies28.K28Q051.datum222.root
  root2 := Elkies28.K28Q051.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38038, by decide⟩ ⟨38039, by decide⟩ ⟨38040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139996) = [(38038, 2), (38039, 2), (38040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum221 (mem190 Elkies28.K28Q051.datum221 hm0) ⟨38038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum222 (mem190 Elkies28.K28Q051.datum222 hm1) ⟨38039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum223 (mem190 Elkies28.K28Q051.datum223 hm2) ⟨38040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139996

namespace Row139997
local instance : Fact (Nat.Prime 455513) := ⟨Elkies28.K28Q051.datum229.prime⟩
noncomputable def split : SplitData 455513 where
  t0 := Elkies28.K28Q051.datum229.translatedRoot
  t1 := Elkies28.K28Q051.datum230.translatedRoot
  t2 := Elkies28.K28Q051.datum231.translatedRoot
  exponent := Elkies28.K28Q051.datum229.exponent
  root0 := Elkies28.K28Q051.datum229.root
  root1 := Elkies28.K28Q051.datum230.root
  root2 := Elkies28.K28Q051.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38046, by decide⟩ ⟨38047, by decide⟩ ⟨38048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139997) = [(38046, 2), (38047, 2), (38048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum229 (mem190 Elkies28.K28Q051.datum229 hm0) ⟨38046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum230 (mem190 Elkies28.K28Q051.datum230 hm1) ⟨38047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum231 (mem190 Elkies28.K28Q051.datum231 hm2) ⟨38048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139997

namespace Row139998
local instance : Fact (Nat.Prime 455579) := ⟨Elkies28.K28Q051.datum236.prime⟩
noncomputable def split : SplitData 455579 where
  t0 := Elkies28.K28Q051.datum236.translatedRoot
  t1 := Elkies28.K28Q051.datum237.translatedRoot
  t2 := Elkies28.K28Q051.datum238.translatedRoot
  exponent := Elkies28.K28Q051.datum236.exponent
  root0 := Elkies28.K28Q051.datum236.root
  root1 := Elkies28.K28Q051.datum237.root
  root2 := Elkies28.K28Q051.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38053, by decide⟩ ⟨38054, by decide⟩ ⟨38055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139998) = [(38053, 2), (38054, 2), (38055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum236 (mem190 Elkies28.K28Q051.datum236 hm0) ⟨38053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum237 (mem190 Elkies28.K28Q051.datum237 hm1) ⟨38054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum238 (mem190 Elkies28.K28Q051.datum238 hm2) ⟨38055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139998

namespace Row139999
local instance : Fact (Nat.Prime 455899) := ⟨Elkies28.K28Q051.datum249.prime⟩
noncomputable def split : SplitData 455899 where
  t0 := Elkies28.K28Q051.datum249.translatedRoot
  t1 := Elkies28.K28Q051.datum250.translatedRoot
  t2 := Elkies28.K28Q051.datum251.translatedRoot
  exponent := Elkies28.K28Q051.datum249.exponent
  root0 := Elkies28.K28Q051.datum249.root
  root1 := Elkies28.K28Q051.datum250.root
  root2 := Elkies28.K28Q051.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38066, by decide⟩ ⟨38067, by decide⟩ ⟨38068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139999) = [(38066, 2), (38067, 2), (38068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum249 (mem190 Elkies28.K28Q051.datum249 hm0) ⟨38066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum250 (mem190 Elkies28.K28Q051.datum250 hm1) ⟨38067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum251 (mem190 Elkies28.K28Q051.datum251 hm2) ⟨38068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139999

namespace Row140000
local instance : Fact (Nat.Prime 455993) := ⟨Elkies28.K28Q051.datum254.prime⟩
noncomputable def split : SplitData 455993 where
  t0 := Elkies28.K28Q051.datum254.translatedRoot
  t1 := Elkies28.K28Q051.datum255.translatedRoot
  t2 := Elkies28.K28Q051.datum256.translatedRoot
  exponent := Elkies28.K28Q051.datum254.exponent
  root0 := Elkies28.K28Q051.datum254.root
  root1 := Elkies28.K28Q051.datum255.root
  root2 := Elkies28.K28Q051.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38071, by decide⟩ ⟨38072, by decide⟩ ⟨38073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140000) = [(38071, 2), (38072, 2), (38073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum254 (mem190 Elkies28.K28Q051.datum254 hm0) ⟨38071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum255 (mem190 Elkies28.K28Q051.datum255 hm1) ⟨38072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum256 (mem190 Elkies28.K28Q051.datum256 hm2) ⟨38073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140000

namespace Row140001
local instance : Fact (Nat.Prime 456151) := ⟨Elkies28.K28Q051.datum264.prime⟩
noncomputable def split : SplitData 456151 where
  t0 := Elkies28.K28Q051.datum264.translatedRoot
  t1 := Elkies28.K28Q051.datum265.translatedRoot
  t2 := Elkies28.K28Q051.datum266.translatedRoot
  exponent := Elkies28.K28Q051.datum264.exponent
  root0 := Elkies28.K28Q051.datum264.root
  root1 := Elkies28.K28Q051.datum265.root
  root2 := Elkies28.K28Q051.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38081, by decide⟩ ⟨38082, by decide⟩ ⟨38083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140001) = [(38081, 2), (38082, 2), (38083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum264 (mem190 Elkies28.K28Q051.datum264 hm0) ⟨38081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum265 (mem190 Elkies28.K28Q051.datum265 hm1) ⟨38082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum266 (mem190 Elkies28.K28Q051.datum266 hm2) ⟨38083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140001

namespace Row140002
local instance : Fact (Nat.Prime 456193) := ⟨Elkies28.K28Q051.datum267.prime⟩
noncomputable def split : SplitData 456193 where
  t0 := Elkies28.K28Q051.datum267.translatedRoot
  t1 := Elkies28.K28Q051.datum268.translatedRoot
  t2 := Elkies28.K28Q051.datum269.translatedRoot
  exponent := Elkies28.K28Q051.datum267.exponent
  root0 := Elkies28.K28Q051.datum267.root
  root1 := Elkies28.K28Q051.datum268.root
  root2 := Elkies28.K28Q051.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38084, by decide⟩ ⟨38085, by decide⟩ ⟨38086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140002) = [(38084, 2), (38085, 2), (38086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum267 (mem190 Elkies28.K28Q051.datum267 hm0) ⟨38084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum268 (mem190 Elkies28.K28Q051.datum268 hm1) ⟨38085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum269 (mem190 Elkies28.K28Q051.datum269 hm2) ⟨38086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140002

namespace Row140003
local instance : Fact (Nat.Prime 456233) := ⟨Elkies28.K28Q051.datum270.prime⟩
noncomputable def split : SplitData 456233 where
  t0 := Elkies28.K28Q051.datum270.translatedRoot
  t1 := Elkies28.K28Q051.datum271.translatedRoot
  t2 := Elkies28.K28Q051.datum272.translatedRoot
  exponent := Elkies28.K28Q051.datum270.exponent
  root0 := Elkies28.K28Q051.datum270.root
  root1 := Elkies28.K28Q051.datum271.root
  root2 := Elkies28.K28Q051.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38087, by decide⟩ ⟨38088, by decide⟩ ⟨38089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140003) = [(38087, 2), (38088, 2), (38089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum270 (mem190 Elkies28.K28Q051.datum270 hm0) ⟨38087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum271 (mem190 Elkies28.K28Q051.datum271 hm1) ⟨38088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum272 (mem190 Elkies28.K28Q051.datum272 hm2) ⟨38089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140003

namespace Row140004
local instance : Fact (Nat.Prime 456241) := ⟨Elkies28.K28Q051.datum273.prime⟩
noncomputable def split : SplitData 456241 where
  t0 := Elkies28.K28Q051.datum273.translatedRoot
  t1 := Elkies28.K28Q051.datum274.translatedRoot
  t2 := Elkies28.K28Q051.datum275.translatedRoot
  exponent := Elkies28.K28Q051.datum273.exponent
  root0 := Elkies28.K28Q051.datum273.root
  root1 := Elkies28.K28Q051.datum274.root
  root2 := Elkies28.K28Q051.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38090, by decide⟩ ⟨38091, by decide⟩ ⟨38092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140004) = [(38090, 2), (38091, 2), (38092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum273 (mem190 Elkies28.K28Q051.datum273 hm0) ⟨38090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum274 (mem190 Elkies28.K28Q051.datum274 hm1) ⟨38091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum275 (mem190 Elkies28.K28Q051.datum275 hm2) ⟨38092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140004

namespace Row140005
local instance : Fact (Nat.Prime 456283) := ⟨Elkies28.K28Q051.datum276.prime⟩
noncomputable def split : SplitData 456283 where
  t0 := Elkies28.K28Q051.datum276.translatedRoot
  t1 := Elkies28.K28Q051.datum277.translatedRoot
  t2 := Elkies28.K28Q051.datum278.translatedRoot
  exponent := Elkies28.K28Q051.datum276.exponent
  root0 := Elkies28.K28Q051.datum276.root
  root1 := Elkies28.K28Q051.datum277.root
  root2 := Elkies28.K28Q051.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38093, by decide⟩ ⟨38094, by decide⟩ ⟨38095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140005) = [(38093, 2), (38094, 2), (38095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum276 (mem190 Elkies28.K28Q051.datum276 hm0) ⟨38093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum277 (mem190 Elkies28.K28Q051.datum277 hm1) ⟨38094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum278 (mem190 Elkies28.K28Q051.datum278 hm2) ⟨38095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140005

namespace Row140006
local instance : Fact (Nat.Prime 456409) := ⟨Elkies28.K28Q051.datum284.prime⟩
noncomputable def split : SplitData 456409 where
  t0 := Elkies28.K28Q051.datum284.translatedRoot
  t1 := Elkies28.K28Q051.datum285.translatedRoot
  t2 := Elkies28.K28Q051.datum286.translatedRoot
  exponent := Elkies28.K28Q051.datum284.exponent
  root0 := Elkies28.K28Q051.datum284.root
  root1 := Elkies28.K28Q051.datum285.root
  root2 := Elkies28.K28Q051.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38101, by decide⟩ ⟨38102, by decide⟩ ⟨38103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140006) = [(38101, 2), (38102, 2), (38103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum284 (mem190 Elkies28.K28Q051.datum284 hm0) ⟨38101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum285 (mem190 Elkies28.K28Q051.datum285 hm1) ⟨38102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum286 (mem190 Elkies28.K28Q051.datum286 hm2) ⟨38103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140006

namespace Row140007
local instance : Fact (Nat.Prime 456439) := ⟨Elkies28.K28Q051.datum288.prime⟩
noncomputable def split : SplitData 456439 where
  t0 := Elkies28.K28Q051.datum288.translatedRoot
  t1 := Elkies28.K28Q051.datum289.translatedRoot
  t2 := Elkies28.K28Q051.datum290.translatedRoot
  exponent := Elkies28.K28Q051.datum288.exponent
  root0 := Elkies28.K28Q051.datum288.root
  root1 := Elkies28.K28Q051.datum289.root
  root2 := Elkies28.K28Q051.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38105, by decide⟩ ⟨38106, by decide⟩ ⟨38107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140007) = [(38105, 2), (38106, 2), (38107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum288 (mem190 Elkies28.K28Q051.datum288 hm0) ⟨38105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum289 (mem190 Elkies28.K28Q051.datum289 hm1) ⟨38106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum290 (mem190 Elkies28.K28Q051.datum290 hm2) ⟨38107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140007

namespace Row140008
local instance : Fact (Nat.Prime 456461) := ⟨Elkies28.K28Q051.datum291.prime⟩
noncomputable def split : SplitData 456461 where
  t0 := Elkies28.K28Q051.datum291.translatedRoot
  t1 := Elkies28.K28Q051.datum292.translatedRoot
  t2 := Elkies28.K28Q051.datum293.translatedRoot
  exponent := Elkies28.K28Q051.datum291.exponent
  root0 := Elkies28.K28Q051.datum291.root
  root1 := Elkies28.K28Q051.datum292.root
  root2 := Elkies28.K28Q051.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38108, by decide⟩ ⟨38109, by decide⟩ ⟨38110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140008) = [(38108, 2), (38109, 2), (38110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum291 (mem190 Elkies28.K28Q051.datum291 hm0) ⟨38108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum292 (mem190 Elkies28.K28Q051.datum292 hm1) ⟨38109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum293 (mem190 Elkies28.K28Q051.datum293 hm2) ⟨38110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140008

namespace Row140009
local instance : Fact (Nat.Prime 456529) := ⟨Elkies28.K28Q051.datum296.prime⟩
noncomputable def split : SplitData 456529 where
  t0 := Elkies28.K28Q051.datum296.translatedRoot
  t1 := Elkies28.K28Q051.datum297.translatedRoot
  t2 := Elkies28.K28Q051.datum298.translatedRoot
  exponent := Elkies28.K28Q051.datum296.exponent
  root0 := Elkies28.K28Q051.datum296.root
  root1 := Elkies28.K28Q051.datum297.root
  root2 := Elkies28.K28Q051.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38113, by decide⟩ ⟨38114, by decide⟩ ⟨38115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140009) = [(38113, 2), (38114, 2), (38115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum296 (mem190 Elkies28.K28Q051.datum296 hm0) ⟨38113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum297 (mem190 Elkies28.K28Q051.datum297 hm1) ⟨38114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum298 (mem190 Elkies28.K28Q051.datum298 hm2) ⟨38115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140009

namespace Row140010
local instance : Fact (Nat.Prime 456553) := ⟨Elkies28.K28Q051.datum299.prime⟩
noncomputable def split : SplitData 456553 where
  t0 := Elkies28.K28Q051.datum299.translatedRoot
  t1 := Elkies28.K28Q051.datum300.translatedRoot
  t2 := Elkies28.K28Q051.datum301.translatedRoot
  exponent := Elkies28.K28Q051.datum299.exponent
  root0 := Elkies28.K28Q051.datum299.root
  root1 := Elkies28.K28Q051.datum300.root
  root2 := Elkies28.K28Q051.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38116, by decide⟩ ⟨38117, by decide⟩ ⟨38118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140010) = [(38116, 2), (38117, 2), (38118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum299 (mem190 Elkies28.K28Q051.datum299 hm0) ⟨38116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum300 (mem190 Elkies28.K28Q051.datum300 hm1) ⟨38117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum301 (mem190 Elkies28.K28Q051.datum301 hm2) ⟨38118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140010

namespace Row140011
local instance : Fact (Nat.Prime 456623) := ⟨Elkies28.K28Q051.datum307.prime⟩
noncomputable def split : SplitData 456623 where
  t0 := Elkies28.K28Q051.datum307.translatedRoot
  t1 := Elkies28.K28Q051.datum308.translatedRoot
  t2 := Elkies28.K28Q051.datum309.translatedRoot
  exponent := Elkies28.K28Q051.datum307.exponent
  root0 := Elkies28.K28Q051.datum307.root
  root1 := Elkies28.K28Q051.datum308.root
  root2 := Elkies28.K28Q051.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38124, by decide⟩ ⟨38125, by decide⟩ ⟨38126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140011) = [(38124, 2), (38125, 2), (38126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum307 (mem190 Elkies28.K28Q051.datum307 hm0) ⟨38124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum308 (mem190 Elkies28.K28Q051.datum308 hm1) ⟨38125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum309 (mem190 Elkies28.K28Q051.datum309 hm2) ⟨38126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140011

namespace Row140012
local instance : Fact (Nat.Prime 456763) := ⟨Elkies28.K28Q051.datum315.prime⟩
noncomputable def split : SplitData 456763 where
  t0 := Elkies28.K28Q051.datum315.translatedRoot
  t1 := Elkies28.K28Q051.datum316.translatedRoot
  t2 := Elkies28.K28Q051.datum317.translatedRoot
  exponent := Elkies28.K28Q051.datum315.exponent
  root0 := Elkies28.K28Q051.datum315.root
  root1 := Elkies28.K28Q051.datum316.root
  root2 := Elkies28.K28Q051.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38132, by decide⟩ ⟨38133, by decide⟩ ⟨38134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140012) = [(38132, 2), (38133, 2), (38134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum315 (mem190 Elkies28.K28Q051.datum315 hm0) ⟨38132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum316 (mem190 Elkies28.K28Q051.datum316 hm1) ⟨38133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum317 (mem190 Elkies28.K28Q051.datum317 hm2) ⟨38134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140012

namespace Row140013
local instance : Fact (Nat.Prime 456769) := ⟨Elkies28.K28Q051.datum318.prime⟩
noncomputable def split : SplitData 456769 where
  t0 := Elkies28.K28Q051.datum318.translatedRoot
  t1 := Elkies28.K28Q051.datum319.translatedRoot
  t2 := Elkies28.K28Q051.datum320.translatedRoot
  exponent := Elkies28.K28Q051.datum318.exponent
  root0 := Elkies28.K28Q051.datum318.root
  root1 := Elkies28.K28Q051.datum319.root
  root2 := Elkies28.K28Q051.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38135, by decide⟩ ⟨38136, by decide⟩ ⟨38137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140013) = [(38135, 2), (38136, 2), (38137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum318 (mem190 Elkies28.K28Q051.datum318 hm0) ⟨38135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum319 (mem190 Elkies28.K28Q051.datum319 hm1) ⟨38136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum320 (mem190 Elkies28.K28Q051.datum320 hm2) ⟨38137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140013

namespace Row140014
local instance : Fact (Nat.Prime 456991) := ⟨Elkies28.K28Q051.datum328.prime⟩
noncomputable def split : SplitData 456991 where
  t0 := Elkies28.K28Q051.datum328.translatedRoot
  t1 := Elkies28.K28Q051.datum329.translatedRoot
  t2 := Elkies28.K28Q051.datum330.translatedRoot
  exponent := Elkies28.K28Q051.datum328.exponent
  root0 := Elkies28.K28Q051.datum328.root
  root1 := Elkies28.K28Q051.datum329.root
  root2 := Elkies28.K28Q051.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38145, by decide⟩ ⟨38146, by decide⟩ ⟨38147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140014) = [(38145, 2), (38146, 2), (38147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum328 (mem190 Elkies28.K28Q051.datum328 hm0) ⟨38145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum329 (mem190 Elkies28.K28Q051.datum329 hm1) ⟨38146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum330 (mem190 Elkies28.K28Q051.datum330 hm2) ⟨38147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140014

namespace Row140015
local instance : Fact (Nat.Prime 457003) := ⟨Elkies28.K28Q051.datum331.prime⟩
noncomputable def split : SplitData 457003 where
  t0 := Elkies28.K28Q051.datum331.translatedRoot
  t1 := Elkies28.K28Q051.datum332.translatedRoot
  t2 := Elkies28.K28Q051.datum333.translatedRoot
  exponent := Elkies28.K28Q051.datum331.exponent
  root0 := Elkies28.K28Q051.datum331.root
  root1 := Elkies28.K28Q051.datum332.root
  root2 := Elkies28.K28Q051.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38148, by decide⟩ ⟨38149, by decide⟩ ⟨38150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140015) = [(38148, 2), (38149, 2), (38150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum331 (mem190 Elkies28.K28Q051.datum331 hm0) ⟨38148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum332 (mem190 Elkies28.K28Q051.datum332 hm1) ⟨38149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum333 (mem190 Elkies28.K28Q051.datum333 hm2) ⟨38150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140015

namespace Row140016
local instance : Fact (Nat.Prime 457091) := ⟨Elkies28.K28Q051.datum339.prime⟩
noncomputable def split : SplitData 457091 where
  t0 := Elkies28.K28Q051.datum339.translatedRoot
  t1 := Elkies28.K28Q051.datum340.translatedRoot
  t2 := Elkies28.K28Q051.datum341.translatedRoot
  exponent := Elkies28.K28Q051.datum339.exponent
  root0 := Elkies28.K28Q051.datum339.root
  root1 := Elkies28.K28Q051.datum340.root
  root2 := Elkies28.K28Q051.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38156, by decide⟩ ⟨38157, by decide⟩ ⟨38158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140016) = [(38156, 2), (38157, 2), (38158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum339 (mem190 Elkies28.K28Q051.datum339 hm0) ⟨38156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum340 (mem190 Elkies28.K28Q051.datum340 hm1) ⟨38157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum341 (mem190 Elkies28.K28Q051.datum341 hm2) ⟨38158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140016

namespace Row140017
local instance : Fact (Nat.Prime 457151) := ⟨Elkies28.K28Q051.datum345.prime⟩
noncomputable def split : SplitData 457151 where
  t0 := Elkies28.K28Q051.datum345.translatedRoot
  t1 := Elkies28.K28Q051.datum346.translatedRoot
  t2 := Elkies28.K28Q051.datum347.translatedRoot
  exponent := Elkies28.K28Q051.datum345.exponent
  root0 := Elkies28.K28Q051.datum345.root
  root1 := Elkies28.K28Q051.datum346.root
  root2 := Elkies28.K28Q051.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38162, by decide⟩ ⟨38163, by decide⟩ ⟨38164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140017) = [(38162, 2), (38163, 2), (38164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum345 (mem190 Elkies28.K28Q051.datum345 hm0) ⟨38162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum346 (mem190 Elkies28.K28Q051.datum346 hm1) ⟨38163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum347 (mem190 Elkies28.K28Q051.datum347 hm2) ⟨38164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140017

namespace Row140018
local instance : Fact (Nat.Prime 457189) := ⟨Elkies28.K28Q051.datum350.prime⟩
noncomputable def split : SplitData 457189 where
  t0 := Elkies28.K28Q051.datum350.translatedRoot
  t1 := Elkies28.K28Q051.datum351.translatedRoot
  t2 := Elkies28.K28Q051.datum352.translatedRoot
  exponent := Elkies28.K28Q051.datum350.exponent
  root0 := Elkies28.K28Q051.datum350.root
  root1 := Elkies28.K28Q051.datum351.root
  root2 := Elkies28.K28Q051.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38167, by decide⟩ ⟨38168, by decide⟩ ⟨38169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140018) = [(38167, 2), (38168, 2), (38169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum350 (mem190 Elkies28.K28Q051.datum350 hm0) ⟨38167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum351 (mem190 Elkies28.K28Q051.datum351 hm1) ⟨38168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum352 (mem190 Elkies28.K28Q051.datum352 hm2) ⟨38169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140018

namespace Row140019
local instance : Fact (Nat.Prime 457229) := ⟨Elkies28.K28Q051.datum354.prime⟩
noncomputable def split : SplitData 457229 where
  t0 := Elkies28.K28Q051.datum354.translatedRoot
  t1 := Elkies28.K28Q051.datum355.translatedRoot
  t2 := Elkies28.K28Q051.datum356.translatedRoot
  exponent := Elkies28.K28Q051.datum354.exponent
  root0 := Elkies28.K28Q051.datum354.root
  root1 := Elkies28.K28Q051.datum355.root
  root2 := Elkies28.K28Q051.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38171, by decide⟩ ⟨38172, by decide⟩ ⟨38173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140019) = [(38171, 2), (38172, 2), (38173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum354 (mem190 Elkies28.K28Q051.datum354 hm0) ⟨38171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum355 (mem190 Elkies28.K28Q051.datum355 hm1) ⟨38172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum356 (mem190 Elkies28.K28Q051.datum356 hm2) ⟨38173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140019

namespace Row140020
local instance : Fact (Nat.Prime 457271) := ⟨Elkies28.K28Q051.datum360.prime⟩
noncomputable def split : SplitData 457271 where
  t0 := Elkies28.K28Q051.datum360.translatedRoot
  t1 := Elkies28.K28Q051.datum361.translatedRoot
  t2 := Elkies28.K28Q051.datum362.translatedRoot
  exponent := Elkies28.K28Q051.datum360.exponent
  root0 := Elkies28.K28Q051.datum360.root
  root1 := Elkies28.K28Q051.datum361.root
  root2 := Elkies28.K28Q051.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38177, by decide⟩ ⟨38178, by decide⟩ ⟨38179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140020) = [(38177, 2), (38178, 2), (38179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum360 (mem190 Elkies28.K28Q051.datum360 hm0) ⟨38177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum361 (mem190 Elkies28.K28Q051.datum361 hm1) ⟨38178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum362 (mem190 Elkies28.K28Q051.datum362 hm2) ⟨38179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140020

namespace Row140021
local instance : Fact (Nat.Prime 457363) := ⟨Elkies28.K28Q051.datum367.prime⟩
noncomputable def split : SplitData 457363 where
  t0 := Elkies28.K28Q051.datum367.translatedRoot
  t1 := Elkies28.K28Q051.datum368.translatedRoot
  t2 := Elkies28.K28Q051.datum369.translatedRoot
  exponent := Elkies28.K28Q051.datum367.exponent
  root0 := Elkies28.K28Q051.datum367.root
  root1 := Elkies28.K28Q051.datum368.root
  root2 := Elkies28.K28Q051.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38184, by decide⟩ ⟨38185, by decide⟩ ⟨38186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140021) = [(38184, 2), (38185, 2), (38186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum367 (mem190 Elkies28.K28Q051.datum367 hm0) ⟨38184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum368 (mem190 Elkies28.K28Q051.datum368 hm1) ⟨38185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum369 (mem190 Elkies28.K28Q051.datum369 hm2) ⟨38186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140021

namespace Row140022
local instance : Fact (Nat.Prime 457393) := ⟨Elkies28.K28Q051.datum371.prime⟩
noncomputable def split : SplitData 457393 where
  t0 := Elkies28.K28Q051.datum371.translatedRoot
  t1 := Elkies28.K28Q051.datum372.translatedRoot
  t2 := Elkies28.K28Q051.datum373.translatedRoot
  exponent := Elkies28.K28Q051.datum371.exponent
  root0 := Elkies28.K28Q051.datum371.root
  root1 := Elkies28.K28Q051.datum372.root
  root2 := Elkies28.K28Q051.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38188, by decide⟩ ⟨38189, by decide⟩ ⟨38190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140022) = [(38188, 2), (38189, 2), (38190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum371 (mem190 Elkies28.K28Q051.datum371 hm0) ⟨38188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum372 (mem190 Elkies28.K28Q051.datum372 hm1) ⟨38189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum373 (mem190 Elkies28.K28Q051.datum373 hm2) ⟨38190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140022

namespace Row140023
local instance : Fact (Nat.Prime 457411) := ⟨Elkies28.K28Q051.datum375.prime⟩
noncomputable def split : SplitData 457411 where
  t0 := Elkies28.K28Q051.datum375.translatedRoot
  t1 := Elkies28.K28Q051.datum376.translatedRoot
  t2 := Elkies28.K28Q051.datum377.translatedRoot
  exponent := Elkies28.K28Q051.datum375.exponent
  root0 := Elkies28.K28Q051.datum375.root
  root1 := Elkies28.K28Q051.datum376.root
  root2 := Elkies28.K28Q051.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38192, by decide⟩ ⟨38193, by decide⟩ ⟨38194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140023) = [(38192, 2), (38193, 2), (38194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ Elkies28.K28C190.rawData := by simp [Elkies28.K28C190.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum375 (mem190 Elkies28.K28Q051.datum375 hm0) ⟨38192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum376 (mem190 Elkies28.K28Q051.datum376 hm1) ⟨38193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum377 (mem190 Elkies28.K28Q051.datum377 hm2) ⟨38194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140023

namespace Row140024
local instance : Fact (Nat.Prime 457553) := ⟨Elkies28.K28Q051.datum385.prime⟩
noncomputable def split : SplitData 457553 where
  t0 := Elkies28.K28Q051.datum385.translatedRoot
  t1 := Elkies28.K28Q051.datum386.translatedRoot
  t2 := Elkies28.K28Q051.datum387.translatedRoot
  exponent := Elkies28.K28Q051.datum385.exponent
  root0 := Elkies28.K28Q051.datum385.root
  root1 := Elkies28.K28Q051.datum386.root
  root2 := Elkies28.K28Q051.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38202, by decide⟩ ⟨38203, by decide⟩ ⟨38204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140024) = [(38202, 2), (38203, 2), (38204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum385 (mem191 Elkies28.K28Q051.datum385 hm0) ⟨38202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum386 (mem191 Elkies28.K28Q051.datum386 hm1) ⟨38203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum387 (mem191 Elkies28.K28Q051.datum387 hm2) ⟨38204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140024

namespace Row140025
local instance : Fact (Nat.Prime 457607) := ⟨Elkies28.K28Q051.datum389.prime⟩
noncomputable def split : SplitData 457607 where
  t0 := Elkies28.K28Q051.datum389.translatedRoot
  t1 := Elkies28.K28Q051.datum390.translatedRoot
  t2 := Elkies28.K28Q051.datum391.translatedRoot
  exponent := Elkies28.K28Q051.datum389.exponent
  root0 := Elkies28.K28Q051.datum389.root
  root1 := Elkies28.K28Q051.datum390.root
  root2 := Elkies28.K28Q051.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38206, by decide⟩ ⟨38207, by decide⟩ ⟨38208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140025) = [(38206, 2), (38207, 2), (38208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum389 (mem191 Elkies28.K28Q051.datum389 hm0) ⟨38206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum390 (mem191 Elkies28.K28Q051.datum390 hm1) ⟨38207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum391 (mem191 Elkies28.K28Q051.datum391 hm2) ⟨38208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140025

namespace Row140026
local instance : Fact (Nat.Prime 457679) := ⟨Elkies28.K28Q051.datum395.prime⟩
noncomputable def split : SplitData 457679 where
  t0 := Elkies28.K28Q051.datum395.translatedRoot
  t1 := Elkies28.K28Q051.datum396.translatedRoot
  t2 := Elkies28.K28Q051.datum397.translatedRoot
  exponent := Elkies28.K28Q051.datum395.exponent
  root0 := Elkies28.K28Q051.datum395.root
  root1 := Elkies28.K28Q051.datum396.root
  root2 := Elkies28.K28Q051.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38212, by decide⟩ ⟨38213, by decide⟩ ⟨38214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140026) = [(38212, 2), (38213, 2), (38214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum395 (mem191 Elkies28.K28Q051.datum395 hm0) ⟨38212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum396 (mem191 Elkies28.K28Q051.datum396 hm1) ⟨38213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q051.datum397 (mem191 Elkies28.K28Q051.datum397 hm2) ⟨38214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140026

namespace Row140027
local instance : Fact (Nat.Prime 457697) := ⟨Elkies28.K28Q051.datum399.prime⟩
noncomputable def split : SplitData 457697 where
  t0 := Elkies28.K28Q051.datum399.translatedRoot
  t1 := Elkies28.K28Q052.datum000.translatedRoot
  t2 := Elkies28.K28Q052.datum001.translatedRoot
  exponent := Elkies28.K28Q051.datum399.exponent
  root0 := Elkies28.K28Q051.datum399.root
  root1 := Elkies28.K28Q052.datum000.root
  root2 := Elkies28.K28Q052.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38216, by decide⟩ ⟨38217, by decide⟩ ⟨38218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140027) = [(38216, 2), (38217, 2), (38218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q051.datum399 (mem191 Elkies28.K28Q051.datum399 hm0) ⟨38216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum000 (mem191 Elkies28.K28Q052.datum000 hm1) ⟨38217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum001 (mem191 Elkies28.K28Q052.datum001 hm2) ⟨38218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140027

namespace Row140028
local instance : Fact (Nat.Prime 457739) := ⟨Elkies28.K28Q052.datum003.prime⟩
noncomputable def split : SplitData 457739 where
  t0 := Elkies28.K28Q052.datum003.translatedRoot
  t1 := Elkies28.K28Q052.datum004.translatedRoot
  t2 := Elkies28.K28Q052.datum005.translatedRoot
  exponent := Elkies28.K28Q052.datum003.exponent
  root0 := Elkies28.K28Q052.datum003.root
  root1 := Elkies28.K28Q052.datum004.root
  root2 := Elkies28.K28Q052.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38220, by decide⟩ ⟨38221, by decide⟩ ⟨38222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140028) = [(38220, 2), (38221, 2), (38222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum003 (mem191 Elkies28.K28Q052.datum003 hm0) ⟨38220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum004 (mem191 Elkies28.K28Q052.datum004 hm1) ⟨38221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum005 (mem191 Elkies28.K28Q052.datum005 hm2) ⟨38222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140028

namespace Row140029
local instance : Fact (Nat.Prime 457757) := ⟨Elkies28.K28Q052.datum006.prime⟩
noncomputable def split : SplitData 457757 where
  t0 := Elkies28.K28Q052.datum006.translatedRoot
  t1 := Elkies28.K28Q052.datum007.translatedRoot
  t2 := Elkies28.K28Q052.datum008.translatedRoot
  exponent := Elkies28.K28Q052.datum006.exponent
  root0 := Elkies28.K28Q052.datum006.root
  root1 := Elkies28.K28Q052.datum007.root
  root2 := Elkies28.K28Q052.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38223, by decide⟩ ⟨38224, by decide⟩ ⟨38225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140029) = [(38223, 2), (38224, 2), (38225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum006 (mem191 Elkies28.K28Q052.datum006 hm0) ⟨38223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum007 (mem191 Elkies28.K28Q052.datum007 hm1) ⟨38224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum008 (mem191 Elkies28.K28Q052.datum008 hm2) ⟨38225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140029

namespace Row140030
local instance : Fact (Nat.Prime 457799) := ⟨Elkies28.K28Q052.datum010.prime⟩
noncomputable def split : SplitData 457799 where
  t0 := Elkies28.K28Q052.datum010.translatedRoot
  t1 := Elkies28.K28Q052.datum011.translatedRoot
  t2 := Elkies28.K28Q052.datum012.translatedRoot
  exponent := Elkies28.K28Q052.datum010.exponent
  root0 := Elkies28.K28Q052.datum010.root
  root1 := Elkies28.K28Q052.datum011.root
  root2 := Elkies28.K28Q052.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38227, by decide⟩ ⟨38228, by decide⟩ ⟨38229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140030) = [(38227, 2), (38228, 2), (38229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum010 (mem191 Elkies28.K28Q052.datum010 hm0) ⟨38227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum011 (mem191 Elkies28.K28Q052.datum011 hm1) ⟨38228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum012 (mem191 Elkies28.K28Q052.datum012 hm2) ⟨38229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140030

namespace Row140031
local instance : Fact (Nat.Prime 458009) := ⟨Elkies28.K28Q052.datum020.prime⟩
noncomputable def split : SplitData 458009 where
  t0 := Elkies28.K28Q052.datum020.translatedRoot
  t1 := Elkies28.K28Q052.datum021.translatedRoot
  t2 := Elkies28.K28Q052.datum022.translatedRoot
  exponent := Elkies28.K28Q052.datum020.exponent
  root0 := Elkies28.K28Q052.datum020.root
  root1 := Elkies28.K28Q052.datum021.root
  root2 := Elkies28.K28Q052.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38237, by decide⟩ ⟨38238, by decide⟩ ⟨38239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140031) = [(38237, 2), (38238, 2), (38239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum020 (mem191 Elkies28.K28Q052.datum020 hm0) ⟨38237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum021 (mem191 Elkies28.K28Q052.datum021 hm1) ⟨38238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum022 (mem191 Elkies28.K28Q052.datum022 hm2) ⟨38239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140031

namespace Row140032
local instance : Fact (Nat.Prime 458189) := ⟨Elkies28.K28Q052.datum027.prime⟩
noncomputable def split : SplitData 458189 where
  t0 := Elkies28.K28Q052.datum027.translatedRoot
  t1 := Elkies28.K28Q052.datum028.translatedRoot
  t2 := Elkies28.K28Q052.datum029.translatedRoot
  exponent := Elkies28.K28Q052.datum027.exponent
  root0 := Elkies28.K28Q052.datum027.root
  root1 := Elkies28.K28Q052.datum028.root
  root2 := Elkies28.K28Q052.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38244, by decide⟩ ⟨38245, by decide⟩ ⟨38246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140032) = [(38244, 2), (38245, 2), (38246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum027 (mem191 Elkies28.K28Q052.datum027 hm0) ⟨38244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum028 (mem191 Elkies28.K28Q052.datum028 hm1) ⟨38245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum029 (mem191 Elkies28.K28Q052.datum029 hm2) ⟨38246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140032

namespace Row140033
local instance : Fact (Nat.Prime 458377) := ⟨Elkies28.K28Q052.datum037.prime⟩
noncomputable def split : SplitData 458377 where
  t0 := Elkies28.K28Q052.datum037.translatedRoot
  t1 := Elkies28.K28Q052.datum038.translatedRoot
  t2 := Elkies28.K28Q052.datum039.translatedRoot
  exponent := Elkies28.K28Q052.datum037.exponent
  root0 := Elkies28.K28Q052.datum037.root
  root1 := Elkies28.K28Q052.datum038.root
  root2 := Elkies28.K28Q052.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38254, by decide⟩ ⟨38255, by decide⟩ ⟨38256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140033) = [(38254, 2), (38255, 2), (38256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum037 (mem191 Elkies28.K28Q052.datum037 hm0) ⟨38254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum038 (mem191 Elkies28.K28Q052.datum038 hm1) ⟨38255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum039 (mem191 Elkies28.K28Q052.datum039 hm2) ⟨38256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140033

namespace Row140034
local instance : Fact (Nat.Prime 458477) := ⟨Elkies28.K28Q052.datum042.prime⟩
noncomputable def split : SplitData 458477 where
  t0 := Elkies28.K28Q052.datum042.translatedRoot
  t1 := Elkies28.K28Q052.datum043.translatedRoot
  t2 := Elkies28.K28Q052.datum044.translatedRoot
  exponent := Elkies28.K28Q052.datum042.exponent
  root0 := Elkies28.K28Q052.datum042.root
  root1 := Elkies28.K28Q052.datum043.root
  root2 := Elkies28.K28Q052.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38259, by decide⟩ ⟨38260, by decide⟩ ⟨38261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140034) = [(38259, 2), (38260, 2), (38261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum042 (mem191 Elkies28.K28Q052.datum042 hm0) ⟨38259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum043 (mem191 Elkies28.K28Q052.datum043 hm1) ⟨38260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum044 (mem191 Elkies28.K28Q052.datum044 hm2) ⟨38261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140034

namespace Row140035
local instance : Fact (Nat.Prime 458599) := ⟨Elkies28.K28Q052.datum050.prime⟩
noncomputable def split : SplitData 458599 where
  t0 := Elkies28.K28Q052.datum050.translatedRoot
  t1 := Elkies28.K28Q052.datum051.translatedRoot
  t2 := Elkies28.K28Q052.datum052.translatedRoot
  exponent := Elkies28.K28Q052.datum050.exponent
  root0 := Elkies28.K28Q052.datum050.root
  root1 := Elkies28.K28Q052.datum051.root
  root2 := Elkies28.K28Q052.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38267, by decide⟩ ⟨38268, by decide⟩ ⟨38269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140035) = [(38267, 2), (38268, 2), (38269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum050 (mem191 Elkies28.K28Q052.datum050 hm0) ⟨38267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum051 (mem191 Elkies28.K28Q052.datum051 hm1) ⟨38268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum052 (mem191 Elkies28.K28Q052.datum052 hm2) ⟨38269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140035

namespace Row140036
local instance : Fact (Nat.Prime 458791) := ⟨Elkies28.K28Q052.datum058.prime⟩
noncomputable def split : SplitData 458791 where
  t0 := Elkies28.K28Q052.datum058.translatedRoot
  t1 := Elkies28.K28Q052.datum059.translatedRoot
  t2 := Elkies28.K28Q052.datum060.translatedRoot
  exponent := Elkies28.K28Q052.datum058.exponent
  root0 := Elkies28.K28Q052.datum058.root
  root1 := Elkies28.K28Q052.datum059.root
  root2 := Elkies28.K28Q052.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38275, by decide⟩ ⟨38276, by decide⟩ ⟨38277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140036) = [(38275, 2), (38276, 2), (38277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum058 (mem191 Elkies28.K28Q052.datum058 hm0) ⟨38275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum059 (mem191 Elkies28.K28Q052.datum059 hm1) ⟨38276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum060 (mem191 Elkies28.K28Q052.datum060 hm2) ⟨38277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140036

namespace Row140037
local instance : Fact (Nat.Prime 458807) := ⟨Elkies28.K28Q052.datum061.prime⟩
noncomputable def split : SplitData 458807 where
  t0 := Elkies28.K28Q052.datum061.translatedRoot
  t1 := Elkies28.K28Q052.datum062.translatedRoot
  t2 := Elkies28.K28Q052.datum063.translatedRoot
  exponent := Elkies28.K28Q052.datum061.exponent
  root0 := Elkies28.K28Q052.datum061.root
  root1 := Elkies28.K28Q052.datum062.root
  root2 := Elkies28.K28Q052.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38278, by decide⟩ ⟨38279, by decide⟩ ⟨38280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140037) = [(38278, 2), (38279, 2), (38280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum061 (mem191 Elkies28.K28Q052.datum061 hm0) ⟨38278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum062 (mem191 Elkies28.K28Q052.datum062 hm1) ⟨38279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum063 (mem191 Elkies28.K28Q052.datum063 hm2) ⟨38280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140037

namespace Row140038
local instance : Fact (Nat.Prime 458819) := ⟨Elkies28.K28Q052.datum064.prime⟩
noncomputable def split : SplitData 458819 where
  t0 := Elkies28.K28Q052.datum064.translatedRoot
  t1 := Elkies28.K28Q052.datum065.translatedRoot
  t2 := Elkies28.K28Q052.datum066.translatedRoot
  exponent := Elkies28.K28Q052.datum064.exponent
  root0 := Elkies28.K28Q052.datum064.root
  root1 := Elkies28.K28Q052.datum065.root
  root2 := Elkies28.K28Q052.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38281, by decide⟩ ⟨38282, by decide⟩ ⟨38283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140038) = [(38281, 2), (38282, 2), (38283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum064 (mem191 Elkies28.K28Q052.datum064 hm0) ⟨38281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum065 (mem191 Elkies28.K28Q052.datum065 hm1) ⟨38282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum066 (mem191 Elkies28.K28Q052.datum066 hm2) ⟨38283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140038

namespace Row140039
local instance : Fact (Nat.Prime 458897) := ⟨Elkies28.K28Q052.datum070.prime⟩
noncomputable def split : SplitData 458897 where
  t0 := Elkies28.K28Q052.datum070.translatedRoot
  t1 := Elkies28.K28Q052.datum071.translatedRoot
  t2 := Elkies28.K28Q052.datum072.translatedRoot
  exponent := Elkies28.K28Q052.datum070.exponent
  root0 := Elkies28.K28Q052.datum070.root
  root1 := Elkies28.K28Q052.datum071.root
  root2 := Elkies28.K28Q052.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38287, by decide⟩ ⟨38288, by decide⟩ ⟨38289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140039) = [(38287, 2), (38288, 2), (38289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum070 (mem191 Elkies28.K28Q052.datum070 hm0) ⟨38287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum071 (mem191 Elkies28.K28Q052.datum071 hm1) ⟨38288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum072 (mem191 Elkies28.K28Q052.datum072 hm2) ⟨38289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140039

namespace Row140040
local instance : Fact (Nat.Prime 459013) := ⟨Elkies28.K28Q052.datum079.prime⟩
noncomputable def split : SplitData 459013 where
  t0 := Elkies28.K28Q052.datum079.translatedRoot
  t1 := Elkies28.K28Q052.datum080.translatedRoot
  t2 := Elkies28.K28Q052.datum081.translatedRoot
  exponent := Elkies28.K28Q052.datum079.exponent
  root0 := Elkies28.K28Q052.datum079.root
  root1 := Elkies28.K28Q052.datum080.root
  root2 := Elkies28.K28Q052.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38296, by decide⟩ ⟨38297, by decide⟩ ⟨38298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140040) = [(38296, 2), (38297, 2), (38298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum079 (mem191 Elkies28.K28Q052.datum079 hm0) ⟨38296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum080 (mem191 Elkies28.K28Q052.datum080 hm1) ⟨38297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum081 (mem191 Elkies28.K28Q052.datum081 hm2) ⟨38298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140040

namespace Row140041
local instance : Fact (Nat.Prime 459089) := ⟨Elkies28.K28Q052.datum084.prime⟩
noncomputable def split : SplitData 459089 where
  t0 := Elkies28.K28Q052.datum084.translatedRoot
  t1 := Elkies28.K28Q052.datum085.translatedRoot
  t2 := Elkies28.K28Q052.datum086.translatedRoot
  exponent := Elkies28.K28Q052.datum084.exponent
  root0 := Elkies28.K28Q052.datum084.root
  root1 := Elkies28.K28Q052.datum085.root
  root2 := Elkies28.K28Q052.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38301, by decide⟩ ⟨38302, by decide⟩ ⟨38303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140041) = [(38301, 2), (38302, 2), (38303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum084 (mem191 Elkies28.K28Q052.datum084 hm0) ⟨38301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum085 (mem191 Elkies28.K28Q052.datum085 hm1) ⟨38302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum086 (mem191 Elkies28.K28Q052.datum086 hm2) ⟨38303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140041

namespace Row140042
local instance : Fact (Nat.Prime 459091) := ⟨Elkies28.K28Q052.datum087.prime⟩
noncomputable def split : SplitData 459091 where
  t0 := Elkies28.K28Q052.datum087.translatedRoot
  t1 := Elkies28.K28Q052.datum088.translatedRoot
  t2 := Elkies28.K28Q052.datum089.translatedRoot
  exponent := Elkies28.K28Q052.datum087.exponent
  root0 := Elkies28.K28Q052.datum087.root
  root1 := Elkies28.K28Q052.datum088.root
  root2 := Elkies28.K28Q052.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38304, by decide⟩ ⟨38305, by decide⟩ ⟨38306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140042) = [(38304, 2), (38305, 2), (38306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum087 (mem191 Elkies28.K28Q052.datum087 hm0) ⟨38304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum088 (mem191 Elkies28.K28Q052.datum088 hm1) ⟨38305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum089 (mem191 Elkies28.K28Q052.datum089 hm2) ⟨38306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140042

namespace Row140043
local instance : Fact (Nat.Prime 459167) := ⟨Elkies28.K28Q052.datum091.prime⟩
noncomputable def split : SplitData 459167 where
  t0 := Elkies28.K28Q052.datum091.translatedRoot
  t1 := Elkies28.K28Q052.datum092.translatedRoot
  t2 := Elkies28.K28Q052.datum093.translatedRoot
  exponent := Elkies28.K28Q052.datum091.exponent
  root0 := Elkies28.K28Q052.datum091.root
  root1 := Elkies28.K28Q052.datum092.root
  root2 := Elkies28.K28Q052.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38308, by decide⟩ ⟨38309, by decide⟩ ⟨38310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140043) = [(38308, 2), (38309, 2), (38310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum091 (mem191 Elkies28.K28Q052.datum091 hm0) ⟨38308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum092 (mem191 Elkies28.K28Q052.datum092 hm1) ⟨38309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum093 (mem191 Elkies28.K28Q052.datum093 hm2) ⟨38310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140043

namespace Row140044
local instance : Fact (Nat.Prime 459223) := ⟨Elkies28.K28Q052.datum097.prime⟩
noncomputable def split : SplitData 459223 where
  t0 := Elkies28.K28Q052.datum097.translatedRoot
  t1 := Elkies28.K28Q052.datum098.translatedRoot
  t2 := Elkies28.K28Q052.datum099.translatedRoot
  exponent := Elkies28.K28Q052.datum097.exponent
  root0 := Elkies28.K28Q052.datum097.root
  root1 := Elkies28.K28Q052.datum098.root
  root2 := Elkies28.K28Q052.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38314, by decide⟩ ⟨38315, by decide⟩ ⟨38316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140044) = [(38314, 2), (38315, 2), (38316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum097 (mem191 Elkies28.K28Q052.datum097 hm0) ⟨38314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum098 (mem191 Elkies28.K28Q052.datum098 hm1) ⟨38315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum099 (mem191 Elkies28.K28Q052.datum099 hm2) ⟨38316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140044

namespace Row140045
local instance : Fact (Nat.Prime 459301) := ⟨Elkies28.K28Q052.datum101.prime⟩
noncomputable def split : SplitData 459301 where
  t0 := Elkies28.K28Q052.datum101.translatedRoot
  t1 := Elkies28.K28Q052.datum102.translatedRoot
  t2 := Elkies28.K28Q052.datum103.translatedRoot
  exponent := Elkies28.K28Q052.datum101.exponent
  root0 := Elkies28.K28Q052.datum101.root
  root1 := Elkies28.K28Q052.datum102.root
  root2 := Elkies28.K28Q052.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38318, by decide⟩ ⟨38319, by decide⟩ ⟨38320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140045) = [(38318, 2), (38319, 2), (38320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum101 (mem191 Elkies28.K28Q052.datum101 hm0) ⟨38318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum102 (mem191 Elkies28.K28Q052.datum102 hm1) ⟨38319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum103 (mem191 Elkies28.K28Q052.datum103 hm2) ⟨38320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140045

namespace Row140046
local instance : Fact (Nat.Prime 459377) := ⟨Elkies28.K28Q052.datum108.prime⟩
noncomputable def split : SplitData 459377 where
  t0 := Elkies28.K28Q052.datum108.translatedRoot
  t1 := Elkies28.K28Q052.datum109.translatedRoot
  t2 := Elkies28.K28Q052.datum110.translatedRoot
  exponent := Elkies28.K28Q052.datum108.exponent
  root0 := Elkies28.K28Q052.datum108.root
  root1 := Elkies28.K28Q052.datum109.root
  root2 := Elkies28.K28Q052.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38325, by decide⟩ ⟨38326, by decide⟩ ⟨38327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140046) = [(38325, 2), (38326, 2), (38327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum108 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum109 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum110 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum108 (mem191 Elkies28.K28Q052.datum108 hm0) ⟨38325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum109 (mem191 Elkies28.K28Q052.datum109 hm1) ⟨38326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum110 (mem191 Elkies28.K28Q052.datum110 hm2) ⟨38327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140046

namespace Row140047
local instance : Fact (Nat.Prime 459383) := ⟨Elkies28.K28Q052.datum111.prime⟩
noncomputable def split : SplitData 459383 where
  t0 := Elkies28.K28Q052.datum111.translatedRoot
  t1 := Elkies28.K28Q052.datum112.translatedRoot
  t2 := Elkies28.K28Q052.datum113.translatedRoot
  exponent := Elkies28.K28Q052.datum111.exponent
  root0 := Elkies28.K28Q052.datum111.root
  root1 := Elkies28.K28Q052.datum112.root
  root2 := Elkies28.K28Q052.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38328, by decide⟩ ⟨38329, by decide⟩ ⟨38330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140047) = [(38328, 2), (38329, 2), (38330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum111 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum112 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum113 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum111 (mem191 Elkies28.K28Q052.datum111 hm0) ⟨38328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum112 (mem191 Elkies28.K28Q052.datum112 hm1) ⟨38329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum113 (mem191 Elkies28.K28Q052.datum113 hm2) ⟨38330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140047

def part000 : List (Fin 149155) := [rowFin 139948, rowFin 139949, rowFin 139950, rowFin 139951, rowFin 139952, rowFin 139953, rowFin 139954, rowFin 139955, rowFin 139956, rowFin 139957]

def part001 : List (Fin 149155) := [rowFin 139958, rowFin 139959, rowFin 139960, rowFin 139961, rowFin 139962, rowFin 139963, rowFin 139964, rowFin 139965, rowFin 139966, rowFin 139967]

def part002 : List (Fin 149155) := [rowFin 139968, rowFin 139969, rowFin 139970, rowFin 139971, rowFin 139972, rowFin 139973, rowFin 139974, rowFin 139975, rowFin 139976, rowFin 139977]

def part003 : List (Fin 149155) := [rowFin 139978, rowFin 139979, rowFin 139980, rowFin 139981, rowFin 139982, rowFin 139983, rowFin 139984, rowFin 139985, rowFin 139986, rowFin 139987]

def part004 : List (Fin 149155) := [rowFin 139988, rowFin 139989, rowFin 139990, rowFin 139991, rowFin 139992, rowFin 139993, rowFin 139994, rowFin 139995, rowFin 139996, rowFin 139997]

def part005 : List (Fin 149155) := [rowFin 139998, rowFin 139999, rowFin 140000, rowFin 140001, rowFin 140002, rowFin 140003, rowFin 140004, rowFin 140005, rowFin 140006, rowFin 140007]

def part006 : List (Fin 149155) := [rowFin 140008, rowFin 140009, rowFin 140010, rowFin 140011, rowFin 140012, rowFin 140013, rowFin 140014, rowFin 140015, rowFin 140016, rowFin 140017]

def part007 : List (Fin 149155) := [rowFin 140018, rowFin 140019, rowFin 140020, rowFin 140021, rowFin 140022, rowFin 140023, rowFin 140024, rowFin 140025, rowFin 140026, rowFin 140027]

def part008 : List (Fin 149155) := [rowFin 140028, rowFin 140029, rowFin 140030, rowFin 140031, rowFin 140032, rowFin 140033, rowFin 140034, rowFin 140035, rowFin 140036, rowFin 140037]

def part009 : List (Fin 149155) := [rowFin 140038, rowFin 140039, rowFin 140040, rowFin 140041, rowFin 140042, rowFin 140043, rowFin 140044, rowFin 140045, rowFin 140046, rowFin 140047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139948.done (And.intro Row139949.done (And.intro Row139950.done (And.intro Row139951.done (And.intro Row139952.done (And.intro Row139953.done (And.intro Row139954.done (And.intro Row139955.done (And.intro Row139956.done (Row139957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139958.done (And.intro Row139959.done (And.intro Row139960.done (And.intro Row139961.done (And.intro Row139962.done (And.intro Row139963.done (And.intro Row139964.done (And.intro Row139965.done (And.intro Row139966.done (Row139967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139968.done (And.intro Row139969.done (And.intro Row139970.done (And.intro Row139971.done (And.intro Row139972.done (And.intro Row139973.done (And.intro Row139974.done (And.intro Row139975.done (And.intro Row139976.done (Row139977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139978.done (And.intro Row139979.done (And.intro Row139980.done (And.intro Row139981.done (And.intro Row139982.done (And.intro Row139983.done (And.intro Row139984.done (And.intro Row139985.done (And.intro Row139986.done (Row139987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139988.done (And.intro Row139989.done (And.intro Row139990.done (And.intro Row139991.done (And.intro Row139992.done (And.intro Row139993.done (And.intro Row139994.done (And.intro Row139995.done (And.intro Row139996.done (Row139997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139998.done (And.intro Row139999.done (And.intro Row140000.done (And.intro Row140001.done (And.intro Row140002.done (And.intro Row140003.done (And.intro Row140004.done (And.intro Row140005.done (And.intro Row140006.done (Row140007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140008.done (And.intro Row140009.done (And.intro Row140010.done (And.intro Row140011.done (And.intro Row140012.done (And.intro Row140013.done (And.intro Row140014.done (And.intro Row140015.done (And.intro Row140016.done (Row140017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140018.done (And.intro Row140019.done (And.intro Row140020.done (And.intro Row140021.done (And.intro Row140022.done (And.intro Row140023.done (And.intro Row140024.done (And.intro Row140025.done (And.intro Row140026.done (Row140027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140028.done (And.intro Row140029.done (And.intro Row140030.done (And.intro Row140031.done (And.intro Row140032.done (And.intro Row140033.done (And.intro Row140034.done (And.intro Row140035.done (And.intro Row140036.done (Row140037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140038.done (And.intro Row140039.done (And.intro Row140040.done (And.intro Row140041.done (And.intro Row140042.done (And.intro Row140043.done (And.intro Row140044.done (And.intro Row140045.done (And.intro Row140046.done (Row140047.done)))))))))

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
end Elkies28.ScalarShards.G064
