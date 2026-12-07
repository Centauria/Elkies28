import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q005
import roots.K28Q006
import roots.K28Q007

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G034
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem098 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C098.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem099 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C099.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem100 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C100.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem101 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C101.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row136948
local instance : Fact (Nat.Prime 221581) := ⟨Elkies28.K28Q005.datum327.prime⟩
noncomputable def split : SplitData 221581 where
  t0 := Elkies28.K28Q005.datum327.translatedRoot
  t1 := Elkies28.K28Q005.datum328.translatedRoot
  t2 := Elkies28.K28Q005.datum329.translatedRoot
  exponent := Elkies28.K28Q005.datum327.exponent
  root0 := Elkies28.K28Q005.datum327.root
  root1 := Elkies28.K28Q005.datum328.root
  root2 := Elkies28.K28Q005.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19744, by decide⟩ ⟨19745, by decide⟩ ⟨19746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136948) = [(19744, 2), (19745, 2), (19746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum327 (mem098 Elkies28.K28Q005.datum327 hm0) ⟨19744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum328 (mem098 Elkies28.K28Q005.datum328 hm1) ⟨19745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum329 (mem098 Elkies28.K28Q005.datum329 hm2) ⟨19746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136948

namespace Row136949
local instance : Fact (Nat.Prime 221623) := ⟨Elkies28.K28Q005.datum330.prime⟩
noncomputable def split : SplitData 221623 where
  t0 := Elkies28.K28Q005.datum330.translatedRoot
  t1 := Elkies28.K28Q005.datum331.translatedRoot
  t2 := Elkies28.K28Q005.datum332.translatedRoot
  exponent := Elkies28.K28Q005.datum330.exponent
  root0 := Elkies28.K28Q005.datum330.root
  root1 := Elkies28.K28Q005.datum331.root
  root2 := Elkies28.K28Q005.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19747, by decide⟩ ⟨19748, by decide⟩ ⟨19749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136949) = [(19747, 2), (19748, 2), (19749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum330 (mem098 Elkies28.K28Q005.datum330 hm0) ⟨19747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum331 (mem098 Elkies28.K28Q005.datum331 hm1) ⟨19748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum332 (mem098 Elkies28.K28Q005.datum332 hm2) ⟨19749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136949

namespace Row136950
local instance : Fact (Nat.Prime 221723) := ⟨Elkies28.K28Q005.datum339.prime⟩
noncomputable def split : SplitData 221723 where
  t0 := Elkies28.K28Q005.datum339.translatedRoot
  t1 := Elkies28.K28Q005.datum340.translatedRoot
  t2 := Elkies28.K28Q005.datum341.translatedRoot
  exponent := Elkies28.K28Q005.datum339.exponent
  root0 := Elkies28.K28Q005.datum339.root
  root1 := Elkies28.K28Q005.datum340.root
  root2 := Elkies28.K28Q005.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19756, by decide⟩ ⟨19757, by decide⟩ ⟨19758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136950) = [(19756, 2), (19757, 2), (19758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum339 (mem098 Elkies28.K28Q005.datum339 hm0) ⟨19756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum340 (mem098 Elkies28.K28Q005.datum340 hm1) ⟨19757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum341 (mem098 Elkies28.K28Q005.datum341 hm2) ⟨19758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136950

namespace Row136951
local instance : Fact (Nat.Prime 221807) := ⟨Elkies28.K28Q005.datum345.prime⟩
noncomputable def split : SplitData 221807 where
  t0 := Elkies28.K28Q005.datum345.translatedRoot
  t1 := Elkies28.K28Q005.datum346.translatedRoot
  t2 := Elkies28.K28Q005.datum347.translatedRoot
  exponent := Elkies28.K28Q005.datum345.exponent
  root0 := Elkies28.K28Q005.datum345.root
  root1 := Elkies28.K28Q005.datum346.root
  root2 := Elkies28.K28Q005.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19762, by decide⟩ ⟨19763, by decide⟩ ⟨19764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136951) = [(19762, 2), (19763, 2), (19764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum345 (mem098 Elkies28.K28Q005.datum345 hm0) ⟨19762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum346 (mem098 Elkies28.K28Q005.datum346 hm1) ⟨19763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum347 (mem098 Elkies28.K28Q005.datum347 hm2) ⟨19764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136951

namespace Row136952
local instance : Fact (Nat.Prime 222059) := ⟨Elkies28.K28Q005.datum359.prime⟩
noncomputable def split : SplitData 222059 where
  t0 := Elkies28.K28Q005.datum359.translatedRoot
  t1 := Elkies28.K28Q005.datum360.translatedRoot
  t2 := Elkies28.K28Q005.datum361.translatedRoot
  exponent := Elkies28.K28Q005.datum359.exponent
  root0 := Elkies28.K28Q005.datum359.root
  root1 := Elkies28.K28Q005.datum360.root
  root2 := Elkies28.K28Q005.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19776, by decide⟩ ⟨19777, by decide⟩ ⟨19778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136952) = [(19776, 2), (19777, 2), (19778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum359 (mem098 Elkies28.K28Q005.datum359 hm0) ⟨19776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum360 (mem098 Elkies28.K28Q005.datum360 hm1) ⟨19777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum361 (mem098 Elkies28.K28Q005.datum361 hm2) ⟨19778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136952

namespace Row136953
local instance : Fact (Nat.Prime 222109) := ⟨Elkies28.K28Q005.datum363.prime⟩
noncomputable def split : SplitData 222109 where
  t0 := Elkies28.K28Q005.datum363.translatedRoot
  t1 := Elkies28.K28Q005.datum364.translatedRoot
  t2 := Elkies28.K28Q005.datum365.translatedRoot
  exponent := Elkies28.K28Q005.datum363.exponent
  root0 := Elkies28.K28Q005.datum363.root
  root1 := Elkies28.K28Q005.datum364.root
  root2 := Elkies28.K28Q005.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19780, by decide⟩ ⟨19781, by decide⟩ ⟨19782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136953) = [(19780, 2), (19781, 2), (19782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum363 (mem098 Elkies28.K28Q005.datum363 hm0) ⟨19780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum364 (mem098 Elkies28.K28Q005.datum364 hm1) ⟨19781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum365 (mem098 Elkies28.K28Q005.datum365 hm2) ⟨19782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136953

namespace Row136954
local instance : Fact (Nat.Prime 222149) := ⟨Elkies28.K28Q005.datum368.prime⟩
noncomputable def split : SplitData 222149 where
  t0 := Elkies28.K28Q005.datum368.translatedRoot
  t1 := Elkies28.K28Q005.datum369.translatedRoot
  t2 := Elkies28.K28Q005.datum370.translatedRoot
  exponent := Elkies28.K28Q005.datum368.exponent
  root0 := Elkies28.K28Q005.datum368.root
  root1 := Elkies28.K28Q005.datum369.root
  root2 := Elkies28.K28Q005.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19785, by decide⟩ ⟨19786, by decide⟩ ⟨19787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136954) = [(19785, 2), (19786, 2), (19787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum368 (mem098 Elkies28.K28Q005.datum368 hm0) ⟨19785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum369 (mem098 Elkies28.K28Q005.datum369 hm1) ⟨19786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum370 (mem098 Elkies28.K28Q005.datum370 hm2) ⟨19787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136954

namespace Row136955
local instance : Fact (Nat.Prime 222151) := ⟨Elkies28.K28Q005.datum371.prime⟩
noncomputable def split : SplitData 222151 where
  t0 := Elkies28.K28Q005.datum371.translatedRoot
  t1 := Elkies28.K28Q005.datum372.translatedRoot
  t2 := Elkies28.K28Q005.datum373.translatedRoot
  exponent := Elkies28.K28Q005.datum371.exponent
  root0 := Elkies28.K28Q005.datum371.root
  root1 := Elkies28.K28Q005.datum372.root
  root2 := Elkies28.K28Q005.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19788, by decide⟩ ⟨19789, by decide⟩ ⟨19790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136955) = [(19788, 2), (19789, 2), (19790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum371 (mem098 Elkies28.K28Q005.datum371 hm0) ⟨19788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum372 (mem098 Elkies28.K28Q005.datum372 hm1) ⟨19789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum373 (mem098 Elkies28.K28Q005.datum373 hm2) ⟨19790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136955

namespace Row136956
local instance : Fact (Nat.Prime 222247) := ⟨Elkies28.K28Q005.datum379.prime⟩
noncomputable def split : SplitData 222247 where
  t0 := Elkies28.K28Q005.datum379.translatedRoot
  t1 := Elkies28.K28Q005.datum380.translatedRoot
  t2 := Elkies28.K28Q005.datum381.translatedRoot
  exponent := Elkies28.K28Q005.datum379.exponent
  root0 := Elkies28.K28Q005.datum379.root
  root1 := Elkies28.K28Q005.datum380.root
  root2 := Elkies28.K28Q005.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19796, by decide⟩ ⟨19797, by decide⟩ ⟨19798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136956) = [(19796, 2), (19797, 2), (19798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum379 (mem098 Elkies28.K28Q005.datum379 hm0) ⟨19796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum380 (mem098 Elkies28.K28Q005.datum380 hm1) ⟨19797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum381 (mem098 Elkies28.K28Q005.datum381 hm2) ⟨19798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136956

namespace Row136957
local instance : Fact (Nat.Prime 222289) := ⟨Elkies28.K28Q005.datum383.prime⟩
noncomputable def split : SplitData 222289 where
  t0 := Elkies28.K28Q005.datum383.translatedRoot
  t1 := Elkies28.K28Q005.datum384.translatedRoot
  t2 := Elkies28.K28Q005.datum385.translatedRoot
  exponent := Elkies28.K28Q005.datum383.exponent
  root0 := Elkies28.K28Q005.datum383.root
  root1 := Elkies28.K28Q005.datum384.root
  root2 := Elkies28.K28Q005.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19800, by decide⟩ ⟨19801, by decide⟩ ⟨19802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136957) = [(19800, 2), (19801, 2), (19802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum383 (mem099 Elkies28.K28Q005.datum383 hm0) ⟨19800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum384 (mem099 Elkies28.K28Q005.datum384 hm1) ⟨19801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum385 (mem099 Elkies28.K28Q005.datum385 hm2) ⟨19802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136957

namespace Row136958
local instance : Fact (Nat.Prime 222311) := ⟨Elkies28.K28Q005.datum386.prime⟩
noncomputable def split : SplitData 222311 where
  t0 := Elkies28.K28Q005.datum386.translatedRoot
  t1 := Elkies28.K28Q005.datum387.translatedRoot
  t2 := Elkies28.K28Q005.datum388.translatedRoot
  exponent := Elkies28.K28Q005.datum386.exponent
  root0 := Elkies28.K28Q005.datum386.root
  root1 := Elkies28.K28Q005.datum387.root
  root2 := Elkies28.K28Q005.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19803, by decide⟩ ⟨19804, by decide⟩ ⟨19805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136958) = [(19803, 2), (19804, 2), (19805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum386 (mem099 Elkies28.K28Q005.datum386 hm0) ⟨19803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum387 (mem099 Elkies28.K28Q005.datum387 hm1) ⟨19804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum388 (mem099 Elkies28.K28Q005.datum388 hm2) ⟨19805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136958

namespace Row136959
local instance : Fact (Nat.Prime 222317) := ⟨Elkies28.K28Q005.datum389.prime⟩
noncomputable def split : SplitData 222317 where
  t0 := Elkies28.K28Q005.datum389.translatedRoot
  t1 := Elkies28.K28Q005.datum390.translatedRoot
  t2 := Elkies28.K28Q005.datum391.translatedRoot
  exponent := Elkies28.K28Q005.datum389.exponent
  root0 := Elkies28.K28Q005.datum389.root
  root1 := Elkies28.K28Q005.datum390.root
  root2 := Elkies28.K28Q005.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19806, by decide⟩ ⟨19807, by decide⟩ ⟨19808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136959) = [(19806, 2), (19807, 2), (19808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum389 (mem099 Elkies28.K28Q005.datum389 hm0) ⟨19806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum390 (mem099 Elkies28.K28Q005.datum390 hm1) ⟨19807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum391 (mem099 Elkies28.K28Q005.datum391 hm2) ⟨19808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136959

namespace Row136960
local instance : Fact (Nat.Prime 222349) := ⟨Elkies28.K28Q005.datum394.prime⟩
noncomputable def split : SplitData 222349 where
  t0 := Elkies28.K28Q005.datum394.translatedRoot
  t1 := Elkies28.K28Q005.datum395.translatedRoot
  t2 := Elkies28.K28Q005.datum396.translatedRoot
  exponent := Elkies28.K28Q005.datum394.exponent
  root0 := Elkies28.K28Q005.datum394.root
  root1 := Elkies28.K28Q005.datum395.root
  root2 := Elkies28.K28Q005.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19811, by decide⟩ ⟨19812, by decide⟩ ⟨19813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136960) = [(19811, 2), (19812, 2), (19813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum394 (mem099 Elkies28.K28Q005.datum394 hm0) ⟨19811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum395 (mem099 Elkies28.K28Q005.datum395 hm1) ⟨19812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum396 (mem099 Elkies28.K28Q005.datum396 hm2) ⟨19813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136960

namespace Row136961
local instance : Fact (Nat.Prime 222493) := ⟨Elkies28.K28Q006.datum004.prime⟩
noncomputable def split : SplitData 222493 where
  t0 := Elkies28.K28Q006.datum004.translatedRoot
  t1 := Elkies28.K28Q006.datum005.translatedRoot
  t2 := Elkies28.K28Q006.datum006.translatedRoot
  exponent := Elkies28.K28Q006.datum004.exponent
  root0 := Elkies28.K28Q006.datum004.root
  root1 := Elkies28.K28Q006.datum005.root
  root2 := Elkies28.K28Q006.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19821, by decide⟩ ⟨19822, by decide⟩ ⟨19823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136961) = [(19821, 2), (19822, 2), (19823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum004 (mem099 Elkies28.K28Q006.datum004 hm0) ⟨19821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum005 (mem099 Elkies28.K28Q006.datum005 hm1) ⟨19822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum006 (mem099 Elkies28.K28Q006.datum006 hm2) ⟨19823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136961

namespace Row136962
local instance : Fact (Nat.Prime 222499) := ⟨Elkies28.K28Q006.datum007.prime⟩
noncomputable def split : SplitData 222499 where
  t0 := Elkies28.K28Q006.datum007.translatedRoot
  t1 := Elkies28.K28Q006.datum008.translatedRoot
  t2 := Elkies28.K28Q006.datum009.translatedRoot
  exponent := Elkies28.K28Q006.datum007.exponent
  root0 := Elkies28.K28Q006.datum007.root
  root1 := Elkies28.K28Q006.datum008.root
  root2 := Elkies28.K28Q006.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19824, by decide⟩ ⟨19825, by decide⟩ ⟨19826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136962) = [(19824, 2), (19825, 2), (19826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum007 (mem099 Elkies28.K28Q006.datum007 hm0) ⟨19824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum008 (mem099 Elkies28.K28Q006.datum008 hm1) ⟨19825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum009 (mem099 Elkies28.K28Q006.datum009 hm2) ⟨19826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136962

namespace Row136963
local instance : Fact (Nat.Prime 222557) := ⟨Elkies28.K28Q006.datum012.prime⟩
noncomputable def split : SplitData 222557 where
  t0 := Elkies28.K28Q006.datum012.translatedRoot
  t1 := Elkies28.K28Q006.datum013.translatedRoot
  t2 := Elkies28.K28Q006.datum014.translatedRoot
  exponent := Elkies28.K28Q006.datum012.exponent
  root0 := Elkies28.K28Q006.datum012.root
  root1 := Elkies28.K28Q006.datum013.root
  root2 := Elkies28.K28Q006.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19829, by decide⟩ ⟨19830, by decide⟩ ⟨19831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136963) = [(19829, 2), (19830, 2), (19831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum012 (mem099 Elkies28.K28Q006.datum012 hm0) ⟨19829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum013 (mem099 Elkies28.K28Q006.datum013 hm1) ⟨19830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum014 (mem099 Elkies28.K28Q006.datum014 hm2) ⟨19831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136963

namespace Row136964
local instance : Fact (Nat.Prime 222587) := ⟨Elkies28.K28Q006.datum015.prime⟩
noncomputable def split : SplitData 222587 where
  t0 := Elkies28.K28Q006.datum015.translatedRoot
  t1 := Elkies28.K28Q006.datum016.translatedRoot
  t2 := Elkies28.K28Q006.datum017.translatedRoot
  exponent := Elkies28.K28Q006.datum015.exponent
  root0 := Elkies28.K28Q006.datum015.root
  root1 := Elkies28.K28Q006.datum016.root
  root2 := Elkies28.K28Q006.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19832, by decide⟩ ⟨19833, by decide⟩ ⟨19834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136964) = [(19832, 2), (19833, 2), (19834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum015 (mem099 Elkies28.K28Q006.datum015 hm0) ⟨19832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum016 (mem099 Elkies28.K28Q006.datum016 hm1) ⟨19833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum017 (mem099 Elkies28.K28Q006.datum017 hm2) ⟨19834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136964

namespace Row136965
local instance : Fact (Nat.Prime 222619) := ⟨Elkies28.K28Q006.datum020.prime⟩
noncomputable def split : SplitData 222619 where
  t0 := Elkies28.K28Q006.datum020.translatedRoot
  t1 := Elkies28.K28Q006.datum021.translatedRoot
  t2 := Elkies28.K28Q006.datum022.translatedRoot
  exponent := Elkies28.K28Q006.datum020.exponent
  root0 := Elkies28.K28Q006.datum020.root
  root1 := Elkies28.K28Q006.datum021.root
  root2 := Elkies28.K28Q006.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19837, by decide⟩ ⟨19838, by decide⟩ ⟨19839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136965) = [(19837, 2), (19838, 2), (19839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum020 (mem099 Elkies28.K28Q006.datum020 hm0) ⟨19837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum021 (mem099 Elkies28.K28Q006.datum021 hm1) ⟨19838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum022 (mem099 Elkies28.K28Q006.datum022 hm2) ⟨19839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136965

namespace Row136966
local instance : Fact (Nat.Prime 222707) := ⟨Elkies28.K28Q006.datum027.prime⟩
noncomputable def split : SplitData 222707 where
  t0 := Elkies28.K28Q006.datum027.translatedRoot
  t1 := Elkies28.K28Q006.datum028.translatedRoot
  t2 := Elkies28.K28Q006.datum029.translatedRoot
  exponent := Elkies28.K28Q006.datum027.exponent
  root0 := Elkies28.K28Q006.datum027.root
  root1 := Elkies28.K28Q006.datum028.root
  root2 := Elkies28.K28Q006.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19844, by decide⟩ ⟨19845, by decide⟩ ⟨19846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136966) = [(19844, 2), (19845, 2), (19846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum027 (mem099 Elkies28.K28Q006.datum027 hm0) ⟨19844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum028 (mem099 Elkies28.K28Q006.datum028 hm1) ⟨19845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum029 (mem099 Elkies28.K28Q006.datum029 hm2) ⟨19846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136966

namespace Row136967
local instance : Fact (Nat.Prime 222713) := ⟨Elkies28.K28Q006.datum030.prime⟩
noncomputable def split : SplitData 222713 where
  t0 := Elkies28.K28Q006.datum030.translatedRoot
  t1 := Elkies28.K28Q006.datum031.translatedRoot
  t2 := Elkies28.K28Q006.datum032.translatedRoot
  exponent := Elkies28.K28Q006.datum030.exponent
  root0 := Elkies28.K28Q006.datum030.root
  root1 := Elkies28.K28Q006.datum031.root
  root2 := Elkies28.K28Q006.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19847, by decide⟩ ⟨19848, by decide⟩ ⟨19849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136967) = [(19847, 2), (19848, 2), (19849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum030 (mem099 Elkies28.K28Q006.datum030 hm0) ⟨19847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum031 (mem099 Elkies28.K28Q006.datum031 hm1) ⟨19848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum032 (mem099 Elkies28.K28Q006.datum032 hm2) ⟨19849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136967

namespace Row136968
local instance : Fact (Nat.Prime 222787) := ⟨Elkies28.K28Q006.datum034.prime⟩
noncomputable def split : SplitData 222787 where
  t0 := Elkies28.K28Q006.datum034.translatedRoot
  t1 := Elkies28.K28Q006.datum035.translatedRoot
  t2 := Elkies28.K28Q006.datum036.translatedRoot
  exponent := Elkies28.K28Q006.datum034.exponent
  root0 := Elkies28.K28Q006.datum034.root
  root1 := Elkies28.K28Q006.datum035.root
  root2 := Elkies28.K28Q006.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19851, by decide⟩ ⟨19852, by decide⟩ ⟨19853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136968) = [(19851, 2), (19852, 2), (19853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum034 (mem099 Elkies28.K28Q006.datum034 hm0) ⟨19851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum035 (mem099 Elkies28.K28Q006.datum035 hm1) ⟨19852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum036 (mem099 Elkies28.K28Q006.datum036 hm2) ⟨19853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136968

namespace Row136969
local instance : Fact (Nat.Prime 222823) := ⟨Elkies28.K28Q006.datum039.prime⟩
noncomputable def split : SplitData 222823 where
  t0 := Elkies28.K28Q006.datum039.translatedRoot
  t1 := Elkies28.K28Q006.datum040.translatedRoot
  t2 := Elkies28.K28Q006.datum041.translatedRoot
  exponent := Elkies28.K28Q006.datum039.exponent
  root0 := Elkies28.K28Q006.datum039.root
  root1 := Elkies28.K28Q006.datum040.root
  root2 := Elkies28.K28Q006.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19856, by decide⟩ ⟨19857, by decide⟩ ⟨19858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136969) = [(19856, 2), (19857, 2), (19858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum039 (mem099 Elkies28.K28Q006.datum039 hm0) ⟨19856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum040 (mem099 Elkies28.K28Q006.datum040 hm1) ⟨19857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum041 (mem099 Elkies28.K28Q006.datum041 hm2) ⟨19858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136969

namespace Row136970
local instance : Fact (Nat.Prime 222857) := ⟨Elkies28.K28Q006.datum043.prime⟩
noncomputable def split : SplitData 222857 where
  t0 := Elkies28.K28Q006.datum043.translatedRoot
  t1 := Elkies28.K28Q006.datum044.translatedRoot
  t2 := Elkies28.K28Q006.datum045.translatedRoot
  exponent := Elkies28.K28Q006.datum043.exponent
  root0 := Elkies28.K28Q006.datum043.root
  root1 := Elkies28.K28Q006.datum044.root
  root2 := Elkies28.K28Q006.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19860, by decide⟩ ⟨19861, by decide⟩ ⟨19862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136970) = [(19860, 2), (19861, 2), (19862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum043 (mem099 Elkies28.K28Q006.datum043 hm0) ⟨19860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum044 (mem099 Elkies28.K28Q006.datum044 hm1) ⟨19861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum045 (mem099 Elkies28.K28Q006.datum045 hm2) ⟨19862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136970

namespace Row136971
local instance : Fact (Nat.Prime 222913) := ⟨Elkies28.K28Q006.datum048.prime⟩
noncomputable def split : SplitData 222913 where
  t0 := Elkies28.K28Q006.datum048.translatedRoot
  t1 := Elkies28.K28Q006.datum049.translatedRoot
  t2 := Elkies28.K28Q006.datum050.translatedRoot
  exponent := Elkies28.K28Q006.datum048.exponent
  root0 := Elkies28.K28Q006.datum048.root
  root1 := Elkies28.K28Q006.datum049.root
  root2 := Elkies28.K28Q006.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19865, by decide⟩ ⟨19866, by decide⟩ ⟨19867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136971) = [(19865, 2), (19866, 2), (19867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum048 (mem099 Elkies28.K28Q006.datum048 hm0) ⟨19865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum049 (mem099 Elkies28.K28Q006.datum049 hm1) ⟨19866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum050 (mem099 Elkies28.K28Q006.datum050 hm2) ⟨19867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136971

namespace Row136972
local instance : Fact (Nat.Prime 222967) := ⟨Elkies28.K28Q006.datum055.prime⟩
noncomputable def split : SplitData 222967 where
  t0 := Elkies28.K28Q006.datum055.translatedRoot
  t1 := Elkies28.K28Q006.datum056.translatedRoot
  t2 := Elkies28.K28Q006.datum057.translatedRoot
  exponent := Elkies28.K28Q006.datum055.exponent
  root0 := Elkies28.K28Q006.datum055.root
  root1 := Elkies28.K28Q006.datum056.root
  root2 := Elkies28.K28Q006.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19872, by decide⟩ ⟨19873, by decide⟩ ⟨19874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136972) = [(19872, 2), (19873, 2), (19874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum055 (mem099 Elkies28.K28Q006.datum055 hm0) ⟨19872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum056 (mem099 Elkies28.K28Q006.datum056 hm1) ⟨19873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum057 (mem099 Elkies28.K28Q006.datum057 hm2) ⟨19874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136972

namespace Row136973
local instance : Fact (Nat.Prime 222977) := ⟨Elkies28.K28Q006.datum058.prime⟩
noncomputable def split : SplitData 222977 where
  t0 := Elkies28.K28Q006.datum058.translatedRoot
  t1 := Elkies28.K28Q006.datum059.translatedRoot
  t2 := Elkies28.K28Q006.datum060.translatedRoot
  exponent := Elkies28.K28Q006.datum058.exponent
  root0 := Elkies28.K28Q006.datum058.root
  root1 := Elkies28.K28Q006.datum059.root
  root2 := Elkies28.K28Q006.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19875, by decide⟩ ⟨19876, by decide⟩ ⟨19877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136973) = [(19875, 2), (19876, 2), (19877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum058 (mem099 Elkies28.K28Q006.datum058 hm0) ⟨19875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum059 (mem099 Elkies28.K28Q006.datum059 hm1) ⟨19876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum060 (mem099 Elkies28.K28Q006.datum060 hm2) ⟨19877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136973

namespace Row136974
local instance : Fact (Nat.Prime 223007) := ⟨Elkies28.K28Q006.datum063.prime⟩
noncomputable def split : SplitData 223007 where
  t0 := Elkies28.K28Q006.datum063.translatedRoot
  t1 := Elkies28.K28Q006.datum064.translatedRoot
  t2 := Elkies28.K28Q006.datum065.translatedRoot
  exponent := Elkies28.K28Q006.datum063.exponent
  root0 := Elkies28.K28Q006.datum063.root
  root1 := Elkies28.K28Q006.datum064.root
  root2 := Elkies28.K28Q006.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19880, by decide⟩ ⟨19881, by decide⟩ ⟨19882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136974) = [(19880, 2), (19881, 2), (19882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum063 (mem099 Elkies28.K28Q006.datum063 hm0) ⟨19880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum064 (mem099 Elkies28.K28Q006.datum064 hm1) ⟨19881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum065 (mem099 Elkies28.K28Q006.datum065 hm2) ⟨19882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136974

namespace Row136975
local instance : Fact (Nat.Prime 223037) := ⟨Elkies28.K28Q006.datum067.prime⟩
noncomputable def split : SplitData 223037 where
  t0 := Elkies28.K28Q006.datum067.translatedRoot
  t1 := Elkies28.K28Q006.datum068.translatedRoot
  t2 := Elkies28.K28Q006.datum069.translatedRoot
  exponent := Elkies28.K28Q006.datum067.exponent
  root0 := Elkies28.K28Q006.datum067.root
  root1 := Elkies28.K28Q006.datum068.root
  root2 := Elkies28.K28Q006.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19884, by decide⟩ ⟨19885, by decide⟩ ⟨19886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136975) = [(19884, 2), (19885, 2), (19886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum067 (mem099 Elkies28.K28Q006.datum067 hm0) ⟨19884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum068 (mem099 Elkies28.K28Q006.datum068 hm1) ⟨19885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum069 (mem099 Elkies28.K28Q006.datum069 hm2) ⟨19886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136975

namespace Row136976
local instance : Fact (Nat.Prime 223439) := ⟨Elkies28.K28Q006.datum090.prime⟩
noncomputable def split : SplitData 223439 where
  t0 := Elkies28.K28Q006.datum090.translatedRoot
  t1 := Elkies28.K28Q006.datum091.translatedRoot
  t2 := Elkies28.K28Q006.datum092.translatedRoot
  exponent := Elkies28.K28Q006.datum090.exponent
  root0 := Elkies28.K28Q006.datum090.root
  root1 := Elkies28.K28Q006.datum091.root
  root2 := Elkies28.K28Q006.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19907, by decide⟩ ⟨19908, by decide⟩ ⟨19909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136976) = [(19907, 2), (19908, 2), (19909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum090 (mem099 Elkies28.K28Q006.datum090 hm0) ⟨19907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum091 (mem099 Elkies28.K28Q006.datum091 hm1) ⟨19908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum092 (mem099 Elkies28.K28Q006.datum092 hm2) ⟨19909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136976

namespace Row136977
local instance : Fact (Nat.Prime 223463) := ⟨Elkies28.K28Q006.datum094.prime⟩
noncomputable def split : SplitData 223463 where
  t0 := Elkies28.K28Q006.datum094.translatedRoot
  t1 := Elkies28.K28Q006.datum095.translatedRoot
  t2 := Elkies28.K28Q006.datum096.translatedRoot
  exponent := Elkies28.K28Q006.datum094.exponent
  root0 := Elkies28.K28Q006.datum094.root
  root1 := Elkies28.K28Q006.datum095.root
  root2 := Elkies28.K28Q006.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19911, by decide⟩ ⟨19912, by decide⟩ ⟨19913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136977) = [(19911, 2), (19912, 2), (19913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum094 (mem099 Elkies28.K28Q006.datum094 hm0) ⟨19911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum095 (mem099 Elkies28.K28Q006.datum095 hm1) ⟨19912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum096 (mem099 Elkies28.K28Q006.datum096 hm2) ⟨19913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136977

namespace Row136978
local instance : Fact (Nat.Prime 223543) := ⟨Elkies28.K28Q006.datum098.prime⟩
noncomputable def split : SplitData 223543 where
  t0 := Elkies28.K28Q006.datum098.translatedRoot
  t1 := Elkies28.K28Q006.datum099.translatedRoot
  t2 := Elkies28.K28Q006.datum100.translatedRoot
  exponent := Elkies28.K28Q006.datum098.exponent
  root0 := Elkies28.K28Q006.datum098.root
  root1 := Elkies28.K28Q006.datum099.root
  root2 := Elkies28.K28Q006.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19915, by decide⟩ ⟨19916, by decide⟩ ⟨19917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136978) = [(19915, 2), (19916, 2), (19917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum098 (mem099 Elkies28.K28Q006.datum098 hm0) ⟨19915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum099 (mem099 Elkies28.K28Q006.datum099 hm1) ⟨19916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum100 (mem099 Elkies28.K28Q006.datum100 hm2) ⟨19917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136978

namespace Row136979
local instance : Fact (Nat.Prime 223633) := ⟨Elkies28.K28Q006.datum103.prime⟩
noncomputable def split : SplitData 223633 where
  t0 := Elkies28.K28Q006.datum103.translatedRoot
  t1 := Elkies28.K28Q006.datum104.translatedRoot
  t2 := Elkies28.K28Q006.datum105.translatedRoot
  exponent := Elkies28.K28Q006.datum103.exponent
  root0 := Elkies28.K28Q006.datum103.root
  root1 := Elkies28.K28Q006.datum104.root
  root2 := Elkies28.K28Q006.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19920, by decide⟩ ⟨19921, by decide⟩ ⟨19922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136979) = [(19920, 2), (19921, 2), (19922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum103 (mem099 Elkies28.K28Q006.datum103 hm0) ⟨19920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum104 (mem099 Elkies28.K28Q006.datum104 hm1) ⟨19921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum105 (mem099 Elkies28.K28Q006.datum105 hm2) ⟨19922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136979

namespace Row136980
local instance : Fact (Nat.Prime 223637) := ⟨Elkies28.K28Q006.datum106.prime⟩
noncomputable def split : SplitData 223637 where
  t0 := Elkies28.K28Q006.datum106.translatedRoot
  t1 := Elkies28.K28Q006.datum107.translatedRoot
  t2 := Elkies28.K28Q006.datum108.translatedRoot
  exponent := Elkies28.K28Q006.datum106.exponent
  root0 := Elkies28.K28Q006.datum106.root
  root1 := Elkies28.K28Q006.datum107.root
  root2 := Elkies28.K28Q006.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19923, by decide⟩ ⟨19924, by decide⟩ ⟨19925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136980) = [(19923, 2), (19924, 2), (19925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum106 (mem099 Elkies28.K28Q006.datum106 hm0) ⟨19923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum107 (mem099 Elkies28.K28Q006.datum107 hm1) ⟨19924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum108 (mem099 Elkies28.K28Q006.datum108 hm2) ⟨19925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136980

namespace Row136981
local instance : Fact (Nat.Prime 223667) := ⟨Elkies28.K28Q006.datum109.prime⟩
noncomputable def split : SplitData 223667 where
  t0 := Elkies28.K28Q006.datum109.translatedRoot
  t1 := Elkies28.K28Q006.datum110.translatedRoot
  t2 := Elkies28.K28Q006.datum111.translatedRoot
  exponent := Elkies28.K28Q006.datum109.exponent
  root0 := Elkies28.K28Q006.datum109.root
  root1 := Elkies28.K28Q006.datum110.root
  root2 := Elkies28.K28Q006.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19926, by decide⟩ ⟨19927, by decide⟩ ⟨19928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136981) = [(19926, 2), (19927, 2), (19928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum109 (mem099 Elkies28.K28Q006.datum109 hm0) ⟨19926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum110 (mem099 Elkies28.K28Q006.datum110 hm1) ⟨19927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum111 (mem099 Elkies28.K28Q006.datum111 hm2) ⟨19928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136981

namespace Row136982
local instance : Fact (Nat.Prime 223759) := ⟨Elkies28.K28Q006.datum116.prime⟩
noncomputable def split : SplitData 223759 where
  t0 := Elkies28.K28Q006.datum116.translatedRoot
  t1 := Elkies28.K28Q006.datum117.translatedRoot
  t2 := Elkies28.K28Q006.datum118.translatedRoot
  exponent := Elkies28.K28Q006.datum116.exponent
  root0 := Elkies28.K28Q006.datum116.root
  root1 := Elkies28.K28Q006.datum117.root
  root2 := Elkies28.K28Q006.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19933, by decide⟩ ⟨19934, by decide⟩ ⟨19935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136982) = [(19933, 2), (19934, 2), (19935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum116 (mem099 Elkies28.K28Q006.datum116 hm0) ⟨19933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum117 (mem099 Elkies28.K28Q006.datum117 hm1) ⟨19934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum118 (mem099 Elkies28.K28Q006.datum118 hm2) ⟨19935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136982

namespace Row136983
local instance : Fact (Nat.Prime 223963) := ⟨Elkies28.K28Q006.datum126.prime⟩
noncomputable def split : SplitData 223963 where
  t0 := Elkies28.K28Q006.datum126.translatedRoot
  t1 := Elkies28.K28Q006.datum127.translatedRoot
  t2 := Elkies28.K28Q006.datum128.translatedRoot
  exponent := Elkies28.K28Q006.datum126.exponent
  root0 := Elkies28.K28Q006.datum126.root
  root1 := Elkies28.K28Q006.datum127.root
  root2 := Elkies28.K28Q006.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19943, by decide⟩ ⟨19944, by decide⟩ ⟨19945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136983) = [(19943, 2), (19944, 2), (19945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum126 (mem099 Elkies28.K28Q006.datum126 hm0) ⟨19943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum127 (mem099 Elkies28.K28Q006.datum127 hm1) ⟨19944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum128 (mem099 Elkies28.K28Q006.datum128 hm2) ⟨19945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136983

namespace Row136984
local instance : Fact (Nat.Prime 223969) := ⟨Elkies28.K28Q006.datum129.prime⟩
noncomputable def split : SplitData 223969 where
  t0 := Elkies28.K28Q006.datum129.translatedRoot
  t1 := Elkies28.K28Q006.datum130.translatedRoot
  t2 := Elkies28.K28Q006.datum131.translatedRoot
  exponent := Elkies28.K28Q006.datum129.exponent
  root0 := Elkies28.K28Q006.datum129.root
  root1 := Elkies28.K28Q006.datum130.root
  root2 := Elkies28.K28Q006.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19946, by decide⟩ ⟨19947, by decide⟩ ⟨19948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136984) = [(19946, 2), (19947, 2), (19948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum129 (mem099 Elkies28.K28Q006.datum129 hm0) ⟨19946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum130 (mem099 Elkies28.K28Q006.datum130 hm1) ⟨19947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum131 (mem099 Elkies28.K28Q006.datum131 hm2) ⟨19948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136984

namespace Row136985
local instance : Fact (Nat.Prime 224177) := ⟨Elkies28.K28Q006.datum141.prime⟩
noncomputable def split : SplitData 224177 where
  t0 := Elkies28.K28Q006.datum141.translatedRoot
  t1 := Elkies28.K28Q006.datum142.translatedRoot
  t2 := Elkies28.K28Q006.datum143.translatedRoot
  exponent := Elkies28.K28Q006.datum141.exponent
  root0 := Elkies28.K28Q006.datum141.root
  root1 := Elkies28.K28Q006.datum142.root
  root2 := Elkies28.K28Q006.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19958, by decide⟩ ⟨19959, by decide⟩ ⟨19960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136985) = [(19958, 2), (19959, 2), (19960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum141 (mem099 Elkies28.K28Q006.datum141 hm0) ⟨19958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum142 (mem099 Elkies28.K28Q006.datum142 hm1) ⟨19959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum143 (mem099 Elkies28.K28Q006.datum143 hm2) ⟨19960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136985

namespace Row136986
local instance : Fact (Nat.Prime 224233) := ⟨Elkies28.K28Q006.datum146.prime⟩
noncomputable def split : SplitData 224233 where
  t0 := Elkies28.K28Q006.datum146.translatedRoot
  t1 := Elkies28.K28Q006.datum147.translatedRoot
  t2 := Elkies28.K28Q006.datum148.translatedRoot
  exponent := Elkies28.K28Q006.datum146.exponent
  root0 := Elkies28.K28Q006.datum146.root
  root1 := Elkies28.K28Q006.datum147.root
  root2 := Elkies28.K28Q006.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19963, by decide⟩ ⟨19964, by decide⟩ ⟨19965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136986) = [(19963, 2), (19964, 2), (19965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum146 (mem099 Elkies28.K28Q006.datum146 hm0) ⟨19963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum147 (mem099 Elkies28.K28Q006.datum147 hm1) ⟨19964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum148 (mem099 Elkies28.K28Q006.datum148 hm2) ⟨19965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136986

namespace Row136987
local instance : Fact (Nat.Prime 224239) := ⟨Elkies28.K28Q006.datum149.prime⟩
noncomputable def split : SplitData 224239 where
  t0 := Elkies28.K28Q006.datum149.translatedRoot
  t1 := Elkies28.K28Q006.datum150.translatedRoot
  t2 := Elkies28.K28Q006.datum151.translatedRoot
  exponent := Elkies28.K28Q006.datum149.exponent
  root0 := Elkies28.K28Q006.datum149.root
  root1 := Elkies28.K28Q006.datum150.root
  root2 := Elkies28.K28Q006.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19966, by decide⟩ ⟨19967, by decide⟩ ⟨19968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136987) = [(19966, 2), (19967, 2), (19968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum149 (mem099 Elkies28.K28Q006.datum149 hm0) ⟨19966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum150 (mem099 Elkies28.K28Q006.datum150 hm1) ⟨19967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum151 (mem099 Elkies28.K28Q006.datum151 hm2) ⟨19968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136987

namespace Row136988
local instance : Fact (Nat.Prime 224251) := ⟨Elkies28.K28Q006.datum152.prime⟩
noncomputable def split : SplitData 224251 where
  t0 := Elkies28.K28Q006.datum152.translatedRoot
  t1 := Elkies28.K28Q006.datum153.translatedRoot
  t2 := Elkies28.K28Q006.datum154.translatedRoot
  exponent := Elkies28.K28Q006.datum152.exponent
  root0 := Elkies28.K28Q006.datum152.root
  root1 := Elkies28.K28Q006.datum153.root
  root2 := Elkies28.K28Q006.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19969, by decide⟩ ⟨19970, by decide⟩ ⟨19971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136988) = [(19969, 2), (19970, 2), (19971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum152 (mem099 Elkies28.K28Q006.datum152 hm0) ⟨19969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum153 (mem099 Elkies28.K28Q006.datum153 hm1) ⟨19970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum154 (mem099 Elkies28.K28Q006.datum154 hm2) ⟨19971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136988

namespace Row136989
local instance : Fact (Nat.Prime 224261) := ⟨Elkies28.K28Q006.datum155.prime⟩
noncomputable def split : SplitData 224261 where
  t0 := Elkies28.K28Q006.datum155.translatedRoot
  t1 := Elkies28.K28Q006.datum156.translatedRoot
  t2 := Elkies28.K28Q006.datum157.translatedRoot
  exponent := Elkies28.K28Q006.datum155.exponent
  root0 := Elkies28.K28Q006.datum155.root
  root1 := Elkies28.K28Q006.datum156.root
  root2 := Elkies28.K28Q006.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19972, by decide⟩ ⟨19973, by decide⟩ ⟨19974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136989) = [(19972, 2), (19973, 2), (19974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum155 (mem099 Elkies28.K28Q006.datum155 hm0) ⟨19972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum156 (mem099 Elkies28.K28Q006.datum156 hm1) ⟨19973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum157 (mem099 Elkies28.K28Q006.datum157 hm2) ⟨19974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136989

namespace Row136990
local instance : Fact (Nat.Prime 224303) := ⟨Elkies28.K28Q006.datum161.prime⟩
noncomputable def split : SplitData 224303 where
  t0 := Elkies28.K28Q006.datum161.translatedRoot
  t1 := Elkies28.K28Q006.datum162.translatedRoot
  t2 := Elkies28.K28Q006.datum163.translatedRoot
  exponent := Elkies28.K28Q006.datum161.exponent
  root0 := Elkies28.K28Q006.datum161.root
  root1 := Elkies28.K28Q006.datum162.root
  root2 := Elkies28.K28Q006.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19978, by decide⟩ ⟨19979, by decide⟩ ⟨19980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136990) = [(19978, 2), (19979, 2), (19980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum161 (mem099 Elkies28.K28Q006.datum161 hm0) ⟨19978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum162 (mem099 Elkies28.K28Q006.datum162 hm1) ⟨19979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum163 (mem099 Elkies28.K28Q006.datum163 hm2) ⟨19980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136990

namespace Row136991
local instance : Fact (Nat.Prime 224429) := ⟨Elkies28.K28Q006.datum170.prime⟩
noncomputable def split : SplitData 224429 where
  t0 := Elkies28.K28Q006.datum170.translatedRoot
  t1 := Elkies28.K28Q006.datum171.translatedRoot
  t2 := Elkies28.K28Q006.datum172.translatedRoot
  exponent := Elkies28.K28Q006.datum170.exponent
  root0 := Elkies28.K28Q006.datum170.root
  root1 := Elkies28.K28Q006.datum171.root
  root2 := Elkies28.K28Q006.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19987, by decide⟩ ⟨19988, by decide⟩ ⟨19989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136991) = [(19987, 2), (19988, 2), (19989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum170 (mem099 Elkies28.K28Q006.datum170 hm0) ⟨19987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum171 (mem099 Elkies28.K28Q006.datum171 hm1) ⟨19988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum172 (mem099 Elkies28.K28Q006.datum172 hm2) ⟨19989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136991

namespace Row136992
local instance : Fact (Nat.Prime 224467) := ⟨Elkies28.K28Q006.datum173.prime⟩
noncomputable def split : SplitData 224467 where
  t0 := Elkies28.K28Q006.datum173.translatedRoot
  t1 := Elkies28.K28Q006.datum174.translatedRoot
  t2 := Elkies28.K28Q006.datum175.translatedRoot
  exponent := Elkies28.K28Q006.datum173.exponent
  root0 := Elkies28.K28Q006.datum173.root
  root1 := Elkies28.K28Q006.datum174.root
  root2 := Elkies28.K28Q006.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19990, by decide⟩ ⟨19991, by decide⟩ ⟨19992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136992) = [(19990, 2), (19991, 2), (19992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum173 (mem099 Elkies28.K28Q006.datum173 hm0) ⟨19990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum174 (mem099 Elkies28.K28Q006.datum174 hm1) ⟨19991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum175 (mem099 Elkies28.K28Q006.datum175 hm2) ⟨19992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136992

namespace Row136993
local instance : Fact (Nat.Prime 224473) := ⟨Elkies28.K28Q006.datum176.prime⟩
noncomputable def split : SplitData 224473 where
  t0 := Elkies28.K28Q006.datum176.translatedRoot
  t1 := Elkies28.K28Q006.datum177.translatedRoot
  t2 := Elkies28.K28Q006.datum178.translatedRoot
  exponent := Elkies28.K28Q006.datum176.exponent
  root0 := Elkies28.K28Q006.datum176.root
  root1 := Elkies28.K28Q006.datum177.root
  root2 := Elkies28.K28Q006.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19993, by decide⟩ ⟨19994, by decide⟩ ⟨19995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136993) = [(19993, 2), (19994, 2), (19995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum176 (mem099 Elkies28.K28Q006.datum176 hm0) ⟨19993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum177 (mem099 Elkies28.K28Q006.datum177 hm1) ⟨19994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum178 (mem099 Elkies28.K28Q006.datum178 hm2) ⟨19995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136993

namespace Row136994
local instance : Fact (Nat.Prime 224527) := ⟨Elkies28.K28Q006.datum181.prime⟩
noncomputable def split : SplitData 224527 where
  t0 := Elkies28.K28Q006.datum181.translatedRoot
  t1 := Elkies28.K28Q006.datum182.translatedRoot
  t2 := Elkies28.K28Q006.datum183.translatedRoot
  exponent := Elkies28.K28Q006.datum181.exponent
  root0 := Elkies28.K28Q006.datum181.root
  root1 := Elkies28.K28Q006.datum182.root
  root2 := Elkies28.K28Q006.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19998, by decide⟩ ⟨19999, by decide⟩ ⟨20000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136994) = [(19998, 2), (19999, 2), (20000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ Elkies28.K28C099.rawData := by simp [Elkies28.K28C099.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum181 (mem099 Elkies28.K28Q006.datum181 hm0) ⟨19998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum182 (mem099 Elkies28.K28Q006.datum182 hm1) ⟨19999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum183 (mem100 Elkies28.K28Q006.datum183 hm2) ⟨20000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136994

namespace Row136995
local instance : Fact (Nat.Prime 224737) := ⟨Elkies28.K28Q006.datum193.prime⟩
noncomputable def split : SplitData 224737 where
  t0 := Elkies28.K28Q006.datum193.translatedRoot
  t1 := Elkies28.K28Q006.datum194.translatedRoot
  t2 := Elkies28.K28Q006.datum195.translatedRoot
  exponent := Elkies28.K28Q006.datum193.exponent
  root0 := Elkies28.K28Q006.datum193.root
  root1 := Elkies28.K28Q006.datum194.root
  root2 := Elkies28.K28Q006.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20010, by decide⟩ ⟨20011, by decide⟩ ⟨20012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136995) = [(20010, 2), (20011, 2), (20012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum193 (mem100 Elkies28.K28Q006.datum193 hm0) ⟨20010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum194 (mem100 Elkies28.K28Q006.datum194 hm1) ⟨20011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum195 (mem100 Elkies28.K28Q006.datum195 hm2) ⟨20012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136995

namespace Row136996
local instance : Fact (Nat.Prime 224897) := ⟨Elkies28.K28Q006.datum204.prime⟩
noncomputable def split : SplitData 224897 where
  t0 := Elkies28.K28Q006.datum204.translatedRoot
  t1 := Elkies28.K28Q006.datum205.translatedRoot
  t2 := Elkies28.K28Q006.datum206.translatedRoot
  exponent := Elkies28.K28Q006.datum204.exponent
  root0 := Elkies28.K28Q006.datum204.root
  root1 := Elkies28.K28Q006.datum205.root
  root2 := Elkies28.K28Q006.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20021, by decide⟩ ⟨20022, by decide⟩ ⟨20023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136996) = [(20021, 2), (20022, 2), (20023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum204 (mem100 Elkies28.K28Q006.datum204 hm0) ⟨20021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum205 (mem100 Elkies28.K28Q006.datum205 hm1) ⟨20022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum206 (mem100 Elkies28.K28Q006.datum206 hm2) ⟨20023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136996

namespace Row136997
local instance : Fact (Nat.Prime 224911) := ⟨Elkies28.K28Q006.datum207.prime⟩
noncomputable def split : SplitData 224911 where
  t0 := Elkies28.K28Q006.datum207.translatedRoot
  t1 := Elkies28.K28Q006.datum208.translatedRoot
  t2 := Elkies28.K28Q006.datum209.translatedRoot
  exponent := Elkies28.K28Q006.datum207.exponent
  root0 := Elkies28.K28Q006.datum207.root
  root1 := Elkies28.K28Q006.datum208.root
  root2 := Elkies28.K28Q006.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20024, by decide⟩ ⟨20025, by decide⟩ ⟨20026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136997) = [(20024, 2), (20025, 2), (20026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum207 (mem100 Elkies28.K28Q006.datum207 hm0) ⟨20024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum208 (mem100 Elkies28.K28Q006.datum208 hm1) ⟨20025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum209 (mem100 Elkies28.K28Q006.datum209 hm2) ⟨20026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136997

namespace Row136998
local instance : Fact (Nat.Prime 224929) := ⟨Elkies28.K28Q006.datum210.prime⟩
noncomputable def split : SplitData 224929 where
  t0 := Elkies28.K28Q006.datum210.translatedRoot
  t1 := Elkies28.K28Q006.datum211.translatedRoot
  t2 := Elkies28.K28Q006.datum212.translatedRoot
  exponent := Elkies28.K28Q006.datum210.exponent
  root0 := Elkies28.K28Q006.datum210.root
  root1 := Elkies28.K28Q006.datum211.root
  root2 := Elkies28.K28Q006.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20027, by decide⟩ ⟨20028, by decide⟩ ⟨20029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136998) = [(20027, 2), (20028, 2), (20029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum210 (mem100 Elkies28.K28Q006.datum210 hm0) ⟨20027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum211 (mem100 Elkies28.K28Q006.datum211 hm1) ⟨20028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum212 (mem100 Elkies28.K28Q006.datum212 hm2) ⟨20029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136998

namespace Row136999
local instance : Fact (Nat.Prime 225109) := ⟨Elkies28.K28Q006.datum221.prime⟩
noncomputable def split : SplitData 225109 where
  t0 := Elkies28.K28Q006.datum221.translatedRoot
  t1 := Elkies28.K28Q006.datum222.translatedRoot
  t2 := Elkies28.K28Q006.datum223.translatedRoot
  exponent := Elkies28.K28Q006.datum221.exponent
  root0 := Elkies28.K28Q006.datum221.root
  root1 := Elkies28.K28Q006.datum222.root
  root2 := Elkies28.K28Q006.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20038, by decide⟩ ⟨20039, by decide⟩ ⟨20040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136999) = [(20038, 2), (20039, 2), (20040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum221 (mem100 Elkies28.K28Q006.datum221 hm0) ⟨20038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum222 (mem100 Elkies28.K28Q006.datum222 hm1) ⟨20039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum223 (mem100 Elkies28.K28Q006.datum223 hm2) ⟨20040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136999

namespace Row137000
local instance : Fact (Nat.Prime 225227) := ⟨Elkies28.K28Q006.datum231.prime⟩
noncomputable def split : SplitData 225227 where
  t0 := Elkies28.K28Q006.datum231.translatedRoot
  t1 := Elkies28.K28Q006.datum232.translatedRoot
  t2 := Elkies28.K28Q006.datum233.translatedRoot
  exponent := Elkies28.K28Q006.datum231.exponent
  root0 := Elkies28.K28Q006.datum231.root
  root1 := Elkies28.K28Q006.datum232.root
  root2 := Elkies28.K28Q006.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20048, by decide⟩ ⟨20049, by decide⟩ ⟨20050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137000) = [(20048, 2), (20049, 2), (20050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum231 (mem100 Elkies28.K28Q006.datum231 hm0) ⟨20048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum232 (mem100 Elkies28.K28Q006.datum232 hm1) ⟨20049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum233 (mem100 Elkies28.K28Q006.datum233 hm2) ⟨20050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137000

namespace Row137001
local instance : Fact (Nat.Prime 225263) := ⟨Elkies28.K28Q006.datum235.prime⟩
noncomputable def split : SplitData 225263 where
  t0 := Elkies28.K28Q006.datum235.translatedRoot
  t1 := Elkies28.K28Q006.datum236.translatedRoot
  t2 := Elkies28.K28Q006.datum237.translatedRoot
  exponent := Elkies28.K28Q006.datum235.exponent
  root0 := Elkies28.K28Q006.datum235.root
  root1 := Elkies28.K28Q006.datum236.root
  root2 := Elkies28.K28Q006.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20052, by decide⟩ ⟨20053, by decide⟩ ⟨20054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137001) = [(20052, 2), (20053, 2), (20054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum235 (mem100 Elkies28.K28Q006.datum235 hm0) ⟨20052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum236 (mem100 Elkies28.K28Q006.datum236 hm1) ⟨20053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum237 (mem100 Elkies28.K28Q006.datum237 hm2) ⟨20054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137001

namespace Row137002
local instance : Fact (Nat.Prime 225347) := ⟨Elkies28.K28Q006.datum243.prime⟩
noncomputable def split : SplitData 225347 where
  t0 := Elkies28.K28Q006.datum243.translatedRoot
  t1 := Elkies28.K28Q006.datum244.translatedRoot
  t2 := Elkies28.K28Q006.datum245.translatedRoot
  exponent := Elkies28.K28Q006.datum243.exponent
  root0 := Elkies28.K28Q006.datum243.root
  root1 := Elkies28.K28Q006.datum244.root
  root2 := Elkies28.K28Q006.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20060, by decide⟩ ⟨20061, by decide⟩ ⟨20062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137002) = [(20060, 2), (20061, 2), (20062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum243 (mem100 Elkies28.K28Q006.datum243 hm0) ⟨20060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum244 (mem100 Elkies28.K28Q006.datum244 hm1) ⟨20061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum245 (mem100 Elkies28.K28Q006.datum245 hm2) ⟨20062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137002

namespace Row137003
local instance : Fact (Nat.Prime 225353) := ⟨Elkies28.K28Q006.datum247.prime⟩
noncomputable def split : SplitData 225353 where
  t0 := Elkies28.K28Q006.datum247.translatedRoot
  t1 := Elkies28.K28Q006.datum248.translatedRoot
  t2 := Elkies28.K28Q006.datum249.translatedRoot
  exponent := Elkies28.K28Q006.datum247.exponent
  root0 := Elkies28.K28Q006.datum247.root
  root1 := Elkies28.K28Q006.datum248.root
  root2 := Elkies28.K28Q006.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20064, by decide⟩ ⟨20065, by decide⟩ ⟨20066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137003) = [(20064, 2), (20065, 2), (20066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum247 (mem100 Elkies28.K28Q006.datum247 hm0) ⟨20064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum248 (mem100 Elkies28.K28Q006.datum248 hm1) ⟨20065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum249 (mem100 Elkies28.K28Q006.datum249 hm2) ⟨20066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137003

namespace Row137004
local instance : Fact (Nat.Prime 225371) := ⟨Elkies28.K28Q006.datum250.prime⟩
noncomputable def split : SplitData 225371 where
  t0 := Elkies28.K28Q006.datum250.translatedRoot
  t1 := Elkies28.K28Q006.datum251.translatedRoot
  t2 := Elkies28.K28Q006.datum252.translatedRoot
  exponent := Elkies28.K28Q006.datum250.exponent
  root0 := Elkies28.K28Q006.datum250.root
  root1 := Elkies28.K28Q006.datum251.root
  root2 := Elkies28.K28Q006.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20067, by decide⟩ ⟨20068, by decide⟩ ⟨20069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137004) = [(20067, 2), (20068, 2), (20069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum250 (mem100 Elkies28.K28Q006.datum250 hm0) ⟨20067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum251 (mem100 Elkies28.K28Q006.datum251 hm1) ⟨20068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum252 (mem100 Elkies28.K28Q006.datum252 hm2) ⟨20069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137004

namespace Row137005
local instance : Fact (Nat.Prime 225373) := ⟨Elkies28.K28Q006.datum253.prime⟩
noncomputable def split : SplitData 225373 where
  t0 := Elkies28.K28Q006.datum253.translatedRoot
  t1 := Elkies28.K28Q006.datum254.translatedRoot
  t2 := Elkies28.K28Q006.datum255.translatedRoot
  exponent := Elkies28.K28Q006.datum253.exponent
  root0 := Elkies28.K28Q006.datum253.root
  root1 := Elkies28.K28Q006.datum254.root
  root2 := Elkies28.K28Q006.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20070, by decide⟩ ⟨20071, by decide⟩ ⟨20072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137005) = [(20070, 2), (20071, 2), (20072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum253 (mem100 Elkies28.K28Q006.datum253 hm0) ⟨20070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum254 (mem100 Elkies28.K28Q006.datum254 hm1) ⟨20071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum255 (mem100 Elkies28.K28Q006.datum255 hm2) ⟨20072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137005

namespace Row137006
local instance : Fact (Nat.Prime 225493) := ⟨Elkies28.K28Q006.datum259.prime⟩
noncomputable def split : SplitData 225493 where
  t0 := Elkies28.K28Q006.datum259.translatedRoot
  t1 := Elkies28.K28Q006.datum260.translatedRoot
  t2 := Elkies28.K28Q006.datum261.translatedRoot
  exponent := Elkies28.K28Q006.datum259.exponent
  root0 := Elkies28.K28Q006.datum259.root
  root1 := Elkies28.K28Q006.datum260.root
  root2 := Elkies28.K28Q006.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20076, by decide⟩ ⟨20077, by decide⟩ ⟨20078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137006) = [(20076, 2), (20077, 2), (20078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum259 (mem100 Elkies28.K28Q006.datum259 hm0) ⟨20076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum260 (mem100 Elkies28.K28Q006.datum260 hm1) ⟨20077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum261 (mem100 Elkies28.K28Q006.datum261 hm2) ⟨20078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137006

namespace Row137007
local instance : Fact (Nat.Prime 225499) := ⟨Elkies28.K28Q006.datum262.prime⟩
noncomputable def split : SplitData 225499 where
  t0 := Elkies28.K28Q006.datum262.translatedRoot
  t1 := Elkies28.K28Q006.datum263.translatedRoot
  t2 := Elkies28.K28Q006.datum264.translatedRoot
  exponent := Elkies28.K28Q006.datum262.exponent
  root0 := Elkies28.K28Q006.datum262.root
  root1 := Elkies28.K28Q006.datum263.root
  root2 := Elkies28.K28Q006.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20079, by decide⟩ ⟨20080, by decide⟩ ⟨20081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137007) = [(20079, 2), (20080, 2), (20081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum262 (mem100 Elkies28.K28Q006.datum262 hm0) ⟨20079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum263 (mem100 Elkies28.K28Q006.datum263 hm1) ⟨20080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum264 (mem100 Elkies28.K28Q006.datum264 hm2) ⟨20081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137007

namespace Row137008
local instance : Fact (Nat.Prime 225529) := ⟨Elkies28.K28Q006.datum268.prime⟩
noncomputable def split : SplitData 225529 where
  t0 := Elkies28.K28Q006.datum268.translatedRoot
  t1 := Elkies28.K28Q006.datum269.translatedRoot
  t2 := Elkies28.K28Q006.datum270.translatedRoot
  exponent := Elkies28.K28Q006.datum268.exponent
  root0 := Elkies28.K28Q006.datum268.root
  root1 := Elkies28.K28Q006.datum269.root
  root2 := Elkies28.K28Q006.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20085, by decide⟩ ⟨20086, by decide⟩ ⟨20087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137008) = [(20085, 2), (20086, 2), (20087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum268 (mem100 Elkies28.K28Q006.datum268 hm0) ⟨20085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum269 (mem100 Elkies28.K28Q006.datum269 hm1) ⟨20086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum270 (mem100 Elkies28.K28Q006.datum270 hm2) ⟨20087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137008

namespace Row137009
local instance : Fact (Nat.Prime 225637) := ⟨Elkies28.K28Q006.datum275.prime⟩
noncomputable def split : SplitData 225637 where
  t0 := Elkies28.K28Q006.datum275.translatedRoot
  t1 := Elkies28.K28Q006.datum276.translatedRoot
  t2 := Elkies28.K28Q006.datum277.translatedRoot
  exponent := Elkies28.K28Q006.datum275.exponent
  root0 := Elkies28.K28Q006.datum275.root
  root1 := Elkies28.K28Q006.datum276.root
  root2 := Elkies28.K28Q006.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20092, by decide⟩ ⟨20093, by decide⟩ ⟨20094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137009) = [(20092, 2), (20093, 2), (20094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum275 (mem100 Elkies28.K28Q006.datum275 hm0) ⟨20092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum276 (mem100 Elkies28.K28Q006.datum276 hm1) ⟨20093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum277 (mem100 Elkies28.K28Q006.datum277 hm2) ⟨20094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137009

namespace Row137010
local instance : Fact (Nat.Prime 225671) := ⟨Elkies28.K28Q006.datum278.prime⟩
noncomputable def split : SplitData 225671 where
  t0 := Elkies28.K28Q006.datum278.translatedRoot
  t1 := Elkies28.K28Q006.datum279.translatedRoot
  t2 := Elkies28.K28Q006.datum280.translatedRoot
  exponent := Elkies28.K28Q006.datum278.exponent
  root0 := Elkies28.K28Q006.datum278.root
  root1 := Elkies28.K28Q006.datum279.root
  root2 := Elkies28.K28Q006.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20095, by decide⟩ ⟨20096, by decide⟩ ⟨20097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137010) = [(20095, 2), (20096, 2), (20097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum278 (mem100 Elkies28.K28Q006.datum278 hm0) ⟨20095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum279 (mem100 Elkies28.K28Q006.datum279 hm1) ⟨20096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum280 (mem100 Elkies28.K28Q006.datum280 hm2) ⟨20097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137010

namespace Row137011
local instance : Fact (Nat.Prime 225749) := ⟨Elkies28.K28Q006.datum282.prime⟩
noncomputable def split : SplitData 225749 where
  t0 := Elkies28.K28Q006.datum282.translatedRoot
  t1 := Elkies28.K28Q006.datum283.translatedRoot
  t2 := Elkies28.K28Q006.datum284.translatedRoot
  exponent := Elkies28.K28Q006.datum282.exponent
  root0 := Elkies28.K28Q006.datum282.root
  root1 := Elkies28.K28Q006.datum283.root
  root2 := Elkies28.K28Q006.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20099, by decide⟩ ⟨20100, by decide⟩ ⟨20101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137011) = [(20099, 2), (20100, 2), (20101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum282 (mem100 Elkies28.K28Q006.datum282 hm0) ⟨20099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum283 (mem100 Elkies28.K28Q006.datum283 hm1) ⟨20100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum284 (mem100 Elkies28.K28Q006.datum284 hm2) ⟨20101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137011

namespace Row137012
local instance : Fact (Nat.Prime 225859) := ⟨Elkies28.K28Q006.datum290.prime⟩
noncomputable def split : SplitData 225859 where
  t0 := Elkies28.K28Q006.datum290.translatedRoot
  t1 := Elkies28.K28Q006.datum291.translatedRoot
  t2 := Elkies28.K28Q006.datum292.translatedRoot
  exponent := Elkies28.K28Q006.datum290.exponent
  root0 := Elkies28.K28Q006.datum290.root
  root1 := Elkies28.K28Q006.datum291.root
  root2 := Elkies28.K28Q006.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20107, by decide⟩ ⟨20108, by decide⟩ ⟨20109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137012) = [(20107, 2), (20108, 2), (20109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum290 (mem100 Elkies28.K28Q006.datum290 hm0) ⟨20107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum291 (mem100 Elkies28.K28Q006.datum291 hm1) ⟨20108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum292 (mem100 Elkies28.K28Q006.datum292 hm2) ⟨20109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137012

namespace Row137013
local instance : Fact (Nat.Prime 225871) := ⟨Elkies28.K28Q006.datum293.prime⟩
noncomputable def split : SplitData 225871 where
  t0 := Elkies28.K28Q006.datum293.translatedRoot
  t1 := Elkies28.K28Q006.datum294.translatedRoot
  t2 := Elkies28.K28Q006.datum295.translatedRoot
  exponent := Elkies28.K28Q006.datum293.exponent
  root0 := Elkies28.K28Q006.datum293.root
  root1 := Elkies28.K28Q006.datum294.root
  root2 := Elkies28.K28Q006.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20110, by decide⟩ ⟨20111, by decide⟩ ⟨20112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137013) = [(20110, 2), (20111, 2), (20112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum293 (mem100 Elkies28.K28Q006.datum293 hm0) ⟨20110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum294 (mem100 Elkies28.K28Q006.datum294 hm1) ⟨20111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum295 (mem100 Elkies28.K28Q006.datum295 hm2) ⟨20112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137013

namespace Row137014
local instance : Fact (Nat.Prime 225889) := ⟨Elkies28.K28Q006.datum296.prime⟩
noncomputable def split : SplitData 225889 where
  t0 := Elkies28.K28Q006.datum296.translatedRoot
  t1 := Elkies28.K28Q006.datum297.translatedRoot
  t2 := Elkies28.K28Q006.datum298.translatedRoot
  exponent := Elkies28.K28Q006.datum296.exponent
  root0 := Elkies28.K28Q006.datum296.root
  root1 := Elkies28.K28Q006.datum297.root
  root2 := Elkies28.K28Q006.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20113, by decide⟩ ⟨20114, by decide⟩ ⟨20115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137014) = [(20113, 2), (20114, 2), (20115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum296 (mem100 Elkies28.K28Q006.datum296 hm0) ⟨20113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum297 (mem100 Elkies28.K28Q006.datum297 hm1) ⟨20114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum298 (mem100 Elkies28.K28Q006.datum298 hm2) ⟨20115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137014

namespace Row137015
local instance : Fact (Nat.Prime 225931) := ⟨Elkies28.K28Q006.datum300.prime⟩
noncomputable def split : SplitData 225931 where
  t0 := Elkies28.K28Q006.datum300.translatedRoot
  t1 := Elkies28.K28Q006.datum301.translatedRoot
  t2 := Elkies28.K28Q006.datum302.translatedRoot
  exponent := Elkies28.K28Q006.datum300.exponent
  root0 := Elkies28.K28Q006.datum300.root
  root1 := Elkies28.K28Q006.datum301.root
  root2 := Elkies28.K28Q006.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20117, by decide⟩ ⟨20118, by decide⟩ ⟨20119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137015) = [(20117, 2), (20118, 2), (20119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum300 (mem100 Elkies28.K28Q006.datum300 hm0) ⟨20117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum301 (mem100 Elkies28.K28Q006.datum301 hm1) ⟨20118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum302 (mem100 Elkies28.K28Q006.datum302 hm2) ⟨20119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137015

namespace Row137016
local instance : Fact (Nat.Prime 226007) := ⟨Elkies28.K28Q006.datum307.prime⟩
noncomputable def split : SplitData 226007 where
  t0 := Elkies28.K28Q006.datum307.translatedRoot
  t1 := Elkies28.K28Q006.datum308.translatedRoot
  t2 := Elkies28.K28Q006.datum309.translatedRoot
  exponent := Elkies28.K28Q006.datum307.exponent
  root0 := Elkies28.K28Q006.datum307.root
  root1 := Elkies28.K28Q006.datum308.root
  root2 := Elkies28.K28Q006.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20124, by decide⟩ ⟨20125, by decide⟩ ⟨20126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137016) = [(20124, 2), (20125, 2), (20126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum307 (mem100 Elkies28.K28Q006.datum307 hm0) ⟨20124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum308 (mem100 Elkies28.K28Q006.datum308 hm1) ⟨20125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum309 (mem100 Elkies28.K28Q006.datum309 hm2) ⟨20126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137016

namespace Row137017
local instance : Fact (Nat.Prime 226189) := ⟨Elkies28.K28Q006.datum314.prime⟩
noncomputable def split : SplitData 226189 where
  t0 := Elkies28.K28Q006.datum314.translatedRoot
  t1 := Elkies28.K28Q006.datum315.translatedRoot
  t2 := Elkies28.K28Q006.datum316.translatedRoot
  exponent := Elkies28.K28Q006.datum314.exponent
  root0 := Elkies28.K28Q006.datum314.root
  root1 := Elkies28.K28Q006.datum315.root
  root2 := Elkies28.K28Q006.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20131, by decide⟩ ⟨20132, by decide⟩ ⟨20133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137017) = [(20131, 2), (20132, 2), (20133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum314 (mem100 Elkies28.K28Q006.datum314 hm0) ⟨20131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum315 (mem100 Elkies28.K28Q006.datum315 hm1) ⟨20132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum316 (mem100 Elkies28.K28Q006.datum316 hm2) ⟨20133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137017

namespace Row137018
local instance : Fact (Nat.Prime 226217) := ⟨Elkies28.K28Q006.datum318.prime⟩
noncomputable def split : SplitData 226217 where
  t0 := Elkies28.K28Q006.datum318.translatedRoot
  t1 := Elkies28.K28Q006.datum319.translatedRoot
  t2 := Elkies28.K28Q006.datum320.translatedRoot
  exponent := Elkies28.K28Q006.datum318.exponent
  root0 := Elkies28.K28Q006.datum318.root
  root1 := Elkies28.K28Q006.datum319.root
  root2 := Elkies28.K28Q006.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20135, by decide⟩ ⟨20136, by decide⟩ ⟨20137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137018) = [(20135, 2), (20136, 2), (20137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum318 (mem100 Elkies28.K28Q006.datum318 hm0) ⟨20135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum319 (mem100 Elkies28.K28Q006.datum319 hm1) ⟨20136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum320 (mem100 Elkies28.K28Q006.datum320 hm2) ⟨20137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137018

namespace Row137019
local instance : Fact (Nat.Prime 226267) := ⟨Elkies28.K28Q006.datum323.prime⟩
noncomputable def split : SplitData 226267 where
  t0 := Elkies28.K28Q006.datum323.translatedRoot
  t1 := Elkies28.K28Q006.datum324.translatedRoot
  t2 := Elkies28.K28Q006.datum325.translatedRoot
  exponent := Elkies28.K28Q006.datum323.exponent
  root0 := Elkies28.K28Q006.datum323.root
  root1 := Elkies28.K28Q006.datum324.root
  root2 := Elkies28.K28Q006.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20140, by decide⟩ ⟨20141, by decide⟩ ⟨20142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137019) = [(20140, 2), (20141, 2), (20142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum323 (mem100 Elkies28.K28Q006.datum323 hm0) ⟨20140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum324 (mem100 Elkies28.K28Q006.datum324 hm1) ⟨20141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum325 (mem100 Elkies28.K28Q006.datum325 hm2) ⟨20142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137019

namespace Row137020
local instance : Fact (Nat.Prime 226451) := ⟨Elkies28.K28Q006.datum333.prime⟩
noncomputable def split : SplitData 226451 where
  t0 := Elkies28.K28Q006.datum333.translatedRoot
  t1 := Elkies28.K28Q006.datum334.translatedRoot
  t2 := Elkies28.K28Q006.datum335.translatedRoot
  exponent := Elkies28.K28Q006.datum333.exponent
  root0 := Elkies28.K28Q006.datum333.root
  root1 := Elkies28.K28Q006.datum334.root
  root2 := Elkies28.K28Q006.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20150, by decide⟩ ⟨20151, by decide⟩ ⟨20152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137020) = [(20150, 2), (20151, 2), (20152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum333 (mem100 Elkies28.K28Q006.datum333 hm0) ⟨20150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum334 (mem100 Elkies28.K28Q006.datum334 hm1) ⟨20151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum335 (mem100 Elkies28.K28Q006.datum335 hm2) ⟨20152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137020

namespace Row137021
local instance : Fact (Nat.Prime 226453) := ⟨Elkies28.K28Q006.datum336.prime⟩
noncomputable def split : SplitData 226453 where
  t0 := Elkies28.K28Q006.datum336.translatedRoot
  t1 := Elkies28.K28Q006.datum337.translatedRoot
  t2 := Elkies28.K28Q006.datum338.translatedRoot
  exponent := Elkies28.K28Q006.datum336.exponent
  root0 := Elkies28.K28Q006.datum336.root
  root1 := Elkies28.K28Q006.datum337.root
  root2 := Elkies28.K28Q006.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20153, by decide⟩ ⟨20154, by decide⟩ ⟨20155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137021) = [(20153, 2), (20154, 2), (20155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum336 (mem100 Elkies28.K28Q006.datum336 hm0) ⟨20153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum337 (mem100 Elkies28.K28Q006.datum337 hm1) ⟨20154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum338 (mem100 Elkies28.K28Q006.datum338 hm2) ⟨20155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137021

namespace Row137022
local instance : Fact (Nat.Prime 226463) := ⟨Elkies28.K28Q006.datum339.prime⟩
noncomputable def split : SplitData 226463 where
  t0 := Elkies28.K28Q006.datum339.translatedRoot
  t1 := Elkies28.K28Q006.datum340.translatedRoot
  t2 := Elkies28.K28Q006.datum341.translatedRoot
  exponent := Elkies28.K28Q006.datum339.exponent
  root0 := Elkies28.K28Q006.datum339.root
  root1 := Elkies28.K28Q006.datum340.root
  root2 := Elkies28.K28Q006.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20156, by decide⟩ ⟨20157, by decide⟩ ⟨20158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137022) = [(20156, 2), (20157, 2), (20158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum339 (mem100 Elkies28.K28Q006.datum339 hm0) ⟨20156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum340 (mem100 Elkies28.K28Q006.datum340 hm1) ⟨20157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum341 (mem100 Elkies28.K28Q006.datum341 hm2) ⟨20158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137022

namespace Row137023
local instance : Fact (Nat.Prime 226487) := ⟨Elkies28.K28Q006.datum343.prime⟩
noncomputable def split : SplitData 226487 where
  t0 := Elkies28.K28Q006.datum343.translatedRoot
  t1 := Elkies28.K28Q006.datum344.translatedRoot
  t2 := Elkies28.K28Q006.datum345.translatedRoot
  exponent := Elkies28.K28Q006.datum343.exponent
  root0 := Elkies28.K28Q006.datum343.root
  root1 := Elkies28.K28Q006.datum344.root
  root2 := Elkies28.K28Q006.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20160, by decide⟩ ⟨20161, by decide⟩ ⟨20162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137023) = [(20160, 2), (20161, 2), (20162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum343 (mem100 Elkies28.K28Q006.datum343 hm0) ⟨20160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum344 (mem100 Elkies28.K28Q006.datum344 hm1) ⟨20161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum345 (mem100 Elkies28.K28Q006.datum345 hm2) ⟨20162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137023

namespace Row137024
local instance : Fact (Nat.Prime 226631) := ⟨Elkies28.K28Q006.datum349.prime⟩
noncomputable def split : SplitData 226631 where
  t0 := Elkies28.K28Q006.datum349.translatedRoot
  t1 := Elkies28.K28Q006.datum350.translatedRoot
  t2 := Elkies28.K28Q006.datum351.translatedRoot
  exponent := Elkies28.K28Q006.datum349.exponent
  root0 := Elkies28.K28Q006.datum349.root
  root1 := Elkies28.K28Q006.datum350.root
  root2 := Elkies28.K28Q006.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20166, by decide⟩ ⟨20167, by decide⟩ ⟨20168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137024) = [(20166, 2), (20167, 2), (20168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum349 (mem100 Elkies28.K28Q006.datum349 hm0) ⟨20166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum350 (mem100 Elkies28.K28Q006.datum350 hm1) ⟨20167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum351 (mem100 Elkies28.K28Q006.datum351 hm2) ⟨20168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137024

namespace Row137025
local instance : Fact (Nat.Prime 226777) := ⟨Elkies28.K28Q006.datum357.prime⟩
noncomputable def split : SplitData 226777 where
  t0 := Elkies28.K28Q006.datum357.translatedRoot
  t1 := Elkies28.K28Q006.datum358.translatedRoot
  t2 := Elkies28.K28Q006.datum359.translatedRoot
  exponent := Elkies28.K28Q006.datum357.exponent
  root0 := Elkies28.K28Q006.datum357.root
  root1 := Elkies28.K28Q006.datum358.root
  root2 := Elkies28.K28Q006.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20174, by decide⟩ ⟨20175, by decide⟩ ⟨20176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137025) = [(20174, 2), (20175, 2), (20176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum357 (mem100 Elkies28.K28Q006.datum357 hm0) ⟨20174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum358 (mem100 Elkies28.K28Q006.datum358 hm1) ⟨20175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum359 (mem100 Elkies28.K28Q006.datum359 hm2) ⟨20176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137025

namespace Row137026
local instance : Fact (Nat.Prime 226783) := ⟨Elkies28.K28Q006.datum360.prime⟩
noncomputable def split : SplitData 226783 where
  t0 := Elkies28.K28Q006.datum360.translatedRoot
  t1 := Elkies28.K28Q006.datum361.translatedRoot
  t2 := Elkies28.K28Q006.datum362.translatedRoot
  exponent := Elkies28.K28Q006.datum360.exponent
  root0 := Elkies28.K28Q006.datum360.root
  root1 := Elkies28.K28Q006.datum361.root
  root2 := Elkies28.K28Q006.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20177, by decide⟩ ⟨20178, by decide⟩ ⟨20179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137026) = [(20177, 2), (20178, 2), (20179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum360 (mem100 Elkies28.K28Q006.datum360 hm0) ⟨20177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum361 (mem100 Elkies28.K28Q006.datum361 hm1) ⟨20178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum362 (mem100 Elkies28.K28Q006.datum362 hm2) ⟨20179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137026

namespace Row137027
local instance : Fact (Nat.Prime 227011) := ⟨Elkies28.K28Q006.datum374.prime⟩
noncomputable def split : SplitData 227011 where
  t0 := Elkies28.K28Q006.datum374.translatedRoot
  t1 := Elkies28.K28Q006.datum375.translatedRoot
  t2 := Elkies28.K28Q006.datum376.translatedRoot
  exponent := Elkies28.K28Q006.datum374.exponent
  root0 := Elkies28.K28Q006.datum374.root
  root1 := Elkies28.K28Q006.datum375.root
  root2 := Elkies28.K28Q006.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20191, by decide⟩ ⟨20192, by decide⟩ ⟨20193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137027) = [(20191, 2), (20192, 2), (20193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ Elkies28.K28C100.rawData := by simp [Elkies28.K28C100.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum374 (mem100 Elkies28.K28Q006.datum374 hm0) ⟨20191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum375 (mem100 Elkies28.K28Q006.datum375 hm1) ⟨20192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q006.datum376 (mem100 Elkies28.K28Q006.datum376 hm2) ⟨20193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137027

namespace Row137028
local instance : Fact (Nat.Prime 227453) := ⟨Elkies28.K28Q006.datum399.prime⟩
noncomputable def split : SplitData 227453 where
  t0 := Elkies28.K28Q006.datum399.translatedRoot
  t1 := Elkies28.K28Q007.datum000.translatedRoot
  t2 := Elkies28.K28Q007.datum001.translatedRoot
  exponent := Elkies28.K28Q006.datum399.exponent
  root0 := Elkies28.K28Q006.datum399.root
  root1 := Elkies28.K28Q007.datum000.root
  root2 := Elkies28.K28Q007.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20216, by decide⟩ ⟨20217, by decide⟩ ⟨20218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137028) = [(20216, 2), (20217, 2), (20218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q006.datum399 (mem101 Elkies28.K28Q006.datum399 hm0) ⟨20216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum000 (mem101 Elkies28.K28Q007.datum000 hm1) ⟨20217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum001 (mem101 Elkies28.K28Q007.datum001 hm2) ⟨20218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137028

namespace Row137029
local instance : Fact (Nat.Prime 227533) := ⟨Elkies28.K28Q007.datum009.prime⟩
noncomputable def split : SplitData 227533 where
  t0 := Elkies28.K28Q007.datum009.translatedRoot
  t1 := Elkies28.K28Q007.datum010.translatedRoot
  t2 := Elkies28.K28Q007.datum011.translatedRoot
  exponent := Elkies28.K28Q007.datum009.exponent
  root0 := Elkies28.K28Q007.datum009.root
  root1 := Elkies28.K28Q007.datum010.root
  root2 := Elkies28.K28Q007.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20226, by decide⟩ ⟨20227, by decide⟩ ⟨20228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137029) = [(20226, 2), (20227, 2), (20228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum009 (mem101 Elkies28.K28Q007.datum009 hm0) ⟨20226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum010 (mem101 Elkies28.K28Q007.datum010 hm1) ⟨20227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum011 (mem101 Elkies28.K28Q007.datum011 hm2) ⟨20228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137029

namespace Row137030
local instance : Fact (Nat.Prime 227569) := ⟨Elkies28.K28Q007.datum013.prime⟩
noncomputable def split : SplitData 227569 where
  t0 := Elkies28.K28Q007.datum013.translatedRoot
  t1 := Elkies28.K28Q007.datum014.translatedRoot
  t2 := Elkies28.K28Q007.datum015.translatedRoot
  exponent := Elkies28.K28Q007.datum013.exponent
  root0 := Elkies28.K28Q007.datum013.root
  root1 := Elkies28.K28Q007.datum014.root
  root2 := Elkies28.K28Q007.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20230, by decide⟩ ⟨20231, by decide⟩ ⟨20232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137030) = [(20230, 2), (20231, 2), (20232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum013 (mem101 Elkies28.K28Q007.datum013 hm0) ⟨20230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum014 (mem101 Elkies28.K28Q007.datum014 hm1) ⟨20231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum015 (mem101 Elkies28.K28Q007.datum015 hm2) ⟨20232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137030

namespace Row137031
local instance : Fact (Nat.Prime 227597) := ⟨Elkies28.K28Q007.datum016.prime⟩
noncomputable def split : SplitData 227597 where
  t0 := Elkies28.K28Q007.datum016.translatedRoot
  t1 := Elkies28.K28Q007.datum017.translatedRoot
  t2 := Elkies28.K28Q007.datum018.translatedRoot
  exponent := Elkies28.K28Q007.datum016.exponent
  root0 := Elkies28.K28Q007.datum016.root
  root1 := Elkies28.K28Q007.datum017.root
  root2 := Elkies28.K28Q007.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20233, by decide⟩ ⟨20234, by decide⟩ ⟨20235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137031) = [(20233, 2), (20234, 2), (20235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum016 (mem101 Elkies28.K28Q007.datum016 hm0) ⟨20233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum017 (mem101 Elkies28.K28Q007.datum017 hm1) ⟨20234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum018 (mem101 Elkies28.K28Q007.datum018 hm2) ⟨20235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137031

namespace Row137032
local instance : Fact (Nat.Prime 227609) := ⟨Elkies28.K28Q007.datum020.prime⟩
noncomputable def split : SplitData 227609 where
  t0 := Elkies28.K28Q007.datum020.translatedRoot
  t1 := Elkies28.K28Q007.datum021.translatedRoot
  t2 := Elkies28.K28Q007.datum022.translatedRoot
  exponent := Elkies28.K28Q007.datum020.exponent
  root0 := Elkies28.K28Q007.datum020.root
  root1 := Elkies28.K28Q007.datum021.root
  root2 := Elkies28.K28Q007.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20237, by decide⟩ ⟨20238, by decide⟩ ⟨20239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137032) = [(20237, 2), (20238, 2), (20239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum020 (mem101 Elkies28.K28Q007.datum020 hm0) ⟨20237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum021 (mem101 Elkies28.K28Q007.datum021 hm1) ⟨20238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum022 (mem101 Elkies28.K28Q007.datum022 hm2) ⟨20239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137032

namespace Row137033
local instance : Fact (Nat.Prime 227629) := ⟨Elkies28.K28Q007.datum024.prime⟩
noncomputable def split : SplitData 227629 where
  t0 := Elkies28.K28Q007.datum024.translatedRoot
  t1 := Elkies28.K28Q007.datum025.translatedRoot
  t2 := Elkies28.K28Q007.datum026.translatedRoot
  exponent := Elkies28.K28Q007.datum024.exponent
  root0 := Elkies28.K28Q007.datum024.root
  root1 := Elkies28.K28Q007.datum025.root
  root2 := Elkies28.K28Q007.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20241, by decide⟩ ⟨20242, by decide⟩ ⟨20243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137033) = [(20241, 2), (20242, 2), (20243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum024 (mem101 Elkies28.K28Q007.datum024 hm0) ⟨20241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum025 (mem101 Elkies28.K28Q007.datum025 hm1) ⟨20242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum026 (mem101 Elkies28.K28Q007.datum026 hm2) ⟨20243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137033

namespace Row137034
local instance : Fact (Nat.Prime 227653) := ⟨Elkies28.K28Q007.datum028.prime⟩
noncomputable def split : SplitData 227653 where
  t0 := Elkies28.K28Q007.datum028.translatedRoot
  t1 := Elkies28.K28Q007.datum029.translatedRoot
  t2 := Elkies28.K28Q007.datum030.translatedRoot
  exponent := Elkies28.K28Q007.datum028.exponent
  root0 := Elkies28.K28Q007.datum028.root
  root1 := Elkies28.K28Q007.datum029.root
  root2 := Elkies28.K28Q007.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20245, by decide⟩ ⟨20246, by decide⟩ ⟨20247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137034) = [(20245, 2), (20246, 2), (20247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum028 (mem101 Elkies28.K28Q007.datum028 hm0) ⟨20245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum029 (mem101 Elkies28.K28Q007.datum029 hm1) ⟨20246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum030 (mem101 Elkies28.K28Q007.datum030 hm2) ⟨20247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137034

namespace Row137035
local instance : Fact (Nat.Prime 227663) := ⟨Elkies28.K28Q007.datum031.prime⟩
noncomputable def split : SplitData 227663 where
  t0 := Elkies28.K28Q007.datum031.translatedRoot
  t1 := Elkies28.K28Q007.datum032.translatedRoot
  t2 := Elkies28.K28Q007.datum033.translatedRoot
  exponent := Elkies28.K28Q007.datum031.exponent
  root0 := Elkies28.K28Q007.datum031.root
  root1 := Elkies28.K28Q007.datum032.root
  root2 := Elkies28.K28Q007.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20248, by decide⟩ ⟨20249, by decide⟩ ⟨20250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137035) = [(20248, 2), (20249, 2), (20250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum031 (mem101 Elkies28.K28Q007.datum031 hm0) ⟨20248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum032 (mem101 Elkies28.K28Q007.datum032 hm1) ⟨20249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum033 (mem101 Elkies28.K28Q007.datum033 hm2) ⟨20250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137035

namespace Row137036
local instance : Fact (Nat.Prime 227693) := ⟨Elkies28.K28Q007.datum034.prime⟩
noncomputable def split : SplitData 227693 where
  t0 := Elkies28.K28Q007.datum034.translatedRoot
  t1 := Elkies28.K28Q007.datum035.translatedRoot
  t2 := Elkies28.K28Q007.datum036.translatedRoot
  exponent := Elkies28.K28Q007.datum034.exponent
  root0 := Elkies28.K28Q007.datum034.root
  root1 := Elkies28.K28Q007.datum035.root
  root2 := Elkies28.K28Q007.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20251, by decide⟩ ⟨20252, by decide⟩ ⟨20253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137036) = [(20251, 2), (20252, 2), (20253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum034 (mem101 Elkies28.K28Q007.datum034 hm0) ⟨20251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum035 (mem101 Elkies28.K28Q007.datum035 hm1) ⟨20252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum036 (mem101 Elkies28.K28Q007.datum036 hm2) ⟨20253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137036

namespace Row137037
local instance : Fact (Nat.Prime 227849) := ⟨Elkies28.K28Q007.datum043.prime⟩
noncomputable def split : SplitData 227849 where
  t0 := Elkies28.K28Q007.datum043.translatedRoot
  t1 := Elkies28.K28Q007.datum044.translatedRoot
  t2 := Elkies28.K28Q007.datum045.translatedRoot
  exponent := Elkies28.K28Q007.datum043.exponent
  root0 := Elkies28.K28Q007.datum043.root
  root1 := Elkies28.K28Q007.datum044.root
  root2 := Elkies28.K28Q007.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20260, by decide⟩ ⟨20261, by decide⟩ ⟨20262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137037) = [(20260, 2), (20261, 2), (20262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum043 (mem101 Elkies28.K28Q007.datum043 hm0) ⟨20260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum044 (mem101 Elkies28.K28Q007.datum044 hm1) ⟨20261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum045 (mem101 Elkies28.K28Q007.datum045 hm2) ⟨20262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137037

namespace Row137038
local instance : Fact (Nat.Prime 227977) := ⟨Elkies28.K28Q007.datum050.prime⟩
noncomputable def split : SplitData 227977 where
  t0 := Elkies28.K28Q007.datum050.translatedRoot
  t1 := Elkies28.K28Q007.datum051.translatedRoot
  t2 := Elkies28.K28Q007.datum052.translatedRoot
  exponent := Elkies28.K28Q007.datum050.exponent
  root0 := Elkies28.K28Q007.datum050.root
  root1 := Elkies28.K28Q007.datum051.root
  root2 := Elkies28.K28Q007.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20267, by decide⟩ ⟨20268, by decide⟩ ⟨20269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137038) = [(20267, 2), (20268, 2), (20269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum050 (mem101 Elkies28.K28Q007.datum050 hm0) ⟨20267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum051 (mem101 Elkies28.K28Q007.datum051 hm1) ⟨20268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum052 (mem101 Elkies28.K28Q007.datum052 hm2) ⟨20269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137038

namespace Row137039
local instance : Fact (Nat.Prime 228139) := ⟨Elkies28.K28Q007.datum064.prime⟩
noncomputable def split : SplitData 228139 where
  t0 := Elkies28.K28Q007.datum064.translatedRoot
  t1 := Elkies28.K28Q007.datum065.translatedRoot
  t2 := Elkies28.K28Q007.datum066.translatedRoot
  exponent := Elkies28.K28Q007.datum064.exponent
  root0 := Elkies28.K28Q007.datum064.root
  root1 := Elkies28.K28Q007.datum065.root
  root2 := Elkies28.K28Q007.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20281, by decide⟩ ⟨20282, by decide⟩ ⟨20283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137039) = [(20281, 2), (20282, 2), (20283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum064 (mem101 Elkies28.K28Q007.datum064 hm0) ⟨20281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum065 (mem101 Elkies28.K28Q007.datum065 hm1) ⟨20282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum066 (mem101 Elkies28.K28Q007.datum066 hm2) ⟨20283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137039

namespace Row137040
local instance : Fact (Nat.Prime 228197) := ⟨Elkies28.K28Q007.datum068.prime⟩
noncomputable def split : SplitData 228197 where
  t0 := Elkies28.K28Q007.datum068.translatedRoot
  t1 := Elkies28.K28Q007.datum069.translatedRoot
  t2 := Elkies28.K28Q007.datum070.translatedRoot
  exponent := Elkies28.K28Q007.datum068.exponent
  root0 := Elkies28.K28Q007.datum068.root
  root1 := Elkies28.K28Q007.datum069.root
  root2 := Elkies28.K28Q007.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20285, by decide⟩ ⟨20286, by decide⟩ ⟨20287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137040) = [(20285, 2), (20286, 2), (20287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum068 (mem101 Elkies28.K28Q007.datum068 hm0) ⟨20285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum069 (mem101 Elkies28.K28Q007.datum069 hm1) ⟨20286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum070 (mem101 Elkies28.K28Q007.datum070 hm2) ⟨20287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137040

namespace Row137041
local instance : Fact (Nat.Prime 228199) := ⟨Elkies28.K28Q007.datum071.prime⟩
noncomputable def split : SplitData 228199 where
  t0 := Elkies28.K28Q007.datum071.translatedRoot
  t1 := Elkies28.K28Q007.datum072.translatedRoot
  t2 := Elkies28.K28Q007.datum073.translatedRoot
  exponent := Elkies28.K28Q007.datum071.exponent
  root0 := Elkies28.K28Q007.datum071.root
  root1 := Elkies28.K28Q007.datum072.root
  root2 := Elkies28.K28Q007.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20288, by decide⟩ ⟨20289, by decide⟩ ⟨20290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137041) = [(20288, 2), (20289, 2), (20290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum071 (mem101 Elkies28.K28Q007.datum071 hm0) ⟨20288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum072 (mem101 Elkies28.K28Q007.datum072 hm1) ⟨20289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum073 (mem101 Elkies28.K28Q007.datum073 hm2) ⟨20290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137041

namespace Row137042
local instance : Fact (Nat.Prime 228223) := ⟨Elkies28.K28Q007.datum075.prime⟩
noncomputable def split : SplitData 228223 where
  t0 := Elkies28.K28Q007.datum075.translatedRoot
  t1 := Elkies28.K28Q007.datum076.translatedRoot
  t2 := Elkies28.K28Q007.datum077.translatedRoot
  exponent := Elkies28.K28Q007.datum075.exponent
  root0 := Elkies28.K28Q007.datum075.root
  root1 := Elkies28.K28Q007.datum076.root
  root2 := Elkies28.K28Q007.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20292, by decide⟩ ⟨20293, by decide⟩ ⟨20294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137042) = [(20292, 2), (20293, 2), (20294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum075 (mem101 Elkies28.K28Q007.datum075 hm0) ⟨20292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum076 (mem101 Elkies28.K28Q007.datum076 hm1) ⟨20293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum077 (mem101 Elkies28.K28Q007.datum077 hm2) ⟨20294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137042

namespace Row137043
local instance : Fact (Nat.Prime 228281) := ⟨Elkies28.K28Q007.datum080.prime⟩
noncomputable def split : SplitData 228281 where
  t0 := Elkies28.K28Q007.datum080.translatedRoot
  t1 := Elkies28.K28Q007.datum081.translatedRoot
  t2 := Elkies28.K28Q007.datum082.translatedRoot
  exponent := Elkies28.K28Q007.datum080.exponent
  root0 := Elkies28.K28Q007.datum080.root
  root1 := Elkies28.K28Q007.datum081.root
  root2 := Elkies28.K28Q007.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20297, by decide⟩ ⟨20298, by decide⟩ ⟨20299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137043) = [(20297, 2), (20298, 2), (20299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum080 (mem101 Elkies28.K28Q007.datum080 hm0) ⟨20297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum081 (mem101 Elkies28.K28Q007.datum081 hm1) ⟨20298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum082 (mem101 Elkies28.K28Q007.datum082 hm2) ⟨20299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137043

namespace Row137044
local instance : Fact (Nat.Prime 228311) := ⟨Elkies28.K28Q007.datum084.prime⟩
noncomputable def split : SplitData 228311 where
  t0 := Elkies28.K28Q007.datum084.translatedRoot
  t1 := Elkies28.K28Q007.datum085.translatedRoot
  t2 := Elkies28.K28Q007.datum086.translatedRoot
  exponent := Elkies28.K28Q007.datum084.exponent
  root0 := Elkies28.K28Q007.datum084.root
  root1 := Elkies28.K28Q007.datum085.root
  root2 := Elkies28.K28Q007.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20301, by decide⟩ ⟨20302, by decide⟩ ⟨20303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137044) = [(20301, 2), (20302, 2), (20303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum084 (mem101 Elkies28.K28Q007.datum084 hm0) ⟨20301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum085 (mem101 Elkies28.K28Q007.datum085 hm1) ⟨20302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum086 (mem101 Elkies28.K28Q007.datum086 hm2) ⟨20303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137044

namespace Row137045
local instance : Fact (Nat.Prime 228359) := ⟨Elkies28.K28Q007.datum089.prime⟩
noncomputable def split : SplitData 228359 where
  t0 := Elkies28.K28Q007.datum089.translatedRoot
  t1 := Elkies28.K28Q007.datum090.translatedRoot
  t2 := Elkies28.K28Q007.datum091.translatedRoot
  exponent := Elkies28.K28Q007.datum089.exponent
  root0 := Elkies28.K28Q007.datum089.root
  root1 := Elkies28.K28Q007.datum090.root
  root2 := Elkies28.K28Q007.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20306, by decide⟩ ⟨20307, by decide⟩ ⟨20308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137045) = [(20306, 2), (20307, 2), (20308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum089 (mem101 Elkies28.K28Q007.datum089 hm0) ⟨20306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum090 (mem101 Elkies28.K28Q007.datum090 hm1) ⟨20307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum091 (mem101 Elkies28.K28Q007.datum091 hm2) ⟨20308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137045

namespace Row137046
local instance : Fact (Nat.Prime 228457) := ⟨Elkies28.K28Q007.datum096.prime⟩
noncomputable def split : SplitData 228457 where
  t0 := Elkies28.K28Q007.datum096.translatedRoot
  t1 := Elkies28.K28Q007.datum097.translatedRoot
  t2 := Elkies28.K28Q007.datum098.translatedRoot
  exponent := Elkies28.K28Q007.datum096.exponent
  root0 := Elkies28.K28Q007.datum096.root
  root1 := Elkies28.K28Q007.datum097.root
  root2 := Elkies28.K28Q007.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20313, by decide⟩ ⟨20314, by decide⟩ ⟨20315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137046) = [(20313, 2), (20314, 2), (20315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum096 (mem101 Elkies28.K28Q007.datum096 hm0) ⟨20313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum097 (mem101 Elkies28.K28Q007.datum097 hm1) ⟨20314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum098 (mem101 Elkies28.K28Q007.datum098 hm2) ⟨20315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137046

namespace Row137047
local instance : Fact (Nat.Prime 228521) := ⟨Elkies28.K28Q007.datum100.prime⟩
noncomputable def split : SplitData 228521 where
  t0 := Elkies28.K28Q007.datum100.translatedRoot
  t1 := Elkies28.K28Q007.datum101.translatedRoot
  t2 := Elkies28.K28Q007.datum102.translatedRoot
  exponent := Elkies28.K28Q007.datum100.exponent
  root0 := Elkies28.K28Q007.datum100.root
  root1 := Elkies28.K28Q007.datum101.root
  root2 := Elkies28.K28Q007.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20317, by decide⟩ ⟨20318, by decide⟩ ⟨20319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137047) = [(20317, 2), (20318, 2), (20319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum100 (mem101 Elkies28.K28Q007.datum100 hm0) ⟨20317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum101 (mem101 Elkies28.K28Q007.datum101 hm1) ⟨20318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum102 (mem101 Elkies28.K28Q007.datum102 hm2) ⟨20319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137047

def part000 : List (Fin 149155) := [rowFin 136948, rowFin 136949, rowFin 136950, rowFin 136951, rowFin 136952, rowFin 136953, rowFin 136954, rowFin 136955, rowFin 136956, rowFin 136957]

def part001 : List (Fin 149155) := [rowFin 136958, rowFin 136959, rowFin 136960, rowFin 136961, rowFin 136962, rowFin 136963, rowFin 136964, rowFin 136965, rowFin 136966, rowFin 136967]

def part002 : List (Fin 149155) := [rowFin 136968, rowFin 136969, rowFin 136970, rowFin 136971, rowFin 136972, rowFin 136973, rowFin 136974, rowFin 136975, rowFin 136976, rowFin 136977]

def part003 : List (Fin 149155) := [rowFin 136978, rowFin 136979, rowFin 136980, rowFin 136981, rowFin 136982, rowFin 136983, rowFin 136984, rowFin 136985, rowFin 136986, rowFin 136987]

def part004 : List (Fin 149155) := [rowFin 136988, rowFin 136989, rowFin 136990, rowFin 136991, rowFin 136992, rowFin 136993, rowFin 136994, rowFin 136995, rowFin 136996, rowFin 136997]

def part005 : List (Fin 149155) := [rowFin 136998, rowFin 136999, rowFin 137000, rowFin 137001, rowFin 137002, rowFin 137003, rowFin 137004, rowFin 137005, rowFin 137006, rowFin 137007]

def part006 : List (Fin 149155) := [rowFin 137008, rowFin 137009, rowFin 137010, rowFin 137011, rowFin 137012, rowFin 137013, rowFin 137014, rowFin 137015, rowFin 137016, rowFin 137017]

def part007 : List (Fin 149155) := [rowFin 137018, rowFin 137019, rowFin 137020, rowFin 137021, rowFin 137022, rowFin 137023, rowFin 137024, rowFin 137025, rowFin 137026, rowFin 137027]

def part008 : List (Fin 149155) := [rowFin 137028, rowFin 137029, rowFin 137030, rowFin 137031, rowFin 137032, rowFin 137033, rowFin 137034, rowFin 137035, rowFin 137036, rowFin 137037]

def part009 : List (Fin 149155) := [rowFin 137038, rowFin 137039, rowFin 137040, rowFin 137041, rowFin 137042, rowFin 137043, rowFin 137044, rowFin 137045, rowFin 137046, rowFin 137047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136948.done (And.intro Row136949.done (And.intro Row136950.done (And.intro Row136951.done (And.intro Row136952.done (And.intro Row136953.done (And.intro Row136954.done (And.intro Row136955.done (And.intro Row136956.done (Row136957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136958.done (And.intro Row136959.done (And.intro Row136960.done (And.intro Row136961.done (And.intro Row136962.done (And.intro Row136963.done (And.intro Row136964.done (And.intro Row136965.done (And.intro Row136966.done (Row136967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136968.done (And.intro Row136969.done (And.intro Row136970.done (And.intro Row136971.done (And.intro Row136972.done (And.intro Row136973.done (And.intro Row136974.done (And.intro Row136975.done (And.intro Row136976.done (Row136977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136978.done (And.intro Row136979.done (And.intro Row136980.done (And.intro Row136981.done (And.intro Row136982.done (And.intro Row136983.done (And.intro Row136984.done (And.intro Row136985.done (And.intro Row136986.done (Row136987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136988.done (And.intro Row136989.done (And.intro Row136990.done (And.intro Row136991.done (And.intro Row136992.done (And.intro Row136993.done (And.intro Row136994.done (And.intro Row136995.done (And.intro Row136996.done (Row136997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136998.done (And.intro Row136999.done (And.intro Row137000.done (And.intro Row137001.done (And.intro Row137002.done (And.intro Row137003.done (And.intro Row137004.done (And.intro Row137005.done (And.intro Row137006.done (Row137007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137008.done (And.intro Row137009.done (And.intro Row137010.done (And.intro Row137011.done (And.intro Row137012.done (And.intro Row137013.done (And.intro Row137014.done (And.intro Row137015.done (And.intro Row137016.done (Row137017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137018.done (And.intro Row137019.done (And.intro Row137020.done (And.intro Row137021.done (And.intro Row137022.done (And.intro Row137023.done (And.intro Row137024.done (And.intro Row137025.done (And.intro Row137026.done (Row137027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137028.done (And.intro Row137029.done (And.intro Row137030.done (And.intro Row137031.done (And.intro Row137032.done (And.intro Row137033.done (And.intro Row137034.done (And.intro Row137035.done (And.intro Row137036.done (Row137037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137038.done (And.intro Row137039.done (And.intro Row137040.done (And.intro Row137041.done (And.intro Row137042.done (And.intro Row137043.done (And.intro Row137044.done (And.intro Row137045.done (And.intro Row137046.done (Row137047.done)))))))))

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
end Elkies28.ScalarShards.G034
