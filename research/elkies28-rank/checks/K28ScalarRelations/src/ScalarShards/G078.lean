import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q071
import roots.K28Q072
import roots.K28Q073

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G078
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem230 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C230.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem231 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C231.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem232 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C232.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem233 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C233.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row141348
local instance : Fact (Nat.Prime 562147) := ⟨Elkies28.K28Q071.datum307.prime⟩
noncomputable def split : SplitData 562147 where
  t0 := Elkies28.K28Q071.datum307.translatedRoot
  t1 := Elkies28.K28Q071.datum308.translatedRoot
  t2 := Elkies28.K28Q071.datum309.translatedRoot
  exponent := Elkies28.K28Q071.datum307.exponent
  root0 := Elkies28.K28Q071.datum307.root
  root1 := Elkies28.K28Q071.datum308.root
  root2 := Elkies28.K28Q071.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46124, by decide⟩ ⟨46125, by decide⟩ ⟨46126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141348) = [(46124, 2), (46125, 2), (46126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum307 (mem230 Elkies28.K28Q071.datum307 hm0) ⟨46124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum308 (mem230 Elkies28.K28Q071.datum308 hm1) ⟨46125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum309 (mem230 Elkies28.K28Q071.datum309 hm2) ⟨46126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141348

namespace Row141349
local instance : Fact (Nat.Prime 562181) := ⟨Elkies28.K28Q071.datum310.prime⟩
noncomputable def split : SplitData 562181 where
  t0 := Elkies28.K28Q071.datum310.translatedRoot
  t1 := Elkies28.K28Q071.datum311.translatedRoot
  t2 := Elkies28.K28Q071.datum312.translatedRoot
  exponent := Elkies28.K28Q071.datum310.exponent
  root0 := Elkies28.K28Q071.datum310.root
  root1 := Elkies28.K28Q071.datum311.root
  root2 := Elkies28.K28Q071.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46127, by decide⟩ ⟨46128, by decide⟩ ⟨46129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141349) = [(46127, 2), (46128, 2), (46129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum310 (mem230 Elkies28.K28Q071.datum310 hm0) ⟨46127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum311 (mem230 Elkies28.K28Q071.datum311 hm1) ⟨46128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum312 (mem230 Elkies28.K28Q071.datum312 hm2) ⟨46129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141349

namespace Row141350
local instance : Fact (Nat.Prime 562201) := ⟨Elkies28.K28Q071.datum314.prime⟩
noncomputable def split : SplitData 562201 where
  t0 := Elkies28.K28Q071.datum314.translatedRoot
  t1 := Elkies28.K28Q071.datum315.translatedRoot
  t2 := Elkies28.K28Q071.datum316.translatedRoot
  exponent := Elkies28.K28Q071.datum314.exponent
  root0 := Elkies28.K28Q071.datum314.root
  root1 := Elkies28.K28Q071.datum315.root
  root2 := Elkies28.K28Q071.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46131, by decide⟩ ⟨46132, by decide⟩ ⟨46133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141350) = [(46131, 2), (46132, 2), (46133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum314 (mem230 Elkies28.K28Q071.datum314 hm0) ⟨46131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum315 (mem230 Elkies28.K28Q071.datum315 hm1) ⟨46132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum316 (mem230 Elkies28.K28Q071.datum316 hm2) ⟨46133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141350

namespace Row141351
local instance : Fact (Nat.Prime 562259) := ⟨Elkies28.K28Q071.datum318.prime⟩
noncomputable def split : SplitData 562259 where
  t0 := Elkies28.K28Q071.datum318.translatedRoot
  t1 := Elkies28.K28Q071.datum319.translatedRoot
  t2 := Elkies28.K28Q071.datum320.translatedRoot
  exponent := Elkies28.K28Q071.datum318.exponent
  root0 := Elkies28.K28Q071.datum318.root
  root1 := Elkies28.K28Q071.datum319.root
  root2 := Elkies28.K28Q071.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46135, by decide⟩ ⟨46136, by decide⟩ ⟨46137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141351) = [(46135, 2), (46136, 2), (46137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum318 (mem230 Elkies28.K28Q071.datum318 hm0) ⟨46135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum319 (mem230 Elkies28.K28Q071.datum319 hm1) ⟨46136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum320 (mem230 Elkies28.K28Q071.datum320 hm2) ⟨46137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141351

namespace Row141352
local instance : Fact (Nat.Prime 562351) := ⟨Elkies28.K28Q071.datum328.prime⟩
noncomputable def split : SplitData 562351 where
  t0 := Elkies28.K28Q071.datum328.translatedRoot
  t1 := Elkies28.K28Q071.datum329.translatedRoot
  t2 := Elkies28.K28Q071.datum330.translatedRoot
  exponent := Elkies28.K28Q071.datum328.exponent
  root0 := Elkies28.K28Q071.datum328.root
  root1 := Elkies28.K28Q071.datum329.root
  root2 := Elkies28.K28Q071.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46145, by decide⟩ ⟨46146, by decide⟩ ⟨46147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141352) = [(46145, 2), (46146, 2), (46147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum328 (mem230 Elkies28.K28Q071.datum328 hm0) ⟨46145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum329 (mem230 Elkies28.K28Q071.datum329 hm1) ⟨46146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum330 (mem230 Elkies28.K28Q071.datum330 hm2) ⟨46147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141352

namespace Row141353
local instance : Fact (Nat.Prime 562477) := ⟨Elkies28.K28Q071.datum339.prime⟩
noncomputable def split : SplitData 562477 where
  t0 := Elkies28.K28Q071.datum339.translatedRoot
  t1 := Elkies28.K28Q071.datum340.translatedRoot
  t2 := Elkies28.K28Q071.datum341.translatedRoot
  exponent := Elkies28.K28Q071.datum339.exponent
  root0 := Elkies28.K28Q071.datum339.root
  root1 := Elkies28.K28Q071.datum340.root
  root2 := Elkies28.K28Q071.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46156, by decide⟩ ⟨46157, by decide⟩ ⟨46158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141353) = [(46156, 2), (46157, 2), (46158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum339 (mem230 Elkies28.K28Q071.datum339 hm0) ⟨46156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum340 (mem230 Elkies28.K28Q071.datum340 hm1) ⟨46157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum341 (mem230 Elkies28.K28Q071.datum341 hm2) ⟨46158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141353

namespace Row141354
local instance : Fact (Nat.Prime 562517) := ⟨Elkies28.K28Q071.datum343.prime⟩
noncomputable def split : SplitData 562517 where
  t0 := Elkies28.K28Q071.datum343.translatedRoot
  t1 := Elkies28.K28Q071.datum344.translatedRoot
  t2 := Elkies28.K28Q071.datum345.translatedRoot
  exponent := Elkies28.K28Q071.datum343.exponent
  root0 := Elkies28.K28Q071.datum343.root
  root1 := Elkies28.K28Q071.datum344.root
  root2 := Elkies28.K28Q071.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46160, by decide⟩ ⟨46161, by decide⟩ ⟨46162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141354) = [(46160, 2), (46161, 2), (46162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum343 (mem230 Elkies28.K28Q071.datum343 hm0) ⟨46160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum344 (mem230 Elkies28.K28Q071.datum344 hm1) ⟨46161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum345 (mem230 Elkies28.K28Q071.datum345 hm2) ⟨46162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141354

namespace Row141355
local instance : Fact (Nat.Prime 562669) := ⟨Elkies28.K28Q071.datum356.prime⟩
noncomputable def split : SplitData 562669 where
  t0 := Elkies28.K28Q071.datum356.translatedRoot
  t1 := Elkies28.K28Q071.datum357.translatedRoot
  t2 := Elkies28.K28Q071.datum358.translatedRoot
  exponent := Elkies28.K28Q071.datum356.exponent
  root0 := Elkies28.K28Q071.datum356.root
  root1 := Elkies28.K28Q071.datum357.root
  root2 := Elkies28.K28Q071.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46173, by decide⟩ ⟨46174, by decide⟩ ⟨46175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141355) = [(46173, 2), (46174, 2), (46175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum356 (mem230 Elkies28.K28Q071.datum356 hm0) ⟨46173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum357 (mem230 Elkies28.K28Q071.datum357 hm1) ⟨46174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum358 (mem230 Elkies28.K28Q071.datum358 hm2) ⟨46175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141355

namespace Row141356
local instance : Fact (Nat.Prime 562789) := ⟨Elkies28.K28Q071.datum369.prime⟩
noncomputable def split : SplitData 562789 where
  t0 := Elkies28.K28Q071.datum369.translatedRoot
  t1 := Elkies28.K28Q071.datum370.translatedRoot
  t2 := Elkies28.K28Q071.datum371.translatedRoot
  exponent := Elkies28.K28Q071.datum369.exponent
  root0 := Elkies28.K28Q071.datum369.root
  root1 := Elkies28.K28Q071.datum370.root
  root2 := Elkies28.K28Q071.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46186, by decide⟩ ⟨46187, by decide⟩ ⟨46188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141356) = [(46186, 2), (46187, 2), (46188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum369 (mem230 Elkies28.K28Q071.datum369 hm0) ⟨46186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum370 (mem230 Elkies28.K28Q071.datum370 hm1) ⟨46187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum371 (mem230 Elkies28.K28Q071.datum371 hm2) ⟨46188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141356

namespace Row141357
local instance : Fact (Nat.Prime 562901) := ⟨Elkies28.K28Q071.datum373.prime⟩
noncomputable def split : SplitData 562901 where
  t0 := Elkies28.K28Q071.datum373.translatedRoot
  t1 := Elkies28.K28Q071.datum374.translatedRoot
  t2 := Elkies28.K28Q071.datum375.translatedRoot
  exponent := Elkies28.K28Q071.datum373.exponent
  root0 := Elkies28.K28Q071.datum373.root
  root1 := Elkies28.K28Q071.datum374.root
  root2 := Elkies28.K28Q071.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46190, by decide⟩ ⟨46191, by decide⟩ ⟨46192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141357) = [(46190, 2), (46191, 2), (46192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum373 (mem230 Elkies28.K28Q071.datum373 hm0) ⟨46190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum374 (mem230 Elkies28.K28Q071.datum374 hm1) ⟨46191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum375 (mem230 Elkies28.K28Q071.datum375 hm2) ⟨46192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141357

namespace Row141358
local instance : Fact (Nat.Prime 562949) := ⟨Elkies28.K28Q071.datum377.prime⟩
noncomputable def split : SplitData 562949 where
  t0 := Elkies28.K28Q071.datum377.translatedRoot
  t1 := Elkies28.K28Q071.datum378.translatedRoot
  t2 := Elkies28.K28Q071.datum379.translatedRoot
  exponent := Elkies28.K28Q071.datum377.exponent
  root0 := Elkies28.K28Q071.datum377.root
  root1 := Elkies28.K28Q071.datum378.root
  root2 := Elkies28.K28Q071.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46194, by decide⟩ ⟨46195, by decide⟩ ⟨46196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141358) = [(46194, 2), (46195, 2), (46196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum377 (mem230 Elkies28.K28Q071.datum377 hm0) ⟨46194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum378 (mem230 Elkies28.K28Q071.datum378 hm1) ⟨46195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum379 (mem230 Elkies28.K28Q071.datum379 hm2) ⟨46196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141358

namespace Row141359
local instance : Fact (Nat.Prime 562979) := ⟨Elkies28.K28Q071.datum382.prime⟩
noncomputable def split : SplitData 562979 where
  t0 := Elkies28.K28Q071.datum382.translatedRoot
  t1 := Elkies28.K28Q071.datum383.translatedRoot
  t2 := Elkies28.K28Q071.datum384.translatedRoot
  exponent := Elkies28.K28Q071.datum382.exponent
  root0 := Elkies28.K28Q071.datum382.root
  root1 := Elkies28.K28Q071.datum383.root
  root2 := Elkies28.K28Q071.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46199, by decide⟩ ⟨46200, by decide⟩ ⟨46201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141359) = [(46199, 2), (46200, 2), (46201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum382 (mem230 Elkies28.K28Q071.datum382 hm0) ⟨46199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum383 (mem231 Elkies28.K28Q071.datum383 hm1) ⟨46200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum384 (mem231 Elkies28.K28Q071.datum384 hm2) ⟨46201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141359

namespace Row141360
local instance : Fact (Nat.Prime 563009) := ⟨Elkies28.K28Q071.datum386.prime⟩
noncomputable def split : SplitData 563009 where
  t0 := Elkies28.K28Q071.datum386.translatedRoot
  t1 := Elkies28.K28Q071.datum387.translatedRoot
  t2 := Elkies28.K28Q071.datum388.translatedRoot
  exponent := Elkies28.K28Q071.datum386.exponent
  root0 := Elkies28.K28Q071.datum386.root
  root1 := Elkies28.K28Q071.datum387.root
  root2 := Elkies28.K28Q071.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46203, by decide⟩ ⟨46204, by decide⟩ ⟨46205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141360) = [(46203, 2), (46204, 2), (46205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum386 (mem231 Elkies28.K28Q071.datum386 hm0) ⟨46203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum387 (mem231 Elkies28.K28Q071.datum387 hm1) ⟨46204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum388 (mem231 Elkies28.K28Q071.datum388 hm2) ⟨46205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141360

namespace Row141361
local instance : Fact (Nat.Prime 563113) := ⟨Elkies28.K28Q071.datum395.prime⟩
noncomputable def split : SplitData 563113 where
  t0 := Elkies28.K28Q071.datum395.translatedRoot
  t1 := Elkies28.K28Q071.datum396.translatedRoot
  t2 := Elkies28.K28Q071.datum397.translatedRoot
  exponent := Elkies28.K28Q071.datum395.exponent
  root0 := Elkies28.K28Q071.datum395.root
  root1 := Elkies28.K28Q071.datum396.root
  root2 := Elkies28.K28Q071.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46212, by decide⟩ ⟨46213, by decide⟩ ⟨46214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141361) = [(46212, 2), (46213, 2), (46214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum395 (mem231 Elkies28.K28Q071.datum395 hm0) ⟨46212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum396 (mem231 Elkies28.K28Q071.datum396 hm1) ⟨46213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum397 (mem231 Elkies28.K28Q071.datum397 hm2) ⟨46214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141361

namespace Row141362
local instance : Fact (Nat.Prime 563131) := ⟨Elkies28.K28Q071.datum398.prime⟩
noncomputable def split : SplitData 563131 where
  t0 := Elkies28.K28Q071.datum398.translatedRoot
  t1 := Elkies28.K28Q071.datum399.translatedRoot
  t2 := Elkies28.K28Q072.datum000.translatedRoot
  exponent := Elkies28.K28Q071.datum398.exponent
  root0 := Elkies28.K28Q071.datum398.root
  root1 := Elkies28.K28Q071.datum399.root
  root2 := Elkies28.K28Q072.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46215, by decide⟩ ⟨46216, by decide⟩ ⟨46217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141362) = [(46215, 2), (46216, 2), (46217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum398 (mem231 Elkies28.K28Q071.datum398 hm0) ⟨46215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum399 (mem231 Elkies28.K28Q071.datum399 hm1) ⟨46216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum000 (mem231 Elkies28.K28Q072.datum000 hm2) ⟨46217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141362

namespace Row141363
local instance : Fact (Nat.Prime 563411) := ⟨Elkies28.K28Q072.datum009.prime⟩
noncomputable def split : SplitData 563411 where
  t0 := Elkies28.K28Q072.datum009.translatedRoot
  t1 := Elkies28.K28Q072.datum010.translatedRoot
  t2 := Elkies28.K28Q072.datum011.translatedRoot
  exponent := Elkies28.K28Q072.datum009.exponent
  root0 := Elkies28.K28Q072.datum009.root
  root1 := Elkies28.K28Q072.datum010.root
  root2 := Elkies28.K28Q072.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46226, by decide⟩ ⟨46227, by decide⟩ ⟨46228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141363) = [(46226, 2), (46227, 2), (46228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum009 (mem231 Elkies28.K28Q072.datum009 hm0) ⟨46226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum010 (mem231 Elkies28.K28Q072.datum010 hm1) ⟨46227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum011 (mem231 Elkies28.K28Q072.datum011 hm2) ⟨46228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141363

namespace Row141364
local instance : Fact (Nat.Prime 563543) := ⟨Elkies28.K28Q072.datum016.prime⟩
noncomputable def split : SplitData 563543 where
  t0 := Elkies28.K28Q072.datum016.translatedRoot
  t1 := Elkies28.K28Q072.datum017.translatedRoot
  t2 := Elkies28.K28Q072.datum018.translatedRoot
  exponent := Elkies28.K28Q072.datum016.exponent
  root0 := Elkies28.K28Q072.datum016.root
  root1 := Elkies28.K28Q072.datum017.root
  root2 := Elkies28.K28Q072.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46233, by decide⟩ ⟨46234, by decide⟩ ⟨46235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141364) = [(46233, 2), (46234, 2), (46235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum016 (mem231 Elkies28.K28Q072.datum016 hm0) ⟨46233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum017 (mem231 Elkies28.K28Q072.datum017 hm1) ⟨46234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum018 (mem231 Elkies28.K28Q072.datum018 hm2) ⟨46235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141364

namespace Row141365
local instance : Fact (Nat.Prime 563551) := ⟨Elkies28.K28Q072.datum019.prime⟩
noncomputable def split : SplitData 563551 where
  t0 := Elkies28.K28Q072.datum019.translatedRoot
  t1 := Elkies28.K28Q072.datum020.translatedRoot
  t2 := Elkies28.K28Q072.datum021.translatedRoot
  exponent := Elkies28.K28Q072.datum019.exponent
  root0 := Elkies28.K28Q072.datum019.root
  root1 := Elkies28.K28Q072.datum020.root
  root2 := Elkies28.K28Q072.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46236, by decide⟩ ⟨46237, by decide⟩ ⟨46238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141365) = [(46236, 2), (46237, 2), (46238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum019 (mem231 Elkies28.K28Q072.datum019 hm0) ⟨46236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum020 (mem231 Elkies28.K28Q072.datum020 hm1) ⟨46237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum021 (mem231 Elkies28.K28Q072.datum021 hm2) ⟨46238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141365

namespace Row141366
local instance : Fact (Nat.Prime 563657) := ⟨Elkies28.K28Q072.datum026.prime⟩
noncomputable def split : SplitData 563657 where
  t0 := Elkies28.K28Q072.datum026.translatedRoot
  t1 := Elkies28.K28Q072.datum027.translatedRoot
  t2 := Elkies28.K28Q072.datum028.translatedRoot
  exponent := Elkies28.K28Q072.datum026.exponent
  root0 := Elkies28.K28Q072.datum026.root
  root1 := Elkies28.K28Q072.datum027.root
  root2 := Elkies28.K28Q072.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46243, by decide⟩ ⟨46244, by decide⟩ ⟨46245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141366) = [(46243, 2), (46244, 2), (46245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum026 (mem231 Elkies28.K28Q072.datum026 hm0) ⟨46243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum027 (mem231 Elkies28.K28Q072.datum027 hm1) ⟨46244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum028 (mem231 Elkies28.K28Q072.datum028 hm2) ⟨46245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141366

namespace Row141367
local instance : Fact (Nat.Prime 563999) := ⟨Elkies28.K28Q072.datum046.prime⟩
noncomputable def split : SplitData 563999 where
  t0 := Elkies28.K28Q072.datum046.translatedRoot
  t1 := Elkies28.K28Q072.datum047.translatedRoot
  t2 := Elkies28.K28Q072.datum048.translatedRoot
  exponent := Elkies28.K28Q072.datum046.exponent
  root0 := Elkies28.K28Q072.datum046.root
  root1 := Elkies28.K28Q072.datum047.root
  root2 := Elkies28.K28Q072.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46263, by decide⟩ ⟨46264, by decide⟩ ⟨46265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141367) = [(46263, 2), (46264, 2), (46265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum046 (mem231 Elkies28.K28Q072.datum046 hm0) ⟨46263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum047 (mem231 Elkies28.K28Q072.datum047 hm1) ⟨46264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum048 (mem231 Elkies28.K28Q072.datum048 hm2) ⟨46265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141367

namespace Row141368
local instance : Fact (Nat.Prime 564013) := ⟨Elkies28.K28Q072.datum049.prime⟩
noncomputable def split : SplitData 564013 where
  t0 := Elkies28.K28Q072.datum049.translatedRoot
  t1 := Elkies28.K28Q072.datum050.translatedRoot
  t2 := Elkies28.K28Q072.datum051.translatedRoot
  exponent := Elkies28.K28Q072.datum049.exponent
  root0 := Elkies28.K28Q072.datum049.root
  root1 := Elkies28.K28Q072.datum050.root
  root2 := Elkies28.K28Q072.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46266, by decide⟩ ⟨46267, by decide⟩ ⟨46268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141368) = [(46266, 2), (46267, 2), (46268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum049 (mem231 Elkies28.K28Q072.datum049 hm0) ⟨46266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum050 (mem231 Elkies28.K28Q072.datum050 hm1) ⟨46267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum051 (mem231 Elkies28.K28Q072.datum051 hm2) ⟨46268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141368

namespace Row141369
local instance : Fact (Nat.Prime 564133) := ⟨Elkies28.K28Q072.datum055.prime⟩
noncomputable def split : SplitData 564133 where
  t0 := Elkies28.K28Q072.datum055.translatedRoot
  t1 := Elkies28.K28Q072.datum056.translatedRoot
  t2 := Elkies28.K28Q072.datum057.translatedRoot
  exponent := Elkies28.K28Q072.datum055.exponent
  root0 := Elkies28.K28Q072.datum055.root
  root1 := Elkies28.K28Q072.datum056.root
  root2 := Elkies28.K28Q072.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46272, by decide⟩ ⟨46273, by decide⟩ ⟨46274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141369) = [(46272, 2), (46273, 2), (46274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum055 (mem231 Elkies28.K28Q072.datum055 hm0) ⟨46272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum056 (mem231 Elkies28.K28Q072.datum056 hm1) ⟨46273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum057 (mem231 Elkies28.K28Q072.datum057 hm2) ⟨46274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141369

namespace Row141370
local instance : Fact (Nat.Prime 564229) := ⟨Elkies28.K28Q072.datum062.prime⟩
noncomputable def split : SplitData 564229 where
  t0 := Elkies28.K28Q072.datum062.translatedRoot
  t1 := Elkies28.K28Q072.datum063.translatedRoot
  t2 := Elkies28.K28Q072.datum064.translatedRoot
  exponent := Elkies28.K28Q072.datum062.exponent
  root0 := Elkies28.K28Q072.datum062.root
  root1 := Elkies28.K28Q072.datum063.root
  root2 := Elkies28.K28Q072.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46279, by decide⟩ ⟨46280, by decide⟩ ⟨46281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141370) = [(46279, 2), (46280, 2), (46281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum062 (mem231 Elkies28.K28Q072.datum062 hm0) ⟨46279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum063 (mem231 Elkies28.K28Q072.datum063 hm1) ⟨46280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum064 (mem231 Elkies28.K28Q072.datum064 hm2) ⟨46281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141370

namespace Row141371
local instance : Fact (Nat.Prime 564233) := ⟨Elkies28.K28Q072.datum065.prime⟩
noncomputable def split : SplitData 564233 where
  t0 := Elkies28.K28Q072.datum065.translatedRoot
  t1 := Elkies28.K28Q072.datum066.translatedRoot
  t2 := Elkies28.K28Q072.datum067.translatedRoot
  exponent := Elkies28.K28Q072.datum065.exponent
  root0 := Elkies28.K28Q072.datum065.root
  root1 := Elkies28.K28Q072.datum066.root
  root2 := Elkies28.K28Q072.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46282, by decide⟩ ⟨46283, by decide⟩ ⟨46284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141371) = [(46282, 2), (46283, 2), (46284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum065 (mem231 Elkies28.K28Q072.datum065 hm0) ⟨46282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum066 (mem231 Elkies28.K28Q072.datum066 hm1) ⟨46283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum067 (mem231 Elkies28.K28Q072.datum067 hm2) ⟨46284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141371

namespace Row141372
local instance : Fact (Nat.Prime 564371) := ⟨Elkies28.K28Q072.datum073.prime⟩
noncomputable def split : SplitData 564371 where
  t0 := Elkies28.K28Q072.datum073.translatedRoot
  t1 := Elkies28.K28Q072.datum074.translatedRoot
  t2 := Elkies28.K28Q072.datum075.translatedRoot
  exponent := Elkies28.K28Q072.datum073.exponent
  root0 := Elkies28.K28Q072.datum073.root
  root1 := Elkies28.K28Q072.datum074.root
  root2 := Elkies28.K28Q072.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46290, by decide⟩ ⟨46291, by decide⟩ ⟨46292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141372) = [(46290, 2), (46291, 2), (46292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum073 (mem231 Elkies28.K28Q072.datum073 hm0) ⟨46290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum074 (mem231 Elkies28.K28Q072.datum074 hm1) ⟨46291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum075 (mem231 Elkies28.K28Q072.datum075 hm2) ⟨46292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141372

namespace Row141373
local instance : Fact (Nat.Prime 564373) := ⟨Elkies28.K28Q072.datum076.prime⟩
noncomputable def split : SplitData 564373 where
  t0 := Elkies28.K28Q072.datum076.translatedRoot
  t1 := Elkies28.K28Q072.datum077.translatedRoot
  t2 := Elkies28.K28Q072.datum078.translatedRoot
  exponent := Elkies28.K28Q072.datum076.exponent
  root0 := Elkies28.K28Q072.datum076.root
  root1 := Elkies28.K28Q072.datum077.root
  root2 := Elkies28.K28Q072.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46293, by decide⟩ ⟨46294, by decide⟩ ⟨46295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141373) = [(46293, 2), (46294, 2), (46295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum076 (mem231 Elkies28.K28Q072.datum076 hm0) ⟨46293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum077 (mem231 Elkies28.K28Q072.datum077 hm1) ⟨46294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum078 (mem231 Elkies28.K28Q072.datum078 hm2) ⟨46295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141373

namespace Row141374
local instance : Fact (Nat.Prime 564407) := ⟨Elkies28.K28Q072.datum081.prime⟩
noncomputable def split : SplitData 564407 where
  t0 := Elkies28.K28Q072.datum081.translatedRoot
  t1 := Elkies28.K28Q072.datum082.translatedRoot
  t2 := Elkies28.K28Q072.datum083.translatedRoot
  exponent := Elkies28.K28Q072.datum081.exponent
  root0 := Elkies28.K28Q072.datum081.root
  root1 := Elkies28.K28Q072.datum082.root
  root2 := Elkies28.K28Q072.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46298, by decide⟩ ⟨46299, by decide⟩ ⟨46300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141374) = [(46298, 2), (46299, 2), (46300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum081 (mem231 Elkies28.K28Q072.datum081 hm0) ⟨46298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum082 (mem231 Elkies28.K28Q072.datum082 hm1) ⟨46299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum083 (mem231 Elkies28.K28Q072.datum083 hm2) ⟨46300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141374

namespace Row141375
local instance : Fact (Nat.Prime 564593) := ⟨Elkies28.K28Q072.datum091.prime⟩
noncomputable def split : SplitData 564593 where
  t0 := Elkies28.K28Q072.datum091.translatedRoot
  t1 := Elkies28.K28Q072.datum092.translatedRoot
  t2 := Elkies28.K28Q072.datum093.translatedRoot
  exponent := Elkies28.K28Q072.datum091.exponent
  root0 := Elkies28.K28Q072.datum091.root
  root1 := Elkies28.K28Q072.datum092.root
  root2 := Elkies28.K28Q072.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46308, by decide⟩ ⟨46309, by decide⟩ ⟨46310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141375) = [(46308, 2), (46309, 2), (46310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum091 (mem231 Elkies28.K28Q072.datum091 hm0) ⟨46308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum092 (mem231 Elkies28.K28Q072.datum092 hm1) ⟨46309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum093 (mem231 Elkies28.K28Q072.datum093 hm2) ⟨46310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141375

namespace Row141376
local instance : Fact (Nat.Prime 564679) := ⟨Elkies28.K28Q072.datum098.prime⟩
noncomputable def split : SplitData 564679 where
  t0 := Elkies28.K28Q072.datum098.translatedRoot
  t1 := Elkies28.K28Q072.datum099.translatedRoot
  t2 := Elkies28.K28Q072.datum100.translatedRoot
  exponent := Elkies28.K28Q072.datum098.exponent
  root0 := Elkies28.K28Q072.datum098.root
  root1 := Elkies28.K28Q072.datum099.root
  root2 := Elkies28.K28Q072.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46315, by decide⟩ ⟨46316, by decide⟩ ⟨46317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141376) = [(46315, 2), (46316, 2), (46317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum098 (mem231 Elkies28.K28Q072.datum098 hm0) ⟨46315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum099 (mem231 Elkies28.K28Q072.datum099 hm1) ⟨46316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum100 (mem231 Elkies28.K28Q072.datum100 hm2) ⟨46317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141376

namespace Row141377
local instance : Fact (Nat.Prime 564709) := ⟨Elkies28.K28Q072.datum101.prime⟩
noncomputable def split : SplitData 564709 where
  t0 := Elkies28.K28Q072.datum101.translatedRoot
  t1 := Elkies28.K28Q072.datum102.translatedRoot
  t2 := Elkies28.K28Q072.datum103.translatedRoot
  exponent := Elkies28.K28Q072.datum101.exponent
  root0 := Elkies28.K28Q072.datum101.root
  root1 := Elkies28.K28Q072.datum102.root
  root2 := Elkies28.K28Q072.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46318, by decide⟩ ⟨46319, by decide⟩ ⟨46320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141377) = [(46318, 2), (46319, 2), (46320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum101 (mem231 Elkies28.K28Q072.datum101 hm0) ⟨46318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum102 (mem231 Elkies28.K28Q072.datum102 hm1) ⟨46319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum103 (mem231 Elkies28.K28Q072.datum103 hm2) ⟨46320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141377

namespace Row141378
local instance : Fact (Nat.Prime 564871) := ⟨Elkies28.K28Q072.datum106.prime⟩
noncomputable def split : SplitData 564871 where
  t0 := Elkies28.K28Q072.datum106.translatedRoot
  t1 := Elkies28.K28Q072.datum107.translatedRoot
  t2 := Elkies28.K28Q072.datum108.translatedRoot
  exponent := Elkies28.K28Q072.datum106.exponent
  root0 := Elkies28.K28Q072.datum106.root
  root1 := Elkies28.K28Q072.datum107.root
  root2 := Elkies28.K28Q072.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46323, by decide⟩ ⟨46324, by decide⟩ ⟨46325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141378) = [(46323, 2), (46324, 2), (46325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum106 (mem231 Elkies28.K28Q072.datum106 hm0) ⟨46323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum107 (mem231 Elkies28.K28Q072.datum107 hm1) ⟨46324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum108 (mem231 Elkies28.K28Q072.datum108 hm2) ⟨46325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141378

namespace Row141379
local instance : Fact (Nat.Prime 564917) := ⟨Elkies28.K28Q072.datum110.prime⟩
noncomputable def split : SplitData 564917 where
  t0 := Elkies28.K28Q072.datum110.translatedRoot
  t1 := Elkies28.K28Q072.datum111.translatedRoot
  t2 := Elkies28.K28Q072.datum112.translatedRoot
  exponent := Elkies28.K28Q072.datum110.exponent
  root0 := Elkies28.K28Q072.datum110.root
  root1 := Elkies28.K28Q072.datum111.root
  root2 := Elkies28.K28Q072.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46327, by decide⟩ ⟨46328, by decide⟩ ⟨46329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141379) = [(46327, 2), (46328, 2), (46329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum110 (mem231 Elkies28.K28Q072.datum110 hm0) ⟨46327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum111 (mem231 Elkies28.K28Q072.datum111 hm1) ⟨46328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum112 (mem231 Elkies28.K28Q072.datum112 hm2) ⟨46329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141379

namespace Row141380
local instance : Fact (Nat.Prime 564997) := ⟨Elkies28.K28Q072.datum120.prime⟩
noncomputable def split : SplitData 564997 where
  t0 := Elkies28.K28Q072.datum120.translatedRoot
  t1 := Elkies28.K28Q072.datum121.translatedRoot
  t2 := Elkies28.K28Q072.datum122.translatedRoot
  exponent := Elkies28.K28Q072.datum120.exponent
  root0 := Elkies28.K28Q072.datum120.root
  root1 := Elkies28.K28Q072.datum121.root
  root2 := Elkies28.K28Q072.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46337, by decide⟩ ⟨46338, by decide⟩ ⟨46339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141380) = [(46337, 2), (46338, 2), (46339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum120 (mem231 Elkies28.K28Q072.datum120 hm0) ⟨46337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum121 (mem231 Elkies28.K28Q072.datum121 hm1) ⟨46338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum122 (mem231 Elkies28.K28Q072.datum122 hm2) ⟨46339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141380

namespace Row141381
local instance : Fact (Nat.Prime 565057) := ⟨Elkies28.K28Q072.datum125.prime⟩
noncomputable def split : SplitData 565057 where
  t0 := Elkies28.K28Q072.datum125.translatedRoot
  t1 := Elkies28.K28Q072.datum126.translatedRoot
  t2 := Elkies28.K28Q072.datum127.translatedRoot
  exponent := Elkies28.K28Q072.datum125.exponent
  root0 := Elkies28.K28Q072.datum125.root
  root1 := Elkies28.K28Q072.datum126.root
  root2 := Elkies28.K28Q072.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46342, by decide⟩ ⟨46343, by decide⟩ ⟨46344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141381) = [(46342, 2), (46343, 2), (46344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum125 (mem231 Elkies28.K28Q072.datum125 hm0) ⟨46342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum126 (mem231 Elkies28.K28Q072.datum126 hm1) ⟨46343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum127 (mem231 Elkies28.K28Q072.datum127 hm2) ⟨46344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141381

namespace Row141382
local instance : Fact (Nat.Prime 565163) := ⟨Elkies28.K28Q072.datum130.prime⟩
noncomputable def split : SplitData 565163 where
  t0 := Elkies28.K28Q072.datum130.translatedRoot
  t1 := Elkies28.K28Q072.datum131.translatedRoot
  t2 := Elkies28.K28Q072.datum132.translatedRoot
  exponent := Elkies28.K28Q072.datum130.exponent
  root0 := Elkies28.K28Q072.datum130.root
  root1 := Elkies28.K28Q072.datum131.root
  root2 := Elkies28.K28Q072.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46347, by decide⟩ ⟨46348, by decide⟩ ⟨46349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141382) = [(46347, 2), (46348, 2), (46349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum130 (mem231 Elkies28.K28Q072.datum130 hm0) ⟨46347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum131 (mem231 Elkies28.K28Q072.datum131 hm1) ⟨46348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum132 (mem231 Elkies28.K28Q072.datum132 hm2) ⟨46349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141382

namespace Row141383
local instance : Fact (Nat.Prime 565171) := ⟨Elkies28.K28Q072.datum133.prime⟩
noncomputable def split : SplitData 565171 where
  t0 := Elkies28.K28Q072.datum133.translatedRoot
  t1 := Elkies28.K28Q072.datum134.translatedRoot
  t2 := Elkies28.K28Q072.datum135.translatedRoot
  exponent := Elkies28.K28Q072.datum133.exponent
  root0 := Elkies28.K28Q072.datum133.root
  root1 := Elkies28.K28Q072.datum134.root
  root2 := Elkies28.K28Q072.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46350, by decide⟩ ⟨46351, by decide⟩ ⟨46352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141383) = [(46350, 2), (46351, 2), (46352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum133 (mem231 Elkies28.K28Q072.datum133 hm0) ⟨46350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum134 (mem231 Elkies28.K28Q072.datum134 hm1) ⟨46351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum135 (mem231 Elkies28.K28Q072.datum135 hm2) ⟨46352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141383

namespace Row141384
local instance : Fact (Nat.Prime 565259) := ⟨Elkies28.K28Q072.datum139.prime⟩
noncomputable def split : SplitData 565259 where
  t0 := Elkies28.K28Q072.datum139.translatedRoot
  t1 := Elkies28.K28Q072.datum140.translatedRoot
  t2 := Elkies28.K28Q072.datum141.translatedRoot
  exponent := Elkies28.K28Q072.datum139.exponent
  root0 := Elkies28.K28Q072.datum139.root
  root1 := Elkies28.K28Q072.datum140.root
  root2 := Elkies28.K28Q072.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46356, by decide⟩ ⟨46357, by decide⟩ ⟨46358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141384) = [(46356, 2), (46357, 2), (46358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum139 (mem231 Elkies28.K28Q072.datum139 hm0) ⟨46356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum140 (mem231 Elkies28.K28Q072.datum140 hm1) ⟨46357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum141 (mem231 Elkies28.K28Q072.datum141 hm2) ⟨46358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141384

namespace Row141385
local instance : Fact (Nat.Prime 565589) := ⟨Elkies28.K28Q072.datum158.prime⟩
noncomputable def split : SplitData 565589 where
  t0 := Elkies28.K28Q072.datum158.translatedRoot
  t1 := Elkies28.K28Q072.datum159.translatedRoot
  t2 := Elkies28.K28Q072.datum160.translatedRoot
  exponent := Elkies28.K28Q072.datum158.exponent
  root0 := Elkies28.K28Q072.datum158.root
  root1 := Elkies28.K28Q072.datum159.root
  root2 := Elkies28.K28Q072.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46375, by decide⟩ ⟨46376, by decide⟩ ⟨46377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141385) = [(46375, 2), (46376, 2), (46377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum158 (mem231 Elkies28.K28Q072.datum158 hm0) ⟨46375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum159 (mem231 Elkies28.K28Q072.datum159 hm1) ⟨46376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum160 (mem231 Elkies28.K28Q072.datum160 hm2) ⟨46377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141385

namespace Row141386
local instance : Fact (Nat.Prime 565597) := ⟨Elkies28.K28Q072.datum161.prime⟩
noncomputable def split : SplitData 565597 where
  t0 := Elkies28.K28Q072.datum161.translatedRoot
  t1 := Elkies28.K28Q072.datum162.translatedRoot
  t2 := Elkies28.K28Q072.datum163.translatedRoot
  exponent := Elkies28.K28Q072.datum161.exponent
  root0 := Elkies28.K28Q072.datum161.root
  root1 := Elkies28.K28Q072.datum162.root
  root2 := Elkies28.K28Q072.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46378, by decide⟩ ⟨46379, by decide⟩ ⟨46380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141386) = [(46378, 2), (46379, 2), (46380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum161 (mem231 Elkies28.K28Q072.datum161 hm0) ⟨46378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum162 (mem231 Elkies28.K28Q072.datum162 hm1) ⟨46379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum163 (mem231 Elkies28.K28Q072.datum163 hm2) ⟨46380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141386

namespace Row141387
local instance : Fact (Nat.Prime 565661) := ⟨Elkies28.K28Q072.datum168.prime⟩
noncomputable def split : SplitData 565661 where
  t0 := Elkies28.K28Q072.datum168.translatedRoot
  t1 := Elkies28.K28Q072.datum169.translatedRoot
  t2 := Elkies28.K28Q072.datum170.translatedRoot
  exponent := Elkies28.K28Q072.datum168.exponent
  root0 := Elkies28.K28Q072.datum168.root
  root1 := Elkies28.K28Q072.datum169.root
  root2 := Elkies28.K28Q072.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46385, by decide⟩ ⟨46386, by decide⟩ ⟨46387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141387) = [(46385, 2), (46386, 2), (46387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ Elkies28.K28C231.rawData := by simp [Elkies28.K28C231.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum168 (mem231 Elkies28.K28Q072.datum168 hm0) ⟨46385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum169 (mem231 Elkies28.K28Q072.datum169 hm1) ⟨46386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum170 (mem231 Elkies28.K28Q072.datum170 hm2) ⟨46387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141387

namespace Row141388
local instance : Fact (Nat.Prime 565997) := ⟨Elkies28.K28Q072.datum185.prime⟩
noncomputable def split : SplitData 565997 where
  t0 := Elkies28.K28Q072.datum185.translatedRoot
  t1 := Elkies28.K28Q072.datum186.translatedRoot
  t2 := Elkies28.K28Q072.datum187.translatedRoot
  exponent := Elkies28.K28Q072.datum185.exponent
  root0 := Elkies28.K28Q072.datum185.root
  root1 := Elkies28.K28Q072.datum186.root
  root2 := Elkies28.K28Q072.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46402, by decide⟩ ⟨46403, by decide⟩ ⟨46404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141388) = [(46402, 2), (46403, 2), (46404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum185 (mem232 Elkies28.K28Q072.datum185 hm0) ⟨46402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum186 (mem232 Elkies28.K28Q072.datum186 hm1) ⟨46403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum187 (mem232 Elkies28.K28Q072.datum187 hm2) ⟨46404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141388

namespace Row141389
local instance : Fact (Nat.Prime 566089) := ⟨Elkies28.K28Q072.datum190.prime⟩
noncomputable def split : SplitData 566089 where
  t0 := Elkies28.K28Q072.datum190.translatedRoot
  t1 := Elkies28.K28Q072.datum191.translatedRoot
  t2 := Elkies28.K28Q072.datum192.translatedRoot
  exponent := Elkies28.K28Q072.datum190.exponent
  root0 := Elkies28.K28Q072.datum190.root
  root1 := Elkies28.K28Q072.datum191.root
  root2 := Elkies28.K28Q072.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46407, by decide⟩ ⟨46408, by decide⟩ ⟨46409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141389) = [(46407, 2), (46408, 2), (46409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum190 (mem232 Elkies28.K28Q072.datum190 hm0) ⟨46407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum191 (mem232 Elkies28.K28Q072.datum191 hm1) ⟨46408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum192 (mem232 Elkies28.K28Q072.datum192 hm2) ⟨46409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141389

namespace Row141390
local instance : Fact (Nat.Prime 566107) := ⟨Elkies28.K28Q072.datum194.prime⟩
noncomputable def split : SplitData 566107 where
  t0 := Elkies28.K28Q072.datum194.translatedRoot
  t1 := Elkies28.K28Q072.datum195.translatedRoot
  t2 := Elkies28.K28Q072.datum196.translatedRoot
  exponent := Elkies28.K28Q072.datum194.exponent
  root0 := Elkies28.K28Q072.datum194.root
  root1 := Elkies28.K28Q072.datum195.root
  root2 := Elkies28.K28Q072.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46411, by decide⟩ ⟨46412, by decide⟩ ⟨46413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141390) = [(46411, 2), (46412, 2), (46413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum194 (mem232 Elkies28.K28Q072.datum194 hm0) ⟨46411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum195 (mem232 Elkies28.K28Q072.datum195 hm1) ⟨46412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum196 (mem232 Elkies28.K28Q072.datum196 hm2) ⟨46413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141390

namespace Row141391
local instance : Fact (Nat.Prime 566429) := ⟨Elkies28.K28Q072.datum207.prime⟩
noncomputable def split : SplitData 566429 where
  t0 := Elkies28.K28Q072.datum207.translatedRoot
  t1 := Elkies28.K28Q072.datum208.translatedRoot
  t2 := Elkies28.K28Q072.datum209.translatedRoot
  exponent := Elkies28.K28Q072.datum207.exponent
  root0 := Elkies28.K28Q072.datum207.root
  root1 := Elkies28.K28Q072.datum208.root
  root2 := Elkies28.K28Q072.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46424, by decide⟩ ⟨46425, by decide⟩ ⟨46426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141391) = [(46424, 2), (46425, 2), (46426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum207 (mem232 Elkies28.K28Q072.datum207 hm0) ⟨46424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum208 (mem232 Elkies28.K28Q072.datum208 hm1) ⟨46425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum209 (mem232 Elkies28.K28Q072.datum209 hm2) ⟨46426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141391

namespace Row141392
local instance : Fact (Nat.Prime 566431) := ⟨Elkies28.K28Q072.datum210.prime⟩
noncomputable def split : SplitData 566431 where
  t0 := Elkies28.K28Q072.datum210.translatedRoot
  t1 := Elkies28.K28Q072.datum211.translatedRoot
  t2 := Elkies28.K28Q072.datum212.translatedRoot
  exponent := Elkies28.K28Q072.datum210.exponent
  root0 := Elkies28.K28Q072.datum210.root
  root1 := Elkies28.K28Q072.datum211.root
  root2 := Elkies28.K28Q072.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46427, by decide⟩ ⟨46428, by decide⟩ ⟨46429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141392) = [(46427, 2), (46428, 2), (46429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum210 (mem232 Elkies28.K28Q072.datum210 hm0) ⟨46427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum211 (mem232 Elkies28.K28Q072.datum211 hm1) ⟨46428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum212 (mem232 Elkies28.K28Q072.datum212 hm2) ⟨46429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141392

namespace Row141393
local instance : Fact (Nat.Prime 566521) := ⟨Elkies28.K28Q072.datum214.prime⟩
noncomputable def split : SplitData 566521 where
  t0 := Elkies28.K28Q072.datum214.translatedRoot
  t1 := Elkies28.K28Q072.datum215.translatedRoot
  t2 := Elkies28.K28Q072.datum216.translatedRoot
  exponent := Elkies28.K28Q072.datum214.exponent
  root0 := Elkies28.K28Q072.datum214.root
  root1 := Elkies28.K28Q072.datum215.root
  root2 := Elkies28.K28Q072.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46431, by decide⟩ ⟨46432, by decide⟩ ⟨46433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141393) = [(46431, 2), (46432, 2), (46433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum214 (mem232 Elkies28.K28Q072.datum214 hm0) ⟨46431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum215 (mem232 Elkies28.K28Q072.datum215 hm1) ⟨46432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum216 (mem232 Elkies28.K28Q072.datum216 hm2) ⟨46433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141393

namespace Row141394
local instance : Fact (Nat.Prime 566539) := ⟨Elkies28.K28Q072.datum218.prime⟩
noncomputable def split : SplitData 566539 where
  t0 := Elkies28.K28Q072.datum218.translatedRoot
  t1 := Elkies28.K28Q072.datum219.translatedRoot
  t2 := Elkies28.K28Q072.datum220.translatedRoot
  exponent := Elkies28.K28Q072.datum218.exponent
  root0 := Elkies28.K28Q072.datum218.root
  root1 := Elkies28.K28Q072.datum219.root
  root2 := Elkies28.K28Q072.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46435, by decide⟩ ⟨46436, by decide⟩ ⟨46437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141394) = [(46435, 2), (46436, 2), (46437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum218 (mem232 Elkies28.K28Q072.datum218 hm0) ⟨46435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum219 (mem232 Elkies28.K28Q072.datum219 hm1) ⟨46436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum220 (mem232 Elkies28.K28Q072.datum220 hm2) ⟨46437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141394

namespace Row141395
local instance : Fact (Nat.Prime 566617) := ⟨Elkies28.K28Q072.datum226.prime⟩
noncomputable def split : SplitData 566617 where
  t0 := Elkies28.K28Q072.datum226.translatedRoot
  t1 := Elkies28.K28Q072.datum227.translatedRoot
  t2 := Elkies28.K28Q072.datum228.translatedRoot
  exponent := Elkies28.K28Q072.datum226.exponent
  root0 := Elkies28.K28Q072.datum226.root
  root1 := Elkies28.K28Q072.datum227.root
  root2 := Elkies28.K28Q072.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46443, by decide⟩ ⟨46444, by decide⟩ ⟨46445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141395) = [(46443, 2), (46444, 2), (46445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum226 (mem232 Elkies28.K28Q072.datum226 hm0) ⟨46443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum227 (mem232 Elkies28.K28Q072.datum227 hm1) ⟨46444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum228 (mem232 Elkies28.K28Q072.datum228 hm2) ⟨46445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141395

namespace Row141396
local instance : Fact (Nat.Prime 566633) := ⟨Elkies28.K28Q072.datum229.prime⟩
noncomputable def split : SplitData 566633 where
  t0 := Elkies28.K28Q072.datum229.translatedRoot
  t1 := Elkies28.K28Q072.datum230.translatedRoot
  t2 := Elkies28.K28Q072.datum231.translatedRoot
  exponent := Elkies28.K28Q072.datum229.exponent
  root0 := Elkies28.K28Q072.datum229.root
  root1 := Elkies28.K28Q072.datum230.root
  root2 := Elkies28.K28Q072.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46446, by decide⟩ ⟨46447, by decide⟩ ⟨46448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141396) = [(46446, 2), (46447, 2), (46448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum229 (mem232 Elkies28.K28Q072.datum229 hm0) ⟨46446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum230 (mem232 Elkies28.K28Q072.datum230 hm1) ⟨46447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum231 (mem232 Elkies28.K28Q072.datum231 hm2) ⟨46448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141396

namespace Row141397
local instance : Fact (Nat.Prime 566681) := ⟨Elkies28.K28Q072.datum234.prime⟩
noncomputable def split : SplitData 566681 where
  t0 := Elkies28.K28Q072.datum234.translatedRoot
  t1 := Elkies28.K28Q072.datum235.translatedRoot
  t2 := Elkies28.K28Q072.datum236.translatedRoot
  exponent := Elkies28.K28Q072.datum234.exponent
  root0 := Elkies28.K28Q072.datum234.root
  root1 := Elkies28.K28Q072.datum235.root
  root2 := Elkies28.K28Q072.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46451, by decide⟩ ⟨46452, by decide⟩ ⟨46453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141397) = [(46451, 2), (46452, 2), (46453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum234 (mem232 Elkies28.K28Q072.datum234 hm0) ⟨46451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum235 (mem232 Elkies28.K28Q072.datum235 hm1) ⟨46452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum236 (mem232 Elkies28.K28Q072.datum236 hm2) ⟨46453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141397

namespace Row141398
local instance : Fact (Nat.Prime 566707) := ⟨Elkies28.K28Q072.datum239.prime⟩
noncomputable def split : SplitData 566707 where
  t0 := Elkies28.K28Q072.datum239.translatedRoot
  t1 := Elkies28.K28Q072.datum240.translatedRoot
  t2 := Elkies28.K28Q072.datum241.translatedRoot
  exponent := Elkies28.K28Q072.datum239.exponent
  root0 := Elkies28.K28Q072.datum239.root
  root1 := Elkies28.K28Q072.datum240.root
  root2 := Elkies28.K28Q072.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46456, by decide⟩ ⟨46457, by decide⟩ ⟨46458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141398) = [(46456, 2), (46457, 2), (46458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum239 (mem232 Elkies28.K28Q072.datum239 hm0) ⟨46456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum240 (mem232 Elkies28.K28Q072.datum240 hm1) ⟨46457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum241 (mem232 Elkies28.K28Q072.datum241 hm2) ⟨46458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141398

namespace Row141399
local instance : Fact (Nat.Prime 566719) := ⟨Elkies28.K28Q072.datum243.prime⟩
noncomputable def split : SplitData 566719 where
  t0 := Elkies28.K28Q072.datum243.translatedRoot
  t1 := Elkies28.K28Q072.datum244.translatedRoot
  t2 := Elkies28.K28Q072.datum245.translatedRoot
  exponent := Elkies28.K28Q072.datum243.exponent
  root0 := Elkies28.K28Q072.datum243.root
  root1 := Elkies28.K28Q072.datum244.root
  root2 := Elkies28.K28Q072.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46460, by decide⟩ ⟨46461, by decide⟩ ⟨46462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141399) = [(46460, 2), (46461, 2), (46462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum243 (mem232 Elkies28.K28Q072.datum243 hm0) ⟨46460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum244 (mem232 Elkies28.K28Q072.datum244 hm1) ⟨46461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum245 (mem232 Elkies28.K28Q072.datum245 hm2) ⟨46462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141399

namespace Row141400
local instance : Fact (Nat.Prime 566767) := ⟨Elkies28.K28Q072.datum248.prime⟩
noncomputable def split : SplitData 566767 where
  t0 := Elkies28.K28Q072.datum248.translatedRoot
  t1 := Elkies28.K28Q072.datum249.translatedRoot
  t2 := Elkies28.K28Q072.datum250.translatedRoot
  exponent := Elkies28.K28Q072.datum248.exponent
  root0 := Elkies28.K28Q072.datum248.root
  root1 := Elkies28.K28Q072.datum249.root
  root2 := Elkies28.K28Q072.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46465, by decide⟩ ⟨46466, by decide⟩ ⟨46467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141400) = [(46465, 2), (46466, 2), (46467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum248 (mem232 Elkies28.K28Q072.datum248 hm0) ⟨46465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum249 (mem232 Elkies28.K28Q072.datum249 hm1) ⟨46466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum250 (mem232 Elkies28.K28Q072.datum250 hm2) ⟨46467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141400

namespace Row141401
local instance : Fact (Nat.Prime 566821) := ⟨Elkies28.K28Q072.datum252.prime⟩
noncomputable def split : SplitData 566821 where
  t0 := Elkies28.K28Q072.datum252.translatedRoot
  t1 := Elkies28.K28Q072.datum253.translatedRoot
  t2 := Elkies28.K28Q072.datum254.translatedRoot
  exponent := Elkies28.K28Q072.datum252.exponent
  root0 := Elkies28.K28Q072.datum252.root
  root1 := Elkies28.K28Q072.datum253.root
  root2 := Elkies28.K28Q072.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46469, by decide⟩ ⟨46470, by decide⟩ ⟨46471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141401) = [(46469, 2), (46470, 2), (46471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum252 (mem232 Elkies28.K28Q072.datum252 hm0) ⟨46469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum253 (mem232 Elkies28.K28Q072.datum253 hm1) ⟨46470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum254 (mem232 Elkies28.K28Q072.datum254 hm2) ⟨46471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141401

namespace Row141402
local instance : Fact (Nat.Prime 566857) := ⟨Elkies28.K28Q072.datum257.prime⟩
noncomputable def split : SplitData 566857 where
  t0 := Elkies28.K28Q072.datum257.translatedRoot
  t1 := Elkies28.K28Q072.datum258.translatedRoot
  t2 := Elkies28.K28Q072.datum259.translatedRoot
  exponent := Elkies28.K28Q072.datum257.exponent
  root0 := Elkies28.K28Q072.datum257.root
  root1 := Elkies28.K28Q072.datum258.root
  root2 := Elkies28.K28Q072.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46474, by decide⟩ ⟨46475, by decide⟩ ⟨46476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141402) = [(46474, 2), (46475, 2), (46476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum257 (mem232 Elkies28.K28Q072.datum257 hm0) ⟨46474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum258 (mem232 Elkies28.K28Q072.datum258 hm1) ⟨46475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum259 (mem232 Elkies28.K28Q072.datum259 hm2) ⟨46476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141402

namespace Row141403
local instance : Fact (Nat.Prime 567031) := ⟨Elkies28.K28Q072.datum268.prime⟩
noncomputable def split : SplitData 567031 where
  t0 := Elkies28.K28Q072.datum268.translatedRoot
  t1 := Elkies28.K28Q072.datum269.translatedRoot
  t2 := Elkies28.K28Q072.datum270.translatedRoot
  exponent := Elkies28.K28Q072.datum268.exponent
  root0 := Elkies28.K28Q072.datum268.root
  root1 := Elkies28.K28Q072.datum269.root
  root2 := Elkies28.K28Q072.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46485, by decide⟩ ⟨46486, by decide⟩ ⟨46487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141403) = [(46485, 2), (46486, 2), (46487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum268 (mem232 Elkies28.K28Q072.datum268 hm0) ⟨46485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum269 (mem232 Elkies28.K28Q072.datum269 hm1) ⟨46486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum270 (mem232 Elkies28.K28Q072.datum270 hm2) ⟨46487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141403

namespace Row141404
local instance : Fact (Nat.Prime 567053) := ⟨Elkies28.K28Q072.datum271.prime⟩
noncomputable def split : SplitData 567053 where
  t0 := Elkies28.K28Q072.datum271.translatedRoot
  t1 := Elkies28.K28Q072.datum272.translatedRoot
  t2 := Elkies28.K28Q072.datum273.translatedRoot
  exponent := Elkies28.K28Q072.datum271.exponent
  root0 := Elkies28.K28Q072.datum271.root
  root1 := Elkies28.K28Q072.datum272.root
  root2 := Elkies28.K28Q072.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46488, by decide⟩ ⟨46489, by decide⟩ ⟨46490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141404) = [(46488, 2), (46489, 2), (46490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum271 (mem232 Elkies28.K28Q072.datum271 hm0) ⟨46488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum272 (mem232 Elkies28.K28Q072.datum272 hm1) ⟨46489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum273 (mem232 Elkies28.K28Q072.datum273 hm2) ⟨46490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141404

namespace Row141405
local instance : Fact (Nat.Prime 567059) := ⟨Elkies28.K28Q072.datum274.prime⟩
noncomputable def split : SplitData 567059 where
  t0 := Elkies28.K28Q072.datum274.translatedRoot
  t1 := Elkies28.K28Q072.datum275.translatedRoot
  t2 := Elkies28.K28Q072.datum276.translatedRoot
  exponent := Elkies28.K28Q072.datum274.exponent
  root0 := Elkies28.K28Q072.datum274.root
  root1 := Elkies28.K28Q072.datum275.root
  root2 := Elkies28.K28Q072.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46491, by decide⟩ ⟨46492, by decide⟩ ⟨46493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141405) = [(46491, 2), (46492, 2), (46493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum274 (mem232 Elkies28.K28Q072.datum274 hm0) ⟨46491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum275 (mem232 Elkies28.K28Q072.datum275 hm1) ⟨46492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum276 (mem232 Elkies28.K28Q072.datum276 hm2) ⟨46493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141405

namespace Row141406
local instance : Fact (Nat.Prime 567067) := ⟨Elkies28.K28Q072.datum277.prime⟩
noncomputable def split : SplitData 567067 where
  t0 := Elkies28.K28Q072.datum277.translatedRoot
  t1 := Elkies28.K28Q072.datum278.translatedRoot
  t2 := Elkies28.K28Q072.datum279.translatedRoot
  exponent := Elkies28.K28Q072.datum277.exponent
  root0 := Elkies28.K28Q072.datum277.root
  root1 := Elkies28.K28Q072.datum278.root
  root2 := Elkies28.K28Q072.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46494, by decide⟩ ⟨46495, by decide⟩ ⟨46496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141406) = [(46494, 2), (46495, 2), (46496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum277 (mem232 Elkies28.K28Q072.datum277 hm0) ⟨46494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum278 (mem232 Elkies28.K28Q072.datum278 hm1) ⟨46495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum279 (mem232 Elkies28.K28Q072.datum279 hm2) ⟨46496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141406

namespace Row141407
local instance : Fact (Nat.Prime 567143) := ⟨Elkies28.K28Q072.datum284.prime⟩
noncomputable def split : SplitData 567143 where
  t0 := Elkies28.K28Q072.datum284.translatedRoot
  t1 := Elkies28.K28Q072.datum285.translatedRoot
  t2 := Elkies28.K28Q072.datum286.translatedRoot
  exponent := Elkies28.K28Q072.datum284.exponent
  root0 := Elkies28.K28Q072.datum284.root
  root1 := Elkies28.K28Q072.datum285.root
  root2 := Elkies28.K28Q072.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46501, by decide⟩ ⟨46502, by decide⟩ ⟨46503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141407) = [(46501, 2), (46502, 2), (46503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum284 (mem232 Elkies28.K28Q072.datum284 hm0) ⟨46501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum285 (mem232 Elkies28.K28Q072.datum285 hm1) ⟨46502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum286 (mem232 Elkies28.K28Q072.datum286 hm2) ⟨46503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141407

namespace Row141408
local instance : Fact (Nat.Prime 567179) := ⟨Elkies28.K28Q072.datum287.prime⟩
noncomputable def split : SplitData 567179 where
  t0 := Elkies28.K28Q072.datum287.translatedRoot
  t1 := Elkies28.K28Q072.datum288.translatedRoot
  t2 := Elkies28.K28Q072.datum289.translatedRoot
  exponent := Elkies28.K28Q072.datum287.exponent
  root0 := Elkies28.K28Q072.datum287.root
  root1 := Elkies28.K28Q072.datum288.root
  root2 := Elkies28.K28Q072.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46504, by decide⟩ ⟨46505, by decide⟩ ⟨46506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141408) = [(46504, 2), (46505, 2), (46506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum287 (mem232 Elkies28.K28Q072.datum287 hm0) ⟨46504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum288 (mem232 Elkies28.K28Q072.datum288 hm1) ⟨46505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum289 (mem232 Elkies28.K28Q072.datum289 hm2) ⟨46506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141408

namespace Row141409
local instance : Fact (Nat.Prime 567187) := ⟨Elkies28.K28Q072.datum290.prime⟩
noncomputable def split : SplitData 567187 where
  t0 := Elkies28.K28Q072.datum290.translatedRoot
  t1 := Elkies28.K28Q072.datum291.translatedRoot
  t2 := Elkies28.K28Q072.datum292.translatedRoot
  exponent := Elkies28.K28Q072.datum290.exponent
  root0 := Elkies28.K28Q072.datum290.root
  root1 := Elkies28.K28Q072.datum291.root
  root2 := Elkies28.K28Q072.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46507, by decide⟩ ⟨46508, by decide⟩ ⟨46509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141409) = [(46507, 2), (46508, 2), (46509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum290 (mem232 Elkies28.K28Q072.datum290 hm0) ⟨46507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum291 (mem232 Elkies28.K28Q072.datum291 hm1) ⟨46508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum292 (mem232 Elkies28.K28Q072.datum292 hm2) ⟨46509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141409

namespace Row141410
local instance : Fact (Nat.Prime 567383) := ⟨Elkies28.K28Q072.datum297.prime⟩
noncomputable def split : SplitData 567383 where
  t0 := Elkies28.K28Q072.datum297.translatedRoot
  t1 := Elkies28.K28Q072.datum298.translatedRoot
  t2 := Elkies28.K28Q072.datum299.translatedRoot
  exponent := Elkies28.K28Q072.datum297.exponent
  root0 := Elkies28.K28Q072.datum297.root
  root1 := Elkies28.K28Q072.datum298.root
  root2 := Elkies28.K28Q072.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46514, by decide⟩ ⟨46515, by decide⟩ ⟨46516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141410) = [(46514, 2), (46515, 2), (46516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum297 (mem232 Elkies28.K28Q072.datum297 hm0) ⟨46514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum298 (mem232 Elkies28.K28Q072.datum298 hm1) ⟨46515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum299 (mem232 Elkies28.K28Q072.datum299 hm2) ⟨46516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141410

namespace Row141411
local instance : Fact (Nat.Prime 567401) := ⟨Elkies28.K28Q072.datum300.prime⟩
noncomputable def split : SplitData 567401 where
  t0 := Elkies28.K28Q072.datum300.translatedRoot
  t1 := Elkies28.K28Q072.datum301.translatedRoot
  t2 := Elkies28.K28Q072.datum302.translatedRoot
  exponent := Elkies28.K28Q072.datum300.exponent
  root0 := Elkies28.K28Q072.datum300.root
  root1 := Elkies28.K28Q072.datum301.root
  root2 := Elkies28.K28Q072.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46517, by decide⟩ ⟨46518, by decide⟩ ⟨46519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141411) = [(46517, 2), (46518, 2), (46519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum300 (mem232 Elkies28.K28Q072.datum300 hm0) ⟨46517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum301 (mem232 Elkies28.K28Q072.datum301 hm1) ⟨46518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum302 (mem232 Elkies28.K28Q072.datum302 hm2) ⟨46519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141411

namespace Row141412
local instance : Fact (Nat.Prime 567407) := ⟨Elkies28.K28Q072.datum303.prime⟩
noncomputable def split : SplitData 567407 where
  t0 := Elkies28.K28Q072.datum303.translatedRoot
  t1 := Elkies28.K28Q072.datum304.translatedRoot
  t2 := Elkies28.K28Q072.datum305.translatedRoot
  exponent := Elkies28.K28Q072.datum303.exponent
  root0 := Elkies28.K28Q072.datum303.root
  root1 := Elkies28.K28Q072.datum304.root
  root2 := Elkies28.K28Q072.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46520, by decide⟩ ⟨46521, by decide⟩ ⟨46522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141412) = [(46520, 2), (46521, 2), (46522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum303 (mem232 Elkies28.K28Q072.datum303 hm0) ⟨46520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum304 (mem232 Elkies28.K28Q072.datum304 hm1) ⟨46521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum305 (mem232 Elkies28.K28Q072.datum305 hm2) ⟨46522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141412

namespace Row141413
local instance : Fact (Nat.Prime 567439) := ⟨Elkies28.K28Q072.datum306.prime⟩
noncomputable def split : SplitData 567439 where
  t0 := Elkies28.K28Q072.datum306.translatedRoot
  t1 := Elkies28.K28Q072.datum307.translatedRoot
  t2 := Elkies28.K28Q072.datum308.translatedRoot
  exponent := Elkies28.K28Q072.datum306.exponent
  root0 := Elkies28.K28Q072.datum306.root
  root1 := Elkies28.K28Q072.datum307.root
  root2 := Elkies28.K28Q072.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46523, by decide⟩ ⟨46524, by decide⟩ ⟨46525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141413) = [(46523, 2), (46524, 2), (46525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum306 (mem232 Elkies28.K28Q072.datum306 hm0) ⟨46523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum307 (mem232 Elkies28.K28Q072.datum307 hm1) ⟨46524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum308 (mem232 Elkies28.K28Q072.datum308 hm2) ⟨46525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141413

namespace Row141414
local instance : Fact (Nat.Prime 567487) := ⟨Elkies28.K28Q072.datum311.prime⟩
noncomputable def split : SplitData 567487 where
  t0 := Elkies28.K28Q072.datum311.translatedRoot
  t1 := Elkies28.K28Q072.datum312.translatedRoot
  t2 := Elkies28.K28Q072.datum313.translatedRoot
  exponent := Elkies28.K28Q072.datum311.exponent
  root0 := Elkies28.K28Q072.datum311.root
  root1 := Elkies28.K28Q072.datum312.root
  root2 := Elkies28.K28Q072.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46528, by decide⟩ ⟨46529, by decide⟩ ⟨46530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141414) = [(46528, 2), (46529, 2), (46530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum311 (mem232 Elkies28.K28Q072.datum311 hm0) ⟨46528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum312 (mem232 Elkies28.K28Q072.datum312 hm1) ⟨46529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum313 (mem232 Elkies28.K28Q072.datum313 hm2) ⟨46530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141414

namespace Row141415
local instance : Fact (Nat.Prime 567527) := ⟨Elkies28.K28Q072.datum315.prime⟩
noncomputable def split : SplitData 567527 where
  t0 := Elkies28.K28Q072.datum315.translatedRoot
  t1 := Elkies28.K28Q072.datum316.translatedRoot
  t2 := Elkies28.K28Q072.datum317.translatedRoot
  exponent := Elkies28.K28Q072.datum315.exponent
  root0 := Elkies28.K28Q072.datum315.root
  root1 := Elkies28.K28Q072.datum316.root
  root2 := Elkies28.K28Q072.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46532, by decide⟩ ⟨46533, by decide⟩ ⟨46534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141415) = [(46532, 2), (46533, 2), (46534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum315 (mem232 Elkies28.K28Q072.datum315 hm0) ⟨46532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum316 (mem232 Elkies28.K28Q072.datum316 hm1) ⟨46533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum317 (mem232 Elkies28.K28Q072.datum317 hm2) ⟨46534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141415

namespace Row141416
local instance : Fact (Nat.Prime 567649) := ⟨Elkies28.K28Q072.datum324.prime⟩
noncomputable def split : SplitData 567649 where
  t0 := Elkies28.K28Q072.datum324.translatedRoot
  t1 := Elkies28.K28Q072.datum325.translatedRoot
  t2 := Elkies28.K28Q072.datum326.translatedRoot
  exponent := Elkies28.K28Q072.datum324.exponent
  root0 := Elkies28.K28Q072.datum324.root
  root1 := Elkies28.K28Q072.datum325.root
  root2 := Elkies28.K28Q072.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46541, by decide⟩ ⟨46542, by decide⟩ ⟨46543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141416) = [(46541, 2), (46542, 2), (46543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum324 (mem232 Elkies28.K28Q072.datum324 hm0) ⟨46541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum325 (mem232 Elkies28.K28Q072.datum325 hm1) ⟨46542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum326 (mem232 Elkies28.K28Q072.datum326 hm2) ⟨46543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141416

namespace Row141417
local instance : Fact (Nat.Prime 567661) := ⟨Elkies28.K28Q072.datum328.prime⟩
noncomputable def split : SplitData 567661 where
  t0 := Elkies28.K28Q072.datum328.translatedRoot
  t1 := Elkies28.K28Q072.datum329.translatedRoot
  t2 := Elkies28.K28Q072.datum330.translatedRoot
  exponent := Elkies28.K28Q072.datum328.exponent
  root0 := Elkies28.K28Q072.datum328.root
  root1 := Elkies28.K28Q072.datum329.root
  root2 := Elkies28.K28Q072.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46545, by decide⟩ ⟨46546, by decide⟩ ⟨46547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141417) = [(46545, 2), (46546, 2), (46547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum328 (mem232 Elkies28.K28Q072.datum328 hm0) ⟨46545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum329 (mem232 Elkies28.K28Q072.datum329 hm1) ⟨46546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum330 (mem232 Elkies28.K28Q072.datum330 hm2) ⟨46547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141417

namespace Row141418
local instance : Fact (Nat.Prime 567811) := ⟨Elkies28.K28Q072.datum336.prime⟩
noncomputable def split : SplitData 567811 where
  t0 := Elkies28.K28Q072.datum336.translatedRoot
  t1 := Elkies28.K28Q072.datum337.translatedRoot
  t2 := Elkies28.K28Q072.datum338.translatedRoot
  exponent := Elkies28.K28Q072.datum336.exponent
  root0 := Elkies28.K28Q072.datum336.root
  root1 := Elkies28.K28Q072.datum337.root
  root2 := Elkies28.K28Q072.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46553, by decide⟩ ⟨46554, by decide⟩ ⟨46555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141418) = [(46553, 2), (46554, 2), (46555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum336 (mem232 Elkies28.K28Q072.datum336 hm0) ⟨46553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum337 (mem232 Elkies28.K28Q072.datum337 hm1) ⟨46554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum338 (mem232 Elkies28.K28Q072.datum338 hm2) ⟨46555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141418

namespace Row141419
local instance : Fact (Nat.Prime 568189) := ⟨Elkies28.K28Q072.datum359.prime⟩
noncomputable def split : SplitData 568189 where
  t0 := Elkies28.K28Q072.datum359.translatedRoot
  t1 := Elkies28.K28Q072.datum360.translatedRoot
  t2 := Elkies28.K28Q072.datum361.translatedRoot
  exponent := Elkies28.K28Q072.datum359.exponent
  root0 := Elkies28.K28Q072.datum359.root
  root1 := Elkies28.K28Q072.datum360.root
  root2 := Elkies28.K28Q072.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46576, by decide⟩ ⟨46577, by decide⟩ ⟨46578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141419) = [(46576, 2), (46577, 2), (46578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum359 (mem232 Elkies28.K28Q072.datum359 hm0) ⟨46576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum360 (mem232 Elkies28.K28Q072.datum360 hm1) ⟨46577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum361 (mem232 Elkies28.K28Q072.datum361 hm2) ⟨46578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141419

namespace Row141420
local instance : Fact (Nat.Prime 568193) := ⟨Elkies28.K28Q072.datum362.prime⟩
noncomputable def split : SplitData 568193 where
  t0 := Elkies28.K28Q072.datum362.translatedRoot
  t1 := Elkies28.K28Q072.datum363.translatedRoot
  t2 := Elkies28.K28Q072.datum364.translatedRoot
  exponent := Elkies28.K28Q072.datum362.exponent
  root0 := Elkies28.K28Q072.datum362.root
  root1 := Elkies28.K28Q072.datum363.root
  root2 := Elkies28.K28Q072.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46579, by decide⟩ ⟨46580, by decide⟩ ⟨46581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141420) = [(46579, 2), (46580, 2), (46581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum362 (mem232 Elkies28.K28Q072.datum362 hm0) ⟨46579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum363 (mem232 Elkies28.K28Q072.datum363 hm1) ⟨46580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum364 (mem232 Elkies28.K28Q072.datum364 hm2) ⟨46581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141420

namespace Row141421
local instance : Fact (Nat.Prime 568207) := ⟨Elkies28.K28Q072.datum366.prime⟩
noncomputable def split : SplitData 568207 where
  t0 := Elkies28.K28Q072.datum366.translatedRoot
  t1 := Elkies28.K28Q072.datum367.translatedRoot
  t2 := Elkies28.K28Q072.datum368.translatedRoot
  exponent := Elkies28.K28Q072.datum366.exponent
  root0 := Elkies28.K28Q072.datum366.root
  root1 := Elkies28.K28Q072.datum367.root
  root2 := Elkies28.K28Q072.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46583, by decide⟩ ⟨46584, by decide⟩ ⟨46585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141421) = [(46583, 2), (46584, 2), (46585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum366 (mem232 Elkies28.K28Q072.datum366 hm0) ⟨46583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum367 (mem232 Elkies28.K28Q072.datum367 hm1) ⟨46584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum368 (mem232 Elkies28.K28Q072.datum368 hm2) ⟨46585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141421

namespace Row141422
local instance : Fact (Nat.Prime 568433) := ⟨Elkies28.K28Q072.datum378.prime⟩
noncomputable def split : SplitData 568433 where
  t0 := Elkies28.K28Q072.datum378.translatedRoot
  t1 := Elkies28.K28Q072.datum379.translatedRoot
  t2 := Elkies28.K28Q072.datum380.translatedRoot
  exponent := Elkies28.K28Q072.datum378.exponent
  root0 := Elkies28.K28Q072.datum378.root
  root1 := Elkies28.K28Q072.datum379.root
  root2 := Elkies28.K28Q072.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46595, by decide⟩ ⟨46596, by decide⟩ ⟨46597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141422) = [(46595, 2), (46596, 2), (46597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum378 (mem232 Elkies28.K28Q072.datum378 hm0) ⟨46595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum379 (mem232 Elkies28.K28Q072.datum379 hm1) ⟨46596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum380 (mem232 Elkies28.K28Q072.datum380 hm2) ⟨46597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141422

namespace Row141423
local instance : Fact (Nat.Prime 568441) := ⟨Elkies28.K28Q072.datum382.prime⟩
noncomputable def split : SplitData 568441 where
  t0 := Elkies28.K28Q072.datum382.translatedRoot
  t1 := Elkies28.K28Q072.datum383.translatedRoot
  t2 := Elkies28.K28Q072.datum384.translatedRoot
  exponent := Elkies28.K28Q072.datum382.exponent
  root0 := Elkies28.K28Q072.datum382.root
  root1 := Elkies28.K28Q072.datum383.root
  root2 := Elkies28.K28Q072.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46599, by decide⟩ ⟨46600, by decide⟩ ⟨46601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141423) = [(46599, 2), (46600, 2), (46601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ Elkies28.K28C232.rawData := by simp [Elkies28.K28C232.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum382 (mem232 Elkies28.K28Q072.datum382 hm0) ⟨46599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum383 (mem233 Elkies28.K28Q072.datum383 hm1) ⟨46600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum384 (mem233 Elkies28.K28Q072.datum384 hm2) ⟨46601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141423

namespace Row141424
local instance : Fact (Nat.Prime 568481) := ⟨Elkies28.K28Q072.datum387.prime⟩
noncomputable def split : SplitData 568481 where
  t0 := Elkies28.K28Q072.datum387.translatedRoot
  t1 := Elkies28.K28Q072.datum388.translatedRoot
  t2 := Elkies28.K28Q072.datum389.translatedRoot
  exponent := Elkies28.K28Q072.datum387.exponent
  root0 := Elkies28.K28Q072.datum387.root
  root1 := Elkies28.K28Q072.datum388.root
  root2 := Elkies28.K28Q072.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46604, by decide⟩ ⟨46605, by decide⟩ ⟨46606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141424) = [(46604, 2), (46605, 2), (46606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum387 (mem233 Elkies28.K28Q072.datum387 hm0) ⟨46604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum388 (mem233 Elkies28.K28Q072.datum388 hm1) ⟨46605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum389 (mem233 Elkies28.K28Q072.datum389 hm2) ⟨46606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141424

namespace Row141425
local instance : Fact (Nat.Prime 568577) := ⟨Elkies28.K28Q072.datum393.prime⟩
noncomputable def split : SplitData 568577 where
  t0 := Elkies28.K28Q072.datum393.translatedRoot
  t1 := Elkies28.K28Q072.datum394.translatedRoot
  t2 := Elkies28.K28Q072.datum395.translatedRoot
  exponent := Elkies28.K28Q072.datum393.exponent
  root0 := Elkies28.K28Q072.datum393.root
  root1 := Elkies28.K28Q072.datum394.root
  root2 := Elkies28.K28Q072.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46610, by decide⟩ ⟨46611, by decide⟩ ⟨46612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141425) = [(46610, 2), (46611, 2), (46612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q072.datum393 (mem233 Elkies28.K28Q072.datum393 hm0) ⟨46610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum394 (mem233 Elkies28.K28Q072.datum394 hm1) ⟨46611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q072.datum395 (mem233 Elkies28.K28Q072.datum395 hm2) ⟨46612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141425

namespace Row141426
local instance : Fact (Nat.Prime 568669) := ⟨Elkies28.K28Q073.datum000.prime⟩
noncomputable def split : SplitData 568669 where
  t0 := Elkies28.K28Q073.datum000.translatedRoot
  t1 := Elkies28.K28Q073.datum001.translatedRoot
  t2 := Elkies28.K28Q073.datum002.translatedRoot
  exponent := Elkies28.K28Q073.datum000.exponent
  root0 := Elkies28.K28Q073.datum000.root
  root1 := Elkies28.K28Q073.datum001.root
  root2 := Elkies28.K28Q073.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46617, by decide⟩ ⟨46618, by decide⟩ ⟨46619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141426) = [(46617, 2), (46618, 2), (46619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum000 (mem233 Elkies28.K28Q073.datum000 hm0) ⟨46617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum001 (mem233 Elkies28.K28Q073.datum001 hm1) ⟨46618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum002 (mem233 Elkies28.K28Q073.datum002 hm2) ⟨46619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141426

namespace Row141427
local instance : Fact (Nat.Prime 568709) := ⟨Elkies28.K28Q073.datum005.prime⟩
noncomputable def split : SplitData 568709 where
  t0 := Elkies28.K28Q073.datum005.translatedRoot
  t1 := Elkies28.K28Q073.datum006.translatedRoot
  t2 := Elkies28.K28Q073.datum007.translatedRoot
  exponent := Elkies28.K28Q073.datum005.exponent
  root0 := Elkies28.K28Q073.datum005.root
  root1 := Elkies28.K28Q073.datum006.root
  root2 := Elkies28.K28Q073.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46622, by decide⟩ ⟨46623, by decide⟩ ⟨46624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141427) = [(46622, 2), (46623, 2), (46624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum005 (mem233 Elkies28.K28Q073.datum005 hm0) ⟨46622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum006 (mem233 Elkies28.K28Q073.datum006 hm1) ⟨46623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum007 (mem233 Elkies28.K28Q073.datum007 hm2) ⟨46624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141427

namespace Row141428
local instance : Fact (Nat.Prime 568723) := ⟨Elkies28.K28Q073.datum008.prime⟩
noncomputable def split : SplitData 568723 where
  t0 := Elkies28.K28Q073.datum008.translatedRoot
  t1 := Elkies28.K28Q073.datum009.translatedRoot
  t2 := Elkies28.K28Q073.datum010.translatedRoot
  exponent := Elkies28.K28Q073.datum008.exponent
  root0 := Elkies28.K28Q073.datum008.root
  root1 := Elkies28.K28Q073.datum009.root
  root2 := Elkies28.K28Q073.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46625, by decide⟩ ⟨46626, by decide⟩ ⟨46627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141428) = [(46625, 2), (46626, 2), (46627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum008 (mem233 Elkies28.K28Q073.datum008 hm0) ⟨46625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum009 (mem233 Elkies28.K28Q073.datum009 hm1) ⟨46626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum010 (mem233 Elkies28.K28Q073.datum010 hm2) ⟨46627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141428

namespace Row141429
local instance : Fact (Nat.Prime 568831) := ⟨Elkies28.K28Q073.datum013.prime⟩
noncomputable def split : SplitData 568831 where
  t0 := Elkies28.K28Q073.datum013.translatedRoot
  t1 := Elkies28.K28Q073.datum014.translatedRoot
  t2 := Elkies28.K28Q073.datum015.translatedRoot
  exponent := Elkies28.K28Q073.datum013.exponent
  root0 := Elkies28.K28Q073.datum013.root
  root1 := Elkies28.K28Q073.datum014.root
  root2 := Elkies28.K28Q073.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46630, by decide⟩ ⟨46631, by decide⟩ ⟨46632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141429) = [(46630, 2), (46631, 2), (46632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum013 (mem233 Elkies28.K28Q073.datum013 hm0) ⟨46630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum014 (mem233 Elkies28.K28Q073.datum014 hm1) ⟨46631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum015 (mem233 Elkies28.K28Q073.datum015 hm2) ⟨46632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141429

namespace Row141430
local instance : Fact (Nat.Prime 568907) := ⟨Elkies28.K28Q073.datum017.prime⟩
noncomputable def split : SplitData 568907 where
  t0 := Elkies28.K28Q073.datum017.translatedRoot
  t1 := Elkies28.K28Q073.datum018.translatedRoot
  t2 := Elkies28.K28Q073.datum019.translatedRoot
  exponent := Elkies28.K28Q073.datum017.exponent
  root0 := Elkies28.K28Q073.datum017.root
  root1 := Elkies28.K28Q073.datum018.root
  root2 := Elkies28.K28Q073.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46634, by decide⟩ ⟨46635, by decide⟩ ⟨46636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141430) = [(46634, 2), (46635, 2), (46636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum017 (mem233 Elkies28.K28Q073.datum017 hm0) ⟨46634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum018 (mem233 Elkies28.K28Q073.datum018 hm1) ⟨46635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum019 (mem233 Elkies28.K28Q073.datum019 hm2) ⟨46636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141430

namespace Row141431
local instance : Fact (Nat.Prime 568979) := ⟨Elkies28.K28Q073.datum022.prime⟩
noncomputable def split : SplitData 568979 where
  t0 := Elkies28.K28Q073.datum022.translatedRoot
  t1 := Elkies28.K28Q073.datum023.translatedRoot
  t2 := Elkies28.K28Q073.datum024.translatedRoot
  exponent := Elkies28.K28Q073.datum022.exponent
  root0 := Elkies28.K28Q073.datum022.root
  root1 := Elkies28.K28Q073.datum023.root
  root2 := Elkies28.K28Q073.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46639, by decide⟩ ⟨46640, by decide⟩ ⟨46641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141431) = [(46639, 2), (46640, 2), (46641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum022 (mem233 Elkies28.K28Q073.datum022 hm0) ⟨46639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum023 (mem233 Elkies28.K28Q073.datum023 hm1) ⟨46640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum024 (mem233 Elkies28.K28Q073.datum024 hm2) ⟨46641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141431

namespace Row141432
local instance : Fact (Nat.Prime 568991) := ⟨Elkies28.K28Q073.datum026.prime⟩
noncomputable def split : SplitData 568991 where
  t0 := Elkies28.K28Q073.datum026.translatedRoot
  t1 := Elkies28.K28Q073.datum027.translatedRoot
  t2 := Elkies28.K28Q073.datum028.translatedRoot
  exponent := Elkies28.K28Q073.datum026.exponent
  root0 := Elkies28.K28Q073.datum026.root
  root1 := Elkies28.K28Q073.datum027.root
  root2 := Elkies28.K28Q073.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46643, by decide⟩ ⟨46644, by decide⟩ ⟨46645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141432) = [(46643, 2), (46644, 2), (46645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum026 (mem233 Elkies28.K28Q073.datum026 hm0) ⟨46643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum027 (mem233 Elkies28.K28Q073.datum027 hm1) ⟨46644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum028 (mem233 Elkies28.K28Q073.datum028 hm2) ⟨46645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141432

namespace Row141433
local instance : Fact (Nat.Prime 569003) := ⟨Elkies28.K28Q073.datum029.prime⟩
noncomputable def split : SplitData 569003 where
  t0 := Elkies28.K28Q073.datum029.translatedRoot
  t1 := Elkies28.K28Q073.datum030.translatedRoot
  t2 := Elkies28.K28Q073.datum031.translatedRoot
  exponent := Elkies28.K28Q073.datum029.exponent
  root0 := Elkies28.K28Q073.datum029.root
  root1 := Elkies28.K28Q073.datum030.root
  root2 := Elkies28.K28Q073.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46646, by decide⟩ ⟨46647, by decide⟩ ⟨46648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141433) = [(46646, 2), (46647, 2), (46648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum029 (mem233 Elkies28.K28Q073.datum029 hm0) ⟨46646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum030 (mem233 Elkies28.K28Q073.datum030 hm1) ⟨46647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum031 (mem233 Elkies28.K28Q073.datum031 hm2) ⟨46648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141433

namespace Row141434
local instance : Fact (Nat.Prime 569057) := ⟨Elkies28.K28Q073.datum035.prime⟩
noncomputable def split : SplitData 569057 where
  t0 := Elkies28.K28Q073.datum035.translatedRoot
  t1 := Elkies28.K28Q073.datum036.translatedRoot
  t2 := Elkies28.K28Q073.datum037.translatedRoot
  exponent := Elkies28.K28Q073.datum035.exponent
  root0 := Elkies28.K28Q073.datum035.root
  root1 := Elkies28.K28Q073.datum036.root
  root2 := Elkies28.K28Q073.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46652, by decide⟩ ⟨46653, by decide⟩ ⟨46654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141434) = [(46652, 2), (46653, 2), (46654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum035 (mem233 Elkies28.K28Q073.datum035 hm0) ⟨46652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum036 (mem233 Elkies28.K28Q073.datum036 hm1) ⟨46653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum037 (mem233 Elkies28.K28Q073.datum037 hm2) ⟨46654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141434

namespace Row141435
local instance : Fact (Nat.Prime 569117) := ⟨Elkies28.K28Q073.datum041.prime⟩
noncomputable def split : SplitData 569117 where
  t0 := Elkies28.K28Q073.datum041.translatedRoot
  t1 := Elkies28.K28Q073.datum042.translatedRoot
  t2 := Elkies28.K28Q073.datum043.translatedRoot
  exponent := Elkies28.K28Q073.datum041.exponent
  root0 := Elkies28.K28Q073.datum041.root
  root1 := Elkies28.K28Q073.datum042.root
  root2 := Elkies28.K28Q073.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46658, by decide⟩ ⟨46659, by decide⟩ ⟨46660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141435) = [(46658, 2), (46659, 2), (46660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum041 (mem233 Elkies28.K28Q073.datum041 hm0) ⟨46658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum042 (mem233 Elkies28.K28Q073.datum042 hm1) ⟨46659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum043 (mem233 Elkies28.K28Q073.datum043 hm2) ⟨46660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141435

namespace Row141436
local instance : Fact (Nat.Prime 569201) := ⟨Elkies28.K28Q073.datum047.prime⟩
noncomputable def split : SplitData 569201 where
  t0 := Elkies28.K28Q073.datum047.translatedRoot
  t1 := Elkies28.K28Q073.datum048.translatedRoot
  t2 := Elkies28.K28Q073.datum049.translatedRoot
  exponent := Elkies28.K28Q073.datum047.exponent
  root0 := Elkies28.K28Q073.datum047.root
  root1 := Elkies28.K28Q073.datum048.root
  root2 := Elkies28.K28Q073.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46664, by decide⟩ ⟨46665, by decide⟩ ⟨46666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141436) = [(46664, 2), (46665, 2), (46666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum047 (mem233 Elkies28.K28Q073.datum047 hm0) ⟨46664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum048 (mem233 Elkies28.K28Q073.datum048 hm1) ⟨46665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum049 (mem233 Elkies28.K28Q073.datum049 hm2) ⟨46666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141436

namespace Row141437
local instance : Fact (Nat.Prime 569533) := ⟨Elkies28.K28Q073.datum063.prime⟩
noncomputable def split : SplitData 569533 where
  t0 := Elkies28.K28Q073.datum063.translatedRoot
  t1 := Elkies28.K28Q073.datum064.translatedRoot
  t2 := Elkies28.K28Q073.datum065.translatedRoot
  exponent := Elkies28.K28Q073.datum063.exponent
  root0 := Elkies28.K28Q073.datum063.root
  root1 := Elkies28.K28Q073.datum064.root
  root2 := Elkies28.K28Q073.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46680, by decide⟩ ⟨46681, by decide⟩ ⟨46682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141437) = [(46680, 2), (46681, 2), (46682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum063 (mem233 Elkies28.K28Q073.datum063 hm0) ⟨46680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum064 (mem233 Elkies28.K28Q073.datum064 hm1) ⟨46681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum065 (mem233 Elkies28.K28Q073.datum065 hm2) ⟨46682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141437

namespace Row141438
local instance : Fact (Nat.Prime 569573) := ⟨Elkies28.K28Q073.datum066.prime⟩
noncomputable def split : SplitData 569573 where
  t0 := Elkies28.K28Q073.datum066.translatedRoot
  t1 := Elkies28.K28Q073.datum067.translatedRoot
  t2 := Elkies28.K28Q073.datum068.translatedRoot
  exponent := Elkies28.K28Q073.datum066.exponent
  root0 := Elkies28.K28Q073.datum066.root
  root1 := Elkies28.K28Q073.datum067.root
  root2 := Elkies28.K28Q073.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46683, by decide⟩ ⟨46684, by decide⟩ ⟨46685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141438) = [(46683, 2), (46684, 2), (46685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum066 (mem233 Elkies28.K28Q073.datum066 hm0) ⟨46683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum067 (mem233 Elkies28.K28Q073.datum067 hm1) ⟨46684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum068 (mem233 Elkies28.K28Q073.datum068 hm2) ⟨46685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141438

namespace Row141439
local instance : Fact (Nat.Prime 569579) := ⟨Elkies28.K28Q073.datum069.prime⟩
noncomputable def split : SplitData 569579 where
  t0 := Elkies28.K28Q073.datum069.translatedRoot
  t1 := Elkies28.K28Q073.datum070.translatedRoot
  t2 := Elkies28.K28Q073.datum071.translatedRoot
  exponent := Elkies28.K28Q073.datum069.exponent
  root0 := Elkies28.K28Q073.datum069.root
  root1 := Elkies28.K28Q073.datum070.root
  root2 := Elkies28.K28Q073.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46686, by decide⟩ ⟨46687, by decide⟩ ⟨46688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141439) = [(46686, 2), (46687, 2), (46688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum069 (mem233 Elkies28.K28Q073.datum069 hm0) ⟨46686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum070 (mem233 Elkies28.K28Q073.datum070 hm1) ⟨46687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum071 (mem233 Elkies28.K28Q073.datum071 hm2) ⟨46688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141439

namespace Row141440
local instance : Fact (Nat.Prime 569599) := ⟨Elkies28.K28Q073.datum072.prime⟩
noncomputable def split : SplitData 569599 where
  t0 := Elkies28.K28Q073.datum072.translatedRoot
  t1 := Elkies28.K28Q073.datum073.translatedRoot
  t2 := Elkies28.K28Q073.datum074.translatedRoot
  exponent := Elkies28.K28Q073.datum072.exponent
  root0 := Elkies28.K28Q073.datum072.root
  root1 := Elkies28.K28Q073.datum073.root
  root2 := Elkies28.K28Q073.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46689, by decide⟩ ⟨46690, by decide⟩ ⟨46691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141440) = [(46689, 2), (46690, 2), (46691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum072 (mem233 Elkies28.K28Q073.datum072 hm0) ⟨46689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum073 (mem233 Elkies28.K28Q073.datum073 hm1) ⟨46690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum074 (mem233 Elkies28.K28Q073.datum074 hm2) ⟨46691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141440

namespace Row141441
local instance : Fact (Nat.Prime 569617) := ⟨Elkies28.K28Q073.datum077.prime⟩
noncomputable def split : SplitData 569617 where
  t0 := Elkies28.K28Q073.datum077.translatedRoot
  t1 := Elkies28.K28Q073.datum078.translatedRoot
  t2 := Elkies28.K28Q073.datum079.translatedRoot
  exponent := Elkies28.K28Q073.datum077.exponent
  root0 := Elkies28.K28Q073.datum077.root
  root1 := Elkies28.K28Q073.datum078.root
  root2 := Elkies28.K28Q073.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46694, by decide⟩ ⟨46695, by decide⟩ ⟨46696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141441) = [(46694, 2), (46695, 2), (46696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum077 (mem233 Elkies28.K28Q073.datum077 hm0) ⟨46694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum078 (mem233 Elkies28.K28Q073.datum078 hm1) ⟨46695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum079 (mem233 Elkies28.K28Q073.datum079 hm2) ⟨46696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141441

namespace Row141442
local instance : Fact (Nat.Prime 569717) := ⟨Elkies28.K28Q073.datum084.prime⟩
noncomputable def split : SplitData 569717 where
  t0 := Elkies28.K28Q073.datum084.translatedRoot
  t1 := Elkies28.K28Q073.datum085.translatedRoot
  t2 := Elkies28.K28Q073.datum086.translatedRoot
  exponent := Elkies28.K28Q073.datum084.exponent
  root0 := Elkies28.K28Q073.datum084.root
  root1 := Elkies28.K28Q073.datum085.root
  root2 := Elkies28.K28Q073.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46701, by decide⟩ ⟨46702, by decide⟩ ⟨46703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141442) = [(46701, 2), (46702, 2), (46703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum084 (mem233 Elkies28.K28Q073.datum084 hm0) ⟨46701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum085 (mem233 Elkies28.K28Q073.datum085 hm1) ⟨46702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum086 (mem233 Elkies28.K28Q073.datum086 hm2) ⟨46703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141442

namespace Row141443
local instance : Fact (Nat.Prime 569729) := ⟨Elkies28.K28Q073.datum087.prime⟩
noncomputable def split : SplitData 569729 where
  t0 := Elkies28.K28Q073.datum087.translatedRoot
  t1 := Elkies28.K28Q073.datum088.translatedRoot
  t2 := Elkies28.K28Q073.datum089.translatedRoot
  exponent := Elkies28.K28Q073.datum087.exponent
  root0 := Elkies28.K28Q073.datum087.root
  root1 := Elkies28.K28Q073.datum088.root
  root2 := Elkies28.K28Q073.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46704, by decide⟩ ⟨46705, by decide⟩ ⟨46706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141443) = [(46704, 2), (46705, 2), (46706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum087 (mem233 Elkies28.K28Q073.datum087 hm0) ⟨46704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum088 (mem233 Elkies28.K28Q073.datum088 hm1) ⟨46705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum089 (mem233 Elkies28.K28Q073.datum089 hm2) ⟨46706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141443

namespace Row141444
local instance : Fact (Nat.Prime 569771) := ⟨Elkies28.K28Q073.datum091.prime⟩
noncomputable def split : SplitData 569771 where
  t0 := Elkies28.K28Q073.datum091.translatedRoot
  t1 := Elkies28.K28Q073.datum092.translatedRoot
  t2 := Elkies28.K28Q073.datum093.translatedRoot
  exponent := Elkies28.K28Q073.datum091.exponent
  root0 := Elkies28.K28Q073.datum091.root
  root1 := Elkies28.K28Q073.datum092.root
  root2 := Elkies28.K28Q073.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46708, by decide⟩ ⟨46709, by decide⟩ ⟨46710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141444) = [(46708, 2), (46709, 2), (46710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum091 (mem233 Elkies28.K28Q073.datum091 hm0) ⟨46708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum092 (mem233 Elkies28.K28Q073.datum092 hm1) ⟨46709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum093 (mem233 Elkies28.K28Q073.datum093 hm2) ⟨46710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141444

namespace Row141445
local instance : Fact (Nat.Prime 569893) := ⟨Elkies28.K28Q073.datum103.prime⟩
noncomputable def split : SplitData 569893 where
  t0 := Elkies28.K28Q073.datum103.translatedRoot
  t1 := Elkies28.K28Q073.datum104.translatedRoot
  t2 := Elkies28.K28Q073.datum105.translatedRoot
  exponent := Elkies28.K28Q073.datum103.exponent
  root0 := Elkies28.K28Q073.datum103.root
  root1 := Elkies28.K28Q073.datum104.root
  root2 := Elkies28.K28Q073.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46720, by decide⟩ ⟨46721, by decide⟩ ⟨46722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141445) = [(46720, 2), (46721, 2), (46722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum103 (mem233 Elkies28.K28Q073.datum103 hm0) ⟨46720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum104 (mem233 Elkies28.K28Q073.datum104 hm1) ⟨46721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum105 (mem233 Elkies28.K28Q073.datum105 hm2) ⟨46722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141445

namespace Row141446
local instance : Fact (Nat.Prime 569903) := ⟨Elkies28.K28Q073.datum106.prime⟩
noncomputable def split : SplitData 569903 where
  t0 := Elkies28.K28Q073.datum106.translatedRoot
  t1 := Elkies28.K28Q073.datum107.translatedRoot
  t2 := Elkies28.K28Q073.datum108.translatedRoot
  exponent := Elkies28.K28Q073.datum106.exponent
  root0 := Elkies28.K28Q073.datum106.root
  root1 := Elkies28.K28Q073.datum107.root
  root2 := Elkies28.K28Q073.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46723, by decide⟩ ⟨46724, by decide⟩ ⟨46725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141446) = [(46723, 2), (46724, 2), (46725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum106 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum107 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum108 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum106 (mem233 Elkies28.K28Q073.datum106 hm0) ⟨46723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum107 (mem233 Elkies28.K28Q073.datum107 hm1) ⟨46724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum108 (mem233 Elkies28.K28Q073.datum108 hm2) ⟨46725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141446

namespace Row141447
local instance : Fact (Nat.Prime 570071) := ⟨Elkies28.K28Q073.datum114.prime⟩
noncomputable def split : SplitData 570071 where
  t0 := Elkies28.K28Q073.datum114.translatedRoot
  t1 := Elkies28.K28Q073.datum115.translatedRoot
  t2 := Elkies28.K28Q073.datum116.translatedRoot
  exponent := Elkies28.K28Q073.datum114.exponent
  root0 := Elkies28.K28Q073.datum114.root
  root1 := Elkies28.K28Q073.datum115.root
  root2 := Elkies28.K28Q073.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46731, by decide⟩ ⟨46732, by decide⟩ ⟨46733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141447) = [(46731, 2), (46732, 2), (46733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum114 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum115 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum116 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum114 (mem233 Elkies28.K28Q073.datum114 hm0) ⟨46731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum115 (mem233 Elkies28.K28Q073.datum115 hm1) ⟨46732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum116 (mem233 Elkies28.K28Q073.datum116 hm2) ⟨46733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141447

def part000 : List (Fin 149155) := [rowFin 141348, rowFin 141349, rowFin 141350, rowFin 141351, rowFin 141352, rowFin 141353, rowFin 141354, rowFin 141355, rowFin 141356, rowFin 141357]

def part001 : List (Fin 149155) := [rowFin 141358, rowFin 141359, rowFin 141360, rowFin 141361, rowFin 141362, rowFin 141363, rowFin 141364, rowFin 141365, rowFin 141366, rowFin 141367]

def part002 : List (Fin 149155) := [rowFin 141368, rowFin 141369, rowFin 141370, rowFin 141371, rowFin 141372, rowFin 141373, rowFin 141374, rowFin 141375, rowFin 141376, rowFin 141377]

def part003 : List (Fin 149155) := [rowFin 141378, rowFin 141379, rowFin 141380, rowFin 141381, rowFin 141382, rowFin 141383, rowFin 141384, rowFin 141385, rowFin 141386, rowFin 141387]

def part004 : List (Fin 149155) := [rowFin 141388, rowFin 141389, rowFin 141390, rowFin 141391, rowFin 141392, rowFin 141393, rowFin 141394, rowFin 141395, rowFin 141396, rowFin 141397]

def part005 : List (Fin 149155) := [rowFin 141398, rowFin 141399, rowFin 141400, rowFin 141401, rowFin 141402, rowFin 141403, rowFin 141404, rowFin 141405, rowFin 141406, rowFin 141407]

def part006 : List (Fin 149155) := [rowFin 141408, rowFin 141409, rowFin 141410, rowFin 141411, rowFin 141412, rowFin 141413, rowFin 141414, rowFin 141415, rowFin 141416, rowFin 141417]

def part007 : List (Fin 149155) := [rowFin 141418, rowFin 141419, rowFin 141420, rowFin 141421, rowFin 141422, rowFin 141423, rowFin 141424, rowFin 141425, rowFin 141426, rowFin 141427]

def part008 : List (Fin 149155) := [rowFin 141428, rowFin 141429, rowFin 141430, rowFin 141431, rowFin 141432, rowFin 141433, rowFin 141434, rowFin 141435, rowFin 141436, rowFin 141437]

def part009 : List (Fin 149155) := [rowFin 141438, rowFin 141439, rowFin 141440, rowFin 141441, rowFin 141442, rowFin 141443, rowFin 141444, rowFin 141445, rowFin 141446, rowFin 141447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141348.done (And.intro Row141349.done (And.intro Row141350.done (And.intro Row141351.done (And.intro Row141352.done (And.intro Row141353.done (And.intro Row141354.done (And.intro Row141355.done (And.intro Row141356.done (Row141357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141358.done (And.intro Row141359.done (And.intro Row141360.done (And.intro Row141361.done (And.intro Row141362.done (And.intro Row141363.done (And.intro Row141364.done (And.intro Row141365.done (And.intro Row141366.done (Row141367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141368.done (And.intro Row141369.done (And.intro Row141370.done (And.intro Row141371.done (And.intro Row141372.done (And.intro Row141373.done (And.intro Row141374.done (And.intro Row141375.done (And.intro Row141376.done (Row141377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141378.done (And.intro Row141379.done (And.intro Row141380.done (And.intro Row141381.done (And.intro Row141382.done (And.intro Row141383.done (And.intro Row141384.done (And.intro Row141385.done (And.intro Row141386.done (Row141387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141388.done (And.intro Row141389.done (And.intro Row141390.done (And.intro Row141391.done (And.intro Row141392.done (And.intro Row141393.done (And.intro Row141394.done (And.intro Row141395.done (And.intro Row141396.done (Row141397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141398.done (And.intro Row141399.done (And.intro Row141400.done (And.intro Row141401.done (And.intro Row141402.done (And.intro Row141403.done (And.intro Row141404.done (And.intro Row141405.done (And.intro Row141406.done (Row141407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141408.done (And.intro Row141409.done (And.intro Row141410.done (And.intro Row141411.done (And.intro Row141412.done (And.intro Row141413.done (And.intro Row141414.done (And.intro Row141415.done (And.intro Row141416.done (Row141417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141418.done (And.intro Row141419.done (And.intro Row141420.done (And.intro Row141421.done (And.intro Row141422.done (And.intro Row141423.done (And.intro Row141424.done (And.intro Row141425.done (And.intro Row141426.done (Row141427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141428.done (And.intro Row141429.done (And.intro Row141430.done (And.intro Row141431.done (And.intro Row141432.done (And.intro Row141433.done (And.intro Row141434.done (And.intro Row141435.done (And.intro Row141436.done (Row141437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141438.done (And.intro Row141439.done (And.intro Row141440.done (And.intro Row141441.done (And.intro Row141442.done (And.intro Row141443.done (And.intro Row141444.done (And.intro Row141445.done (And.intro Row141446.done (Row141447.done)))))))))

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
end Elkies28.ScalarShards.G078
