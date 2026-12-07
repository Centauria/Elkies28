import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q011
import roots.K28Q012
import roots.K28Q013

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G038
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem110 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C110.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem111 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C111.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

private lemma mem112 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C112.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem113 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C113.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row137348
local instance : Fact (Nat.Prime 250153) := ⟨Elkies28.K28Q011.datum269.prime⟩
noncomputable def split : SplitData 250153 where
  t0 := Elkies28.K28Q011.datum269.translatedRoot
  t1 := Elkies28.K28Q011.datum270.translatedRoot
  t2 := Elkies28.K28Q011.datum271.translatedRoot
  exponent := Elkies28.K28Q011.datum269.exponent
  root0 := Elkies28.K28Q011.datum269.root
  root1 := Elkies28.K28Q011.datum270.root
  root2 := Elkies28.K28Q011.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22086, by decide⟩ ⟨22087, by decide⟩ ⟨22088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137348) = [(22086, 2), (22087, 2), (22088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum269 (mem110 Elkies28.K28Q011.datum269 hm0) ⟨22086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum270 (mem110 Elkies28.K28Q011.datum270 hm1) ⟨22087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum271 (mem110 Elkies28.K28Q011.datum271 hm2) ⟨22088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137348

namespace Row137349
local instance : Fact (Nat.Prime 250301) := ⟨Elkies28.K28Q011.datum275.prime⟩
noncomputable def split : SplitData 250301 where
  t0 := Elkies28.K28Q011.datum275.translatedRoot
  t1 := Elkies28.K28Q011.datum276.translatedRoot
  t2 := Elkies28.K28Q011.datum277.translatedRoot
  exponent := Elkies28.K28Q011.datum275.exponent
  root0 := Elkies28.K28Q011.datum275.root
  root1 := Elkies28.K28Q011.datum276.root
  root2 := Elkies28.K28Q011.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22092, by decide⟩ ⟨22093, by decide⟩ ⟨22094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137349) = [(22092, 2), (22093, 2), (22094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum275 (mem110 Elkies28.K28Q011.datum275 hm0) ⟨22092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum276 (mem110 Elkies28.K28Q011.datum276 hm1) ⟨22093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum277 (mem110 Elkies28.K28Q011.datum277 hm2) ⟨22094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137349

namespace Row137350
local instance : Fact (Nat.Prime 250441) := ⟨Elkies28.K28Q011.datum281.prime⟩
noncomputable def split : SplitData 250441 where
  t0 := Elkies28.K28Q011.datum281.translatedRoot
  t1 := Elkies28.K28Q011.datum282.translatedRoot
  t2 := Elkies28.K28Q011.datum283.translatedRoot
  exponent := Elkies28.K28Q011.datum281.exponent
  root0 := Elkies28.K28Q011.datum281.root
  root1 := Elkies28.K28Q011.datum282.root
  root2 := Elkies28.K28Q011.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22098, by decide⟩ ⟨22099, by decide⟩ ⟨22100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137350) = [(22098, 2), (22099, 2), (22100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum281 (mem110 Elkies28.K28Q011.datum281 hm0) ⟨22098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum282 (mem110 Elkies28.K28Q011.datum282 hm1) ⟨22099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum283 (mem110 Elkies28.K28Q011.datum283 hm2) ⟨22100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137350

namespace Row137351
local instance : Fact (Nat.Prime 250693) := ⟨Elkies28.K28Q011.datum289.prime⟩
noncomputable def split : SplitData 250693 where
  t0 := Elkies28.K28Q011.datum289.translatedRoot
  t1 := Elkies28.K28Q011.datum290.translatedRoot
  t2 := Elkies28.K28Q011.datum291.translatedRoot
  exponent := Elkies28.K28Q011.datum289.exponent
  root0 := Elkies28.K28Q011.datum289.root
  root1 := Elkies28.K28Q011.datum290.root
  root2 := Elkies28.K28Q011.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22106, by decide⟩ ⟨22107, by decide⟩ ⟨22108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137351) = [(22106, 2), (22107, 2), (22108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum289 (mem110 Elkies28.K28Q011.datum289 hm0) ⟨22106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum290 (mem110 Elkies28.K28Q011.datum290 hm1) ⟨22107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum291 (mem110 Elkies28.K28Q011.datum291 hm2) ⟨22108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137351

namespace Row137352
local instance : Fact (Nat.Prime 250753) := ⟨Elkies28.K28Q011.datum297.prime⟩
noncomputable def split : SplitData 250753 where
  t0 := Elkies28.K28Q011.datum297.translatedRoot
  t1 := Elkies28.K28Q011.datum298.translatedRoot
  t2 := Elkies28.K28Q011.datum299.translatedRoot
  exponent := Elkies28.K28Q011.datum297.exponent
  root0 := Elkies28.K28Q011.datum297.root
  root1 := Elkies28.K28Q011.datum298.root
  root2 := Elkies28.K28Q011.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22114, by decide⟩ ⟨22115, by decide⟩ ⟨22116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137352) = [(22114, 2), (22115, 2), (22116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum297 (mem110 Elkies28.K28Q011.datum297 hm0) ⟨22114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum298 (mem110 Elkies28.K28Q011.datum298 hm1) ⟨22115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum299 (mem110 Elkies28.K28Q011.datum299 hm2) ⟨22116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137352

namespace Row137353
local instance : Fact (Nat.Prime 250807) := ⟨Elkies28.K28Q011.datum302.prime⟩
noncomputable def split : SplitData 250807 where
  t0 := Elkies28.K28Q011.datum302.translatedRoot
  t1 := Elkies28.K28Q011.datum303.translatedRoot
  t2 := Elkies28.K28Q011.datum304.translatedRoot
  exponent := Elkies28.K28Q011.datum302.exponent
  root0 := Elkies28.K28Q011.datum302.root
  root1 := Elkies28.K28Q011.datum303.root
  root2 := Elkies28.K28Q011.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22119, by decide⟩ ⟨22120, by decide⟩ ⟨22121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137353) = [(22119, 2), (22120, 2), (22121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum302 (mem110 Elkies28.K28Q011.datum302 hm0) ⟨22119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum303 (mem110 Elkies28.K28Q011.datum303 hm1) ⟨22120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum304 (mem110 Elkies28.K28Q011.datum304 hm2) ⟨22121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137353

namespace Row137354
local instance : Fact (Nat.Prime 250829) := ⟨Elkies28.K28Q011.datum306.prime⟩
noncomputable def split : SplitData 250829 where
  t0 := Elkies28.K28Q011.datum306.translatedRoot
  t1 := Elkies28.K28Q011.datum307.translatedRoot
  t2 := Elkies28.K28Q011.datum308.translatedRoot
  exponent := Elkies28.K28Q011.datum306.exponent
  root0 := Elkies28.K28Q011.datum306.root
  root1 := Elkies28.K28Q011.datum307.root
  root2 := Elkies28.K28Q011.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22123, by decide⟩ ⟨22124, by decide⟩ ⟨22125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137354) = [(22123, 2), (22124, 2), (22125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum306 (mem110 Elkies28.K28Q011.datum306 hm0) ⟨22123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum307 (mem110 Elkies28.K28Q011.datum307 hm1) ⟨22124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum308 (mem110 Elkies28.K28Q011.datum308 hm2) ⟨22125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137354

namespace Row137355
local instance : Fact (Nat.Prime 250871) := ⟨Elkies28.K28Q011.datum311.prime⟩
noncomputable def split : SplitData 250871 where
  t0 := Elkies28.K28Q011.datum311.translatedRoot
  t1 := Elkies28.K28Q011.datum312.translatedRoot
  t2 := Elkies28.K28Q011.datum313.translatedRoot
  exponent := Elkies28.K28Q011.datum311.exponent
  root0 := Elkies28.K28Q011.datum311.root
  root1 := Elkies28.K28Q011.datum312.root
  root2 := Elkies28.K28Q011.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22128, by decide⟩ ⟨22129, by decide⟩ ⟨22130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137355) = [(22128, 2), (22129, 2), (22130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum311 (mem110 Elkies28.K28Q011.datum311 hm0) ⟨22128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum312 (mem110 Elkies28.K28Q011.datum312 hm1) ⟨22129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum313 (mem110 Elkies28.K28Q011.datum313 hm2) ⟨22130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137355

namespace Row137356
local instance : Fact (Nat.Prime 250889) := ⟨Elkies28.K28Q011.datum314.prime⟩
noncomputable def split : SplitData 250889 where
  t0 := Elkies28.K28Q011.datum314.translatedRoot
  t1 := Elkies28.K28Q011.datum315.translatedRoot
  t2 := Elkies28.K28Q011.datum316.translatedRoot
  exponent := Elkies28.K28Q011.datum314.exponent
  root0 := Elkies28.K28Q011.datum314.root
  root1 := Elkies28.K28Q011.datum315.root
  root2 := Elkies28.K28Q011.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22131, by decide⟩ ⟨22132, by decide⟩ ⟨22133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137356) = [(22131, 2), (22132, 2), (22133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum314 (mem110 Elkies28.K28Q011.datum314 hm0) ⟨22131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum315 (mem110 Elkies28.K28Q011.datum315 hm1) ⟨22132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum316 (mem110 Elkies28.K28Q011.datum316 hm2) ⟨22133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137356

namespace Row137357
local instance : Fact (Nat.Prime 250969) := ⟨Elkies28.K28Q011.datum321.prime⟩
noncomputable def split : SplitData 250969 where
  t0 := Elkies28.K28Q011.datum321.translatedRoot
  t1 := Elkies28.K28Q011.datum322.translatedRoot
  t2 := Elkies28.K28Q011.datum323.translatedRoot
  exponent := Elkies28.K28Q011.datum321.exponent
  root0 := Elkies28.K28Q011.datum321.root
  root1 := Elkies28.K28Q011.datum322.root
  root2 := Elkies28.K28Q011.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22138, by decide⟩ ⟨22139, by decide⟩ ⟨22140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137357) = [(22138, 2), (22139, 2), (22140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum321 (mem110 Elkies28.K28Q011.datum321 hm0) ⟨22138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum322 (mem110 Elkies28.K28Q011.datum322 hm1) ⟨22139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum323 (mem110 Elkies28.K28Q011.datum323 hm2) ⟨22140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137357

namespace Row137358
local instance : Fact (Nat.Prime 251071) := ⟨Elkies28.K28Q011.datum328.prime⟩
noncomputable def split : SplitData 251071 where
  t0 := Elkies28.K28Q011.datum328.translatedRoot
  t1 := Elkies28.K28Q011.datum329.translatedRoot
  t2 := Elkies28.K28Q011.datum330.translatedRoot
  exponent := Elkies28.K28Q011.datum328.exponent
  root0 := Elkies28.K28Q011.datum328.root
  root1 := Elkies28.K28Q011.datum329.root
  root2 := Elkies28.K28Q011.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22145, by decide⟩ ⟨22146, by decide⟩ ⟨22147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137358) = [(22145, 2), (22146, 2), (22147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum328 (mem110 Elkies28.K28Q011.datum328 hm0) ⟨22145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum329 (mem110 Elkies28.K28Q011.datum329 hm1) ⟨22146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum330 (mem110 Elkies28.K28Q011.datum330 hm2) ⟨22147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137358

namespace Row137359
local instance : Fact (Nat.Prime 251219) := ⟨Elkies28.K28Q011.datum343.prime⟩
noncomputable def split : SplitData 251219 where
  t0 := Elkies28.K28Q011.datum343.translatedRoot
  t1 := Elkies28.K28Q011.datum344.translatedRoot
  t2 := Elkies28.K28Q011.datum345.translatedRoot
  exponent := Elkies28.K28Q011.datum343.exponent
  root0 := Elkies28.K28Q011.datum343.root
  root1 := Elkies28.K28Q011.datum344.root
  root2 := Elkies28.K28Q011.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22160, by decide⟩ ⟨22161, by decide⟩ ⟨22162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137359) = [(22160, 2), (22161, 2), (22162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum343 (mem110 Elkies28.K28Q011.datum343 hm0) ⟨22160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum344 (mem110 Elkies28.K28Q011.datum344 hm1) ⟨22161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum345 (mem110 Elkies28.K28Q011.datum345 hm2) ⟨22162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137359

namespace Row137360
local instance : Fact (Nat.Prime 251261) := ⟨Elkies28.K28Q011.datum349.prime⟩
noncomputable def split : SplitData 251261 where
  t0 := Elkies28.K28Q011.datum349.translatedRoot
  t1 := Elkies28.K28Q011.datum350.translatedRoot
  t2 := Elkies28.K28Q011.datum351.translatedRoot
  exponent := Elkies28.K28Q011.datum349.exponent
  root0 := Elkies28.K28Q011.datum349.root
  root1 := Elkies28.K28Q011.datum350.root
  root2 := Elkies28.K28Q011.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22166, by decide⟩ ⟨22167, by decide⟩ ⟨22168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137360) = [(22166, 2), (22167, 2), (22168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum349 (mem110 Elkies28.K28Q011.datum349 hm0) ⟨22166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum350 (mem110 Elkies28.K28Q011.datum350 hm1) ⟨22167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum351 (mem110 Elkies28.K28Q011.datum351 hm2) ⟨22168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137360

namespace Row137361
local instance : Fact (Nat.Prime 251323) := ⟨Elkies28.K28Q011.datum354.prime⟩
noncomputable def split : SplitData 251323 where
  t0 := Elkies28.K28Q011.datum354.translatedRoot
  t1 := Elkies28.K28Q011.datum355.translatedRoot
  t2 := Elkies28.K28Q011.datum356.translatedRoot
  exponent := Elkies28.K28Q011.datum354.exponent
  root0 := Elkies28.K28Q011.datum354.root
  root1 := Elkies28.K28Q011.datum355.root
  root2 := Elkies28.K28Q011.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22171, by decide⟩ ⟨22172, by decide⟩ ⟨22173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137361) = [(22171, 2), (22172, 2), (22173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum354 (mem110 Elkies28.K28Q011.datum354 hm0) ⟨22171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum355 (mem110 Elkies28.K28Q011.datum355 hm1) ⟨22172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum356 (mem110 Elkies28.K28Q011.datum356 hm2) ⟨22173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137361

namespace Row137362
local instance : Fact (Nat.Prime 251347) := ⟨Elkies28.K28Q011.datum357.prime⟩
noncomputable def split : SplitData 251347 where
  t0 := Elkies28.K28Q011.datum357.translatedRoot
  t1 := Elkies28.K28Q011.datum358.translatedRoot
  t2 := Elkies28.K28Q011.datum359.translatedRoot
  exponent := Elkies28.K28Q011.datum357.exponent
  root0 := Elkies28.K28Q011.datum357.root
  root1 := Elkies28.K28Q011.datum358.root
  root2 := Elkies28.K28Q011.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22174, by decide⟩ ⟨22175, by decide⟩ ⟨22176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137362) = [(22174, 2), (22175, 2), (22176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum357 (mem110 Elkies28.K28Q011.datum357 hm0) ⟨22174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum358 (mem110 Elkies28.K28Q011.datum358 hm1) ⟨22175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum359 (mem110 Elkies28.K28Q011.datum359 hm2) ⟨22176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137362

namespace Row137363
local instance : Fact (Nat.Prime 251437) := ⟨Elkies28.K28Q011.datum362.prime⟩
noncomputable def split : SplitData 251437 where
  t0 := Elkies28.K28Q011.datum362.translatedRoot
  t1 := Elkies28.K28Q011.datum363.translatedRoot
  t2 := Elkies28.K28Q011.datum364.translatedRoot
  exponent := Elkies28.K28Q011.datum362.exponent
  root0 := Elkies28.K28Q011.datum362.root
  root1 := Elkies28.K28Q011.datum363.root
  root2 := Elkies28.K28Q011.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22179, by decide⟩ ⟨22180, by decide⟩ ⟨22181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137363) = [(22179, 2), (22180, 2), (22181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum362 (mem110 Elkies28.K28Q011.datum362 hm0) ⟨22179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum363 (mem110 Elkies28.K28Q011.datum363 hm1) ⟨22180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum364 (mem110 Elkies28.K28Q011.datum364 hm2) ⟨22181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137363

namespace Row137364
local instance : Fact (Nat.Prime 251483) := ⟨Elkies28.K28Q011.datum369.prime⟩
noncomputable def split : SplitData 251483 where
  t0 := Elkies28.K28Q011.datum369.translatedRoot
  t1 := Elkies28.K28Q011.datum370.translatedRoot
  t2 := Elkies28.K28Q011.datum371.translatedRoot
  exponent := Elkies28.K28Q011.datum369.exponent
  root0 := Elkies28.K28Q011.datum369.root
  root1 := Elkies28.K28Q011.datum370.root
  root2 := Elkies28.K28Q011.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22186, by decide⟩ ⟨22187, by decide⟩ ⟨22188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137364) = [(22186, 2), (22187, 2), (22188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum369 (mem110 Elkies28.K28Q011.datum369 hm0) ⟨22186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum370 (mem110 Elkies28.K28Q011.datum370 hm1) ⟨22187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum371 (mem110 Elkies28.K28Q011.datum371 hm2) ⟨22188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137364

namespace Row137365
local instance : Fact (Nat.Prime 251491) := ⟨Elkies28.K28Q011.datum372.prime⟩
noncomputable def split : SplitData 251491 where
  t0 := Elkies28.K28Q011.datum372.translatedRoot
  t1 := Elkies28.K28Q011.datum373.translatedRoot
  t2 := Elkies28.K28Q011.datum374.translatedRoot
  exponent := Elkies28.K28Q011.datum372.exponent
  root0 := Elkies28.K28Q011.datum372.root
  root1 := Elkies28.K28Q011.datum373.root
  root2 := Elkies28.K28Q011.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22189, by decide⟩ ⟨22190, by decide⟩ ⟨22191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137365) = [(22189, 2), (22190, 2), (22191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum372 (mem110 Elkies28.K28Q011.datum372 hm0) ⟨22189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum373 (mem110 Elkies28.K28Q011.datum373 hm1) ⟨22190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum374 (mem110 Elkies28.K28Q011.datum374 hm2) ⟨22191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137365

namespace Row137366
local instance : Fact (Nat.Prime 251539) := ⟨Elkies28.K28Q011.datum377.prime⟩
noncomputable def split : SplitData 251539 where
  t0 := Elkies28.K28Q011.datum377.translatedRoot
  t1 := Elkies28.K28Q011.datum378.translatedRoot
  t2 := Elkies28.K28Q011.datum379.translatedRoot
  exponent := Elkies28.K28Q011.datum377.exponent
  root0 := Elkies28.K28Q011.datum377.root
  root1 := Elkies28.K28Q011.datum378.root
  root2 := Elkies28.K28Q011.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22194, by decide⟩ ⟨22195, by decide⟩ ⟨22196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137366) = [(22194, 2), (22195, 2), (22196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ Elkies28.K28C110.rawData := by simp [Elkies28.K28C110.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum377 (mem110 Elkies28.K28Q011.datum377 hm0) ⟨22194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum378 (mem110 Elkies28.K28Q011.datum378 hm1) ⟨22195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum379 (mem110 Elkies28.K28Q011.datum379 hm2) ⟨22196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137366

namespace Row137367
local instance : Fact (Nat.Prime 251917) := ⟨Elkies28.K28Q011.datum396.prime⟩
noncomputable def split : SplitData 251917 where
  t0 := Elkies28.K28Q011.datum396.translatedRoot
  t1 := Elkies28.K28Q011.datum397.translatedRoot
  t2 := Elkies28.K28Q011.datum398.translatedRoot
  exponent := Elkies28.K28Q011.datum396.exponent
  root0 := Elkies28.K28Q011.datum396.root
  root1 := Elkies28.K28Q011.datum397.root
  root2 := Elkies28.K28Q011.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22213, by decide⟩ ⟨22214, by decide⟩ ⟨22215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137367) = [(22213, 2), (22214, 2), (22215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q011.datum396 (mem111 Elkies28.K28Q011.datum396 hm0) ⟨22213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum397 (mem111 Elkies28.K28Q011.datum397 hm1) ⟨22214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q011.datum398 (mem111 Elkies28.K28Q011.datum398 hm2) ⟨22215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137367

namespace Row137368
local instance : Fact (Nat.Prime 252013) := ⟨Elkies28.K28Q012.datum004.prime⟩
noncomputable def split : SplitData 252013 where
  t0 := Elkies28.K28Q012.datum004.translatedRoot
  t1 := Elkies28.K28Q012.datum005.translatedRoot
  t2 := Elkies28.K28Q012.datum006.translatedRoot
  exponent := Elkies28.K28Q012.datum004.exponent
  root0 := Elkies28.K28Q012.datum004.root
  root1 := Elkies28.K28Q012.datum005.root
  root2 := Elkies28.K28Q012.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22221, by decide⟩ ⟨22222, by decide⟩ ⟨22223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137368) = [(22221, 2), (22222, 2), (22223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum004 (mem111 Elkies28.K28Q012.datum004 hm0) ⟨22221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum005 (mem111 Elkies28.K28Q012.datum005 hm1) ⟨22222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum006 (mem111 Elkies28.K28Q012.datum006 hm2) ⟨22223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137368

namespace Row137369
local instance : Fact (Nat.Prime 252233) := ⟨Elkies28.K28Q012.datum018.prime⟩
noncomputable def split : SplitData 252233 where
  t0 := Elkies28.K28Q012.datum018.translatedRoot
  t1 := Elkies28.K28Q012.datum019.translatedRoot
  t2 := Elkies28.K28Q012.datum020.translatedRoot
  exponent := Elkies28.K28Q012.datum018.exponent
  root0 := Elkies28.K28Q012.datum018.root
  root1 := Elkies28.K28Q012.datum019.root
  root2 := Elkies28.K28Q012.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22235, by decide⟩ ⟨22236, by decide⟩ ⟨22237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137369) = [(22235, 2), (22236, 2), (22237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum018 (mem111 Elkies28.K28Q012.datum018 hm0) ⟨22235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum019 (mem111 Elkies28.K28Q012.datum019 hm1) ⟨22236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum020 (mem111 Elkies28.K28Q012.datum020 hm2) ⟨22237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137369

namespace Row137370
local instance : Fact (Nat.Prime 252359) := ⟨Elkies28.K28Q012.datum026.prime⟩
noncomputable def split : SplitData 252359 where
  t0 := Elkies28.K28Q012.datum026.translatedRoot
  t1 := Elkies28.K28Q012.datum027.translatedRoot
  t2 := Elkies28.K28Q012.datum028.translatedRoot
  exponent := Elkies28.K28Q012.datum026.exponent
  root0 := Elkies28.K28Q012.datum026.root
  root1 := Elkies28.K28Q012.datum027.root
  root2 := Elkies28.K28Q012.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22243, by decide⟩ ⟨22244, by decide⟩ ⟨22245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137370) = [(22243, 2), (22244, 2), (22245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum026 (mem111 Elkies28.K28Q012.datum026 hm0) ⟨22243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum027 (mem111 Elkies28.K28Q012.datum027 hm1) ⟨22244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum028 (mem111 Elkies28.K28Q012.datum028 hm2) ⟨22245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137370

namespace Row137371
local instance : Fact (Nat.Prime 252391) := ⟨Elkies28.K28Q012.datum030.prime⟩
noncomputable def split : SplitData 252391 where
  t0 := Elkies28.K28Q012.datum030.translatedRoot
  t1 := Elkies28.K28Q012.datum031.translatedRoot
  t2 := Elkies28.K28Q012.datum032.translatedRoot
  exponent := Elkies28.K28Q012.datum030.exponent
  root0 := Elkies28.K28Q012.datum030.root
  root1 := Elkies28.K28Q012.datum031.root
  root2 := Elkies28.K28Q012.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22247, by decide⟩ ⟨22248, by decide⟩ ⟨22249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137371) = [(22247, 2), (22248, 2), (22249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum030 (mem111 Elkies28.K28Q012.datum030 hm0) ⟨22247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum031 (mem111 Elkies28.K28Q012.datum031 hm1) ⟨22248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum032 (mem111 Elkies28.K28Q012.datum032 hm2) ⟨22249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137371

namespace Row137372
local instance : Fact (Nat.Prime 252559) := ⟨Elkies28.K28Q012.datum039.prime⟩
noncomputable def split : SplitData 252559 where
  t0 := Elkies28.K28Q012.datum039.translatedRoot
  t1 := Elkies28.K28Q012.datum040.translatedRoot
  t2 := Elkies28.K28Q012.datum041.translatedRoot
  exponent := Elkies28.K28Q012.datum039.exponent
  root0 := Elkies28.K28Q012.datum039.root
  root1 := Elkies28.K28Q012.datum040.root
  root2 := Elkies28.K28Q012.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22256, by decide⟩ ⟨22257, by decide⟩ ⟨22258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137372) = [(22256, 2), (22257, 2), (22258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum039 (mem111 Elkies28.K28Q012.datum039 hm0) ⟨22256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum040 (mem111 Elkies28.K28Q012.datum040 hm1) ⟨22257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum041 (mem111 Elkies28.K28Q012.datum041 hm2) ⟨22258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137372

namespace Row137373
local instance : Fact (Nat.Prime 252887) := ⟨Elkies28.K28Q012.datum060.prime⟩
noncomputable def split : SplitData 252887 where
  t0 := Elkies28.K28Q012.datum060.translatedRoot
  t1 := Elkies28.K28Q012.datum061.translatedRoot
  t2 := Elkies28.K28Q012.datum062.translatedRoot
  exponent := Elkies28.K28Q012.datum060.exponent
  root0 := Elkies28.K28Q012.datum060.root
  root1 := Elkies28.K28Q012.datum061.root
  root2 := Elkies28.K28Q012.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22277, by decide⟩ ⟨22278, by decide⟩ ⟨22279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137373) = [(22277, 2), (22278, 2), (22279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum060 (mem111 Elkies28.K28Q012.datum060 hm0) ⟨22277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum061 (mem111 Elkies28.K28Q012.datum061 hm1) ⟨22278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum062 (mem111 Elkies28.K28Q012.datum062 hm2) ⟨22279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137373

namespace Row137374
local instance : Fact (Nat.Prime 252919) := ⟨Elkies28.K28Q012.datum067.prime⟩
noncomputable def split : SplitData 252919 where
  t0 := Elkies28.K28Q012.datum067.translatedRoot
  t1 := Elkies28.K28Q012.datum068.translatedRoot
  t2 := Elkies28.K28Q012.datum069.translatedRoot
  exponent := Elkies28.K28Q012.datum067.exponent
  root0 := Elkies28.K28Q012.datum067.root
  root1 := Elkies28.K28Q012.datum068.root
  root2 := Elkies28.K28Q012.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22284, by decide⟩ ⟨22285, by decide⟩ ⟨22286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137374) = [(22284, 2), (22285, 2), (22286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum067 (mem111 Elkies28.K28Q012.datum067 hm0) ⟨22284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum068 (mem111 Elkies28.K28Q012.datum068 hm1) ⟨22285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum069 (mem111 Elkies28.K28Q012.datum069 hm2) ⟨22286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137374

namespace Row137375
local instance : Fact (Nat.Prime 253109) := ⟨Elkies28.K28Q012.datum076.prime⟩
noncomputable def split : SplitData 253109 where
  t0 := Elkies28.K28Q012.datum076.translatedRoot
  t1 := Elkies28.K28Q012.datum077.translatedRoot
  t2 := Elkies28.K28Q012.datum078.translatedRoot
  exponent := Elkies28.K28Q012.datum076.exponent
  root0 := Elkies28.K28Q012.datum076.root
  root1 := Elkies28.K28Q012.datum077.root
  root2 := Elkies28.K28Q012.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22293, by decide⟩ ⟨22294, by decide⟩ ⟨22295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137375) = [(22293, 2), (22294, 2), (22295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum076 (mem111 Elkies28.K28Q012.datum076 hm0) ⟨22293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum077 (mem111 Elkies28.K28Q012.datum077 hm1) ⟨22294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum078 (mem111 Elkies28.K28Q012.datum078 hm2) ⟨22295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137375

namespace Row137376
local instance : Fact (Nat.Prime 253343) := ⟨Elkies28.K28Q012.datum083.prime⟩
noncomputable def split : SplitData 253343 where
  t0 := Elkies28.K28Q012.datum083.translatedRoot
  t1 := Elkies28.K28Q012.datum084.translatedRoot
  t2 := Elkies28.K28Q012.datum085.translatedRoot
  exponent := Elkies28.K28Q012.datum083.exponent
  root0 := Elkies28.K28Q012.datum083.root
  root1 := Elkies28.K28Q012.datum084.root
  root2 := Elkies28.K28Q012.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22300, by decide⟩ ⟨22301, by decide⟩ ⟨22302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137376) = [(22300, 2), (22301, 2), (22302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum083 (mem111 Elkies28.K28Q012.datum083 hm0) ⟨22300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum084 (mem111 Elkies28.K28Q012.datum084 hm1) ⟨22301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum085 (mem111 Elkies28.K28Q012.datum085 hm2) ⟨22302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137376

namespace Row137377
local instance : Fact (Nat.Prime 253369) := ⟨Elkies28.K28Q012.datum087.prime⟩
noncomputable def split : SplitData 253369 where
  t0 := Elkies28.K28Q012.datum087.translatedRoot
  t1 := Elkies28.K28Q012.datum088.translatedRoot
  t2 := Elkies28.K28Q012.datum089.translatedRoot
  exponent := Elkies28.K28Q012.datum087.exponent
  root0 := Elkies28.K28Q012.datum087.root
  root1 := Elkies28.K28Q012.datum088.root
  root2 := Elkies28.K28Q012.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22304, by decide⟩ ⟨22305, by decide⟩ ⟨22306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137377) = [(22304, 2), (22305, 2), (22306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum087 (mem111 Elkies28.K28Q012.datum087 hm0) ⟨22304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum088 (mem111 Elkies28.K28Q012.datum088 hm1) ⟨22305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum089 (mem111 Elkies28.K28Q012.datum089 hm2) ⟨22306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137377

namespace Row137378
local instance : Fact (Nat.Prime 253447) := ⟨Elkies28.K28Q012.datum091.prime⟩
noncomputable def split : SplitData 253447 where
  t0 := Elkies28.K28Q012.datum091.translatedRoot
  t1 := Elkies28.K28Q012.datum092.translatedRoot
  t2 := Elkies28.K28Q012.datum093.translatedRoot
  exponent := Elkies28.K28Q012.datum091.exponent
  root0 := Elkies28.K28Q012.datum091.root
  root1 := Elkies28.K28Q012.datum092.root
  root2 := Elkies28.K28Q012.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22308, by decide⟩ ⟨22309, by decide⟩ ⟨22310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137378) = [(22308, 2), (22309, 2), (22310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum091 (mem111 Elkies28.K28Q012.datum091 hm0) ⟨22308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum092 (mem111 Elkies28.K28Q012.datum092 hm1) ⟨22309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum093 (mem111 Elkies28.K28Q012.datum093 hm2) ⟨22310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137378

namespace Row137379
local instance : Fact (Nat.Prime 253493) := ⟨Elkies28.K28Q012.datum095.prime⟩
noncomputable def split : SplitData 253493 where
  t0 := Elkies28.K28Q012.datum095.translatedRoot
  t1 := Elkies28.K28Q012.datum096.translatedRoot
  t2 := Elkies28.K28Q012.datum097.translatedRoot
  exponent := Elkies28.K28Q012.datum095.exponent
  root0 := Elkies28.K28Q012.datum095.root
  root1 := Elkies28.K28Q012.datum096.root
  root2 := Elkies28.K28Q012.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22312, by decide⟩ ⟨22313, by decide⟩ ⟨22314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137379) = [(22312, 2), (22313, 2), (22314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum095 (mem111 Elkies28.K28Q012.datum095 hm0) ⟨22312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum096 (mem111 Elkies28.K28Q012.datum096 hm1) ⟨22313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum097 (mem111 Elkies28.K28Q012.datum097 hm2) ⟨22314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137379

namespace Row137380
local instance : Fact (Nat.Prime 253537) := ⟨Elkies28.K28Q012.datum099.prime⟩
noncomputable def split : SplitData 253537 where
  t0 := Elkies28.K28Q012.datum099.translatedRoot
  t1 := Elkies28.K28Q012.datum100.translatedRoot
  t2 := Elkies28.K28Q012.datum101.translatedRoot
  exponent := Elkies28.K28Q012.datum099.exponent
  root0 := Elkies28.K28Q012.datum099.root
  root1 := Elkies28.K28Q012.datum100.root
  root2 := Elkies28.K28Q012.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22316, by decide⟩ ⟨22317, by decide⟩ ⟨22318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137380) = [(22316, 2), (22317, 2), (22318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum099 (mem111 Elkies28.K28Q012.datum099 hm0) ⟨22316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum100 (mem111 Elkies28.K28Q012.datum100 hm1) ⟨22317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum101 (mem111 Elkies28.K28Q012.datum101 hm2) ⟨22318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137380

namespace Row137381
local instance : Fact (Nat.Prime 253553) := ⟨Elkies28.K28Q012.datum103.prime⟩
noncomputable def split : SplitData 253553 where
  t0 := Elkies28.K28Q012.datum103.translatedRoot
  t1 := Elkies28.K28Q012.datum104.translatedRoot
  t2 := Elkies28.K28Q012.datum105.translatedRoot
  exponent := Elkies28.K28Q012.datum103.exponent
  root0 := Elkies28.K28Q012.datum103.root
  root1 := Elkies28.K28Q012.datum104.root
  root2 := Elkies28.K28Q012.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22320, by decide⟩ ⟨22321, by decide⟩ ⟨22322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137381) = [(22320, 2), (22321, 2), (22322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum103 (mem111 Elkies28.K28Q012.datum103 hm0) ⟨22320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum104 (mem111 Elkies28.K28Q012.datum104 hm1) ⟨22321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum105 (mem111 Elkies28.K28Q012.datum105 hm2) ⟨22322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137381

namespace Row137382
local instance : Fact (Nat.Prime 253609) := ⟨Elkies28.K28Q012.datum108.prime⟩
noncomputable def split : SplitData 253609 where
  t0 := Elkies28.K28Q012.datum108.translatedRoot
  t1 := Elkies28.K28Q012.datum109.translatedRoot
  t2 := Elkies28.K28Q012.datum110.translatedRoot
  exponent := Elkies28.K28Q012.datum108.exponent
  root0 := Elkies28.K28Q012.datum108.root
  root1 := Elkies28.K28Q012.datum109.root
  root2 := Elkies28.K28Q012.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22325, by decide⟩ ⟨22326, by decide⟩ ⟨22327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137382) = [(22325, 2), (22326, 2), (22327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum108 (mem111 Elkies28.K28Q012.datum108 hm0) ⟨22325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum109 (mem111 Elkies28.K28Q012.datum109 hm1) ⟨22326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum110 (mem111 Elkies28.K28Q012.datum110 hm2) ⟨22327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137382

namespace Row137383
local instance : Fact (Nat.Prime 253633) := ⟨Elkies28.K28Q012.datum112.prime⟩
noncomputable def split : SplitData 253633 where
  t0 := Elkies28.K28Q012.datum112.translatedRoot
  t1 := Elkies28.K28Q012.datum113.translatedRoot
  t2 := Elkies28.K28Q012.datum114.translatedRoot
  exponent := Elkies28.K28Q012.datum112.exponent
  root0 := Elkies28.K28Q012.datum112.root
  root1 := Elkies28.K28Q012.datum113.root
  root2 := Elkies28.K28Q012.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22329, by decide⟩ ⟨22330, by decide⟩ ⟨22331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137383) = [(22329, 2), (22330, 2), (22331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum112 (mem111 Elkies28.K28Q012.datum112 hm0) ⟨22329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum113 (mem111 Elkies28.K28Q012.datum113 hm1) ⟨22330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum114 (mem111 Elkies28.K28Q012.datum114 hm2) ⟨22331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137383

namespace Row137384
local instance : Fact (Nat.Prime 253681) := ⟨Elkies28.K28Q012.datum117.prime⟩
noncomputable def split : SplitData 253681 where
  t0 := Elkies28.K28Q012.datum117.translatedRoot
  t1 := Elkies28.K28Q012.datum118.translatedRoot
  t2 := Elkies28.K28Q012.datum119.translatedRoot
  exponent := Elkies28.K28Q012.datum117.exponent
  root0 := Elkies28.K28Q012.datum117.root
  root1 := Elkies28.K28Q012.datum118.root
  root2 := Elkies28.K28Q012.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22334, by decide⟩ ⟨22335, by decide⟩ ⟨22336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137384) = [(22334, 2), (22335, 2), (22336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum117 (mem111 Elkies28.K28Q012.datum117 hm0) ⟨22334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum118 (mem111 Elkies28.K28Q012.datum118 hm1) ⟨22335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum119 (mem111 Elkies28.K28Q012.datum119 hm2) ⟨22336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137384

namespace Row137385
local instance : Fact (Nat.Prime 253853) := ⟨Elkies28.K28Q012.datum131.prime⟩
noncomputable def split : SplitData 253853 where
  t0 := Elkies28.K28Q012.datum131.translatedRoot
  t1 := Elkies28.K28Q012.datum132.translatedRoot
  t2 := Elkies28.K28Q012.datum133.translatedRoot
  exponent := Elkies28.K28Q012.datum131.exponent
  root0 := Elkies28.K28Q012.datum131.root
  root1 := Elkies28.K28Q012.datum132.root
  root2 := Elkies28.K28Q012.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22348, by decide⟩ ⟨22349, by decide⟩ ⟨22350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137385) = [(22348, 2), (22349, 2), (22350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum131 (mem111 Elkies28.K28Q012.datum131 hm0) ⟨22348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum132 (mem111 Elkies28.K28Q012.datum132 hm1) ⟨22349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum133 (mem111 Elkies28.K28Q012.datum133 hm2) ⟨22350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137385

namespace Row137386
local instance : Fact (Nat.Prime 253909) := ⟨Elkies28.K28Q012.datum138.prime⟩
noncomputable def split : SplitData 253909 where
  t0 := Elkies28.K28Q012.datum138.translatedRoot
  t1 := Elkies28.K28Q012.datum139.translatedRoot
  t2 := Elkies28.K28Q012.datum140.translatedRoot
  exponent := Elkies28.K28Q012.datum138.exponent
  root0 := Elkies28.K28Q012.datum138.root
  root1 := Elkies28.K28Q012.datum139.root
  root2 := Elkies28.K28Q012.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22355, by decide⟩ ⟨22356, by decide⟩ ⟨22357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137386) = [(22355, 2), (22356, 2), (22357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum138 (mem111 Elkies28.K28Q012.datum138 hm0) ⟨22355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum139 (mem111 Elkies28.K28Q012.datum139 hm1) ⟨22356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum140 (mem111 Elkies28.K28Q012.datum140 hm2) ⟨22357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137386

namespace Row137387
local instance : Fact (Nat.Prime 253949) := ⟨Elkies28.K28Q012.datum141.prime⟩
noncomputable def split : SplitData 253949 where
  t0 := Elkies28.K28Q012.datum141.translatedRoot
  t1 := Elkies28.K28Q012.datum142.translatedRoot
  t2 := Elkies28.K28Q012.datum143.translatedRoot
  exponent := Elkies28.K28Q012.datum141.exponent
  root0 := Elkies28.K28Q012.datum141.root
  root1 := Elkies28.K28Q012.datum142.root
  root2 := Elkies28.K28Q012.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22358, by decide⟩ ⟨22359, by decide⟩ ⟨22360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137387) = [(22358, 2), (22359, 2), (22360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum141 (mem111 Elkies28.K28Q012.datum141 hm0) ⟨22358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum142 (mem111 Elkies28.K28Q012.datum142 hm1) ⟨22359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum143 (mem111 Elkies28.K28Q012.datum143 hm2) ⟨22360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137387

namespace Row137388
local instance : Fact (Nat.Prime 254281) := ⟨Elkies28.K28Q012.datum160.prime⟩
noncomputable def split : SplitData 254281 where
  t0 := Elkies28.K28Q012.datum160.translatedRoot
  t1 := Elkies28.K28Q012.datum161.translatedRoot
  t2 := Elkies28.K28Q012.datum162.translatedRoot
  exponent := Elkies28.K28Q012.datum160.exponent
  root0 := Elkies28.K28Q012.datum160.root
  root1 := Elkies28.K28Q012.datum161.root
  root2 := Elkies28.K28Q012.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22377, by decide⟩ ⟨22378, by decide⟩ ⟨22379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137388) = [(22377, 2), (22378, 2), (22379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum160 (mem111 Elkies28.K28Q012.datum160 hm0) ⟨22377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum161 (mem111 Elkies28.K28Q012.datum161 hm1) ⟨22378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum162 (mem111 Elkies28.K28Q012.datum162 hm2) ⟨22379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137388

namespace Row137389
local instance : Fact (Nat.Prime 254413) := ⟨Elkies28.K28Q012.datum170.prime⟩
noncomputable def split : SplitData 254413 where
  t0 := Elkies28.K28Q012.datum170.translatedRoot
  t1 := Elkies28.K28Q012.datum171.translatedRoot
  t2 := Elkies28.K28Q012.datum172.translatedRoot
  exponent := Elkies28.K28Q012.datum170.exponent
  root0 := Elkies28.K28Q012.datum170.root
  root1 := Elkies28.K28Q012.datum171.root
  root2 := Elkies28.K28Q012.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22387, by decide⟩ ⟨22388, by decide⟩ ⟨22389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137389) = [(22387, 2), (22388, 2), (22389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum170 (mem111 Elkies28.K28Q012.datum170 hm0) ⟨22387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum171 (mem111 Elkies28.K28Q012.datum171 hm1) ⟨22388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum172 (mem111 Elkies28.K28Q012.datum172 hm2) ⟨22389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137389

namespace Row137390
local instance : Fact (Nat.Prime 254437) := ⟨Elkies28.K28Q012.datum173.prime⟩
noncomputable def split : SplitData 254437 where
  t0 := Elkies28.K28Q012.datum173.translatedRoot
  t1 := Elkies28.K28Q012.datum174.translatedRoot
  t2 := Elkies28.K28Q012.datum175.translatedRoot
  exponent := Elkies28.K28Q012.datum173.exponent
  root0 := Elkies28.K28Q012.datum173.root
  root1 := Elkies28.K28Q012.datum174.root
  root2 := Elkies28.K28Q012.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22390, by decide⟩ ⟨22391, by decide⟩ ⟨22392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137390) = [(22390, 2), (22391, 2), (22392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum173 (mem111 Elkies28.K28Q012.datum173 hm0) ⟨22390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum174 (mem111 Elkies28.K28Q012.datum174 hm1) ⟨22391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum175 (mem111 Elkies28.K28Q012.datum175 hm2) ⟨22392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137390

namespace Row137391
local instance : Fact (Nat.Prime 254593) := ⟨Elkies28.K28Q012.datum181.prime⟩
noncomputable def split : SplitData 254593 where
  t0 := Elkies28.K28Q012.datum181.translatedRoot
  t1 := Elkies28.K28Q012.datum182.translatedRoot
  t2 := Elkies28.K28Q012.datum183.translatedRoot
  exponent := Elkies28.K28Q012.datum181.exponent
  root0 := Elkies28.K28Q012.datum181.root
  root1 := Elkies28.K28Q012.datum182.root
  root2 := Elkies28.K28Q012.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22398, by decide⟩ ⟨22399, by decide⟩ ⟨22400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137391) = [(22398, 2), (22399, 2), (22400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ Elkies28.K28C111.rawData := by simp [Elkies28.K28C111.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum181 (mem111 Elkies28.K28Q012.datum181 hm0) ⟨22398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum182 (mem111 Elkies28.K28Q012.datum182 hm1) ⟨22399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum183 (mem112 Elkies28.K28Q012.datum183 hm2) ⟨22400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137391

namespace Row137392
local instance : Fact (Nat.Prime 254627) := ⟨Elkies28.K28Q012.datum185.prime⟩
noncomputable def split : SplitData 254627 where
  t0 := Elkies28.K28Q012.datum185.translatedRoot
  t1 := Elkies28.K28Q012.datum186.translatedRoot
  t2 := Elkies28.K28Q012.datum187.translatedRoot
  exponent := Elkies28.K28Q012.datum185.exponent
  root0 := Elkies28.K28Q012.datum185.root
  root1 := Elkies28.K28Q012.datum186.root
  root2 := Elkies28.K28Q012.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22402, by decide⟩ ⟨22403, by decide⟩ ⟨22404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137392) = [(22402, 2), (22403, 2), (22404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum185 (mem112 Elkies28.K28Q012.datum185 hm0) ⟨22402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum186 (mem112 Elkies28.K28Q012.datum186 hm1) ⟨22403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum187 (mem112 Elkies28.K28Q012.datum187 hm2) ⟨22404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137392

namespace Row137393
local instance : Fact (Nat.Prime 254729) := ⟨Elkies28.K28Q012.datum190.prime⟩
noncomputable def split : SplitData 254729 where
  t0 := Elkies28.K28Q012.datum190.translatedRoot
  t1 := Elkies28.K28Q012.datum191.translatedRoot
  t2 := Elkies28.K28Q012.datum192.translatedRoot
  exponent := Elkies28.K28Q012.datum190.exponent
  root0 := Elkies28.K28Q012.datum190.root
  root1 := Elkies28.K28Q012.datum191.root
  root2 := Elkies28.K28Q012.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22407, by decide⟩ ⟨22408, by decide⟩ ⟨22409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137393) = [(22407, 2), (22408, 2), (22409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum190 (mem112 Elkies28.K28Q012.datum190 hm0) ⟨22407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum191 (mem112 Elkies28.K28Q012.datum191 hm1) ⟨22408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum192 (mem112 Elkies28.K28Q012.datum192 hm2) ⟨22409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137393

namespace Row137394
local instance : Fact (Nat.Prime 254869) := ⟨Elkies28.K28Q012.datum198.prime⟩
noncomputable def split : SplitData 254869 where
  t0 := Elkies28.K28Q012.datum198.translatedRoot
  t1 := Elkies28.K28Q012.datum199.translatedRoot
  t2 := Elkies28.K28Q012.datum200.translatedRoot
  exponent := Elkies28.K28Q012.datum198.exponent
  root0 := Elkies28.K28Q012.datum198.root
  root1 := Elkies28.K28Q012.datum199.root
  root2 := Elkies28.K28Q012.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22415, by decide⟩ ⟨22416, by decide⟩ ⟨22417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137394) = [(22415, 2), (22416, 2), (22417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum198 (mem112 Elkies28.K28Q012.datum198 hm0) ⟨22415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum199 (mem112 Elkies28.K28Q012.datum199 hm1) ⟨22416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum200 (mem112 Elkies28.K28Q012.datum200 hm2) ⟨22417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137394

namespace Row137395
local instance : Fact (Nat.Prime 254879) := ⟨Elkies28.K28Q012.datum202.prime⟩
noncomputable def split : SplitData 254879 where
  t0 := Elkies28.K28Q012.datum202.translatedRoot
  t1 := Elkies28.K28Q012.datum203.translatedRoot
  t2 := Elkies28.K28Q012.datum204.translatedRoot
  exponent := Elkies28.K28Q012.datum202.exponent
  root0 := Elkies28.K28Q012.datum202.root
  root1 := Elkies28.K28Q012.datum203.root
  root2 := Elkies28.K28Q012.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22419, by decide⟩ ⟨22420, by decide⟩ ⟨22421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137395) = [(22419, 2), (22420, 2), (22421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum202 (mem112 Elkies28.K28Q012.datum202 hm0) ⟨22419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum203 (mem112 Elkies28.K28Q012.datum203 hm1) ⟨22420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum204 (mem112 Elkies28.K28Q012.datum204 hm2) ⟨22421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137395

namespace Row137396
local instance : Fact (Nat.Prime 254899) := ⟨Elkies28.K28Q012.datum206.prime⟩
noncomputable def split : SplitData 254899 where
  t0 := Elkies28.K28Q012.datum206.translatedRoot
  t1 := Elkies28.K28Q012.datum207.translatedRoot
  t2 := Elkies28.K28Q012.datum208.translatedRoot
  exponent := Elkies28.K28Q012.datum206.exponent
  root0 := Elkies28.K28Q012.datum206.root
  root1 := Elkies28.K28Q012.datum207.root
  root2 := Elkies28.K28Q012.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22423, by decide⟩ ⟨22424, by decide⟩ ⟨22425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137396) = [(22423, 2), (22424, 2), (22425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum206 (mem112 Elkies28.K28Q012.datum206 hm0) ⟨22423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum207 (mem112 Elkies28.K28Q012.datum207 hm1) ⟨22424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum208 (mem112 Elkies28.K28Q012.datum208 hm2) ⟨22425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137396

namespace Row137397
local instance : Fact (Nat.Prime 254929) := ⟨Elkies28.K28Q012.datum210.prime⟩
noncomputable def split : SplitData 254929 where
  t0 := Elkies28.K28Q012.datum210.translatedRoot
  t1 := Elkies28.K28Q012.datum211.translatedRoot
  t2 := Elkies28.K28Q012.datum212.translatedRoot
  exponent := Elkies28.K28Q012.datum210.exponent
  root0 := Elkies28.K28Q012.datum210.root
  root1 := Elkies28.K28Q012.datum211.root
  root2 := Elkies28.K28Q012.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22427, by decide⟩ ⟨22428, by decide⟩ ⟨22429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137397) = [(22427, 2), (22428, 2), (22429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum210 (mem112 Elkies28.K28Q012.datum210 hm0) ⟨22427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum211 (mem112 Elkies28.K28Q012.datum211 hm1) ⟨22428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum212 (mem112 Elkies28.K28Q012.datum212 hm2) ⟨22429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137397

namespace Row137398
local instance : Fact (Nat.Prime 254941) := ⟨Elkies28.K28Q012.datum213.prime⟩
noncomputable def split : SplitData 254941 where
  t0 := Elkies28.K28Q012.datum213.translatedRoot
  t1 := Elkies28.K28Q012.datum214.translatedRoot
  t2 := Elkies28.K28Q012.datum215.translatedRoot
  exponent := Elkies28.K28Q012.datum213.exponent
  root0 := Elkies28.K28Q012.datum213.root
  root1 := Elkies28.K28Q012.datum214.root
  root2 := Elkies28.K28Q012.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22430, by decide⟩ ⟨22431, by decide⟩ ⟨22432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137398) = [(22430, 2), (22431, 2), (22432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum213 (mem112 Elkies28.K28Q012.datum213 hm0) ⟨22430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum214 (mem112 Elkies28.K28Q012.datum214 hm1) ⟨22431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum215 (mem112 Elkies28.K28Q012.datum215 hm2) ⟨22432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137398

namespace Row137399
local instance : Fact (Nat.Prime 254963) := ⟨Elkies28.K28Q012.datum217.prime⟩
noncomputable def split : SplitData 254963 where
  t0 := Elkies28.K28Q012.datum217.translatedRoot
  t1 := Elkies28.K28Q012.datum218.translatedRoot
  t2 := Elkies28.K28Q012.datum219.translatedRoot
  exponent := Elkies28.K28Q012.datum217.exponent
  root0 := Elkies28.K28Q012.datum217.root
  root1 := Elkies28.K28Q012.datum218.root
  root2 := Elkies28.K28Q012.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22434, by decide⟩ ⟨22435, by decide⟩ ⟨22436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137399) = [(22434, 2), (22435, 2), (22436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum217 (mem112 Elkies28.K28Q012.datum217 hm0) ⟨22434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum218 (mem112 Elkies28.K28Q012.datum218 hm1) ⟨22435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum219 (mem112 Elkies28.K28Q012.datum219 hm2) ⟨22436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137399

namespace Row137400
local instance : Fact (Nat.Prime 255023) := ⟨Elkies28.K28Q012.datum224.prime⟩
noncomputable def split : SplitData 255023 where
  t0 := Elkies28.K28Q012.datum224.translatedRoot
  t1 := Elkies28.K28Q012.datum225.translatedRoot
  t2 := Elkies28.K28Q012.datum226.translatedRoot
  exponent := Elkies28.K28Q012.datum224.exponent
  root0 := Elkies28.K28Q012.datum224.root
  root1 := Elkies28.K28Q012.datum225.root
  root2 := Elkies28.K28Q012.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22441, by decide⟩ ⟨22442, by decide⟩ ⟨22443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137400) = [(22441, 2), (22442, 2), (22443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum224 (mem112 Elkies28.K28Q012.datum224 hm0) ⟨22441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum225 (mem112 Elkies28.K28Q012.datum225 hm1) ⟨22442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum226 (mem112 Elkies28.K28Q012.datum226 hm2) ⟨22443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137400

namespace Row137401
local instance : Fact (Nat.Prime 255083) := ⟨Elkies28.K28Q012.datum231.prime⟩
noncomputable def split : SplitData 255083 where
  t0 := Elkies28.K28Q012.datum231.translatedRoot
  t1 := Elkies28.K28Q012.datum232.translatedRoot
  t2 := Elkies28.K28Q012.datum233.translatedRoot
  exponent := Elkies28.K28Q012.datum231.exponent
  root0 := Elkies28.K28Q012.datum231.root
  root1 := Elkies28.K28Q012.datum232.root
  root2 := Elkies28.K28Q012.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22448, by decide⟩ ⟨22449, by decide⟩ ⟨22450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137401) = [(22448, 2), (22449, 2), (22450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum231 (mem112 Elkies28.K28Q012.datum231 hm0) ⟨22448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum232 (mem112 Elkies28.K28Q012.datum232 hm1) ⟨22449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum233 (mem112 Elkies28.K28Q012.datum233 hm2) ⟨22450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137401

namespace Row137402
local instance : Fact (Nat.Prime 255121) := ⟨Elkies28.K28Q012.datum236.prime⟩
noncomputable def split : SplitData 255121 where
  t0 := Elkies28.K28Q012.datum236.translatedRoot
  t1 := Elkies28.K28Q012.datum237.translatedRoot
  t2 := Elkies28.K28Q012.datum238.translatedRoot
  exponent := Elkies28.K28Q012.datum236.exponent
  root0 := Elkies28.K28Q012.datum236.root
  root1 := Elkies28.K28Q012.datum237.root
  root2 := Elkies28.K28Q012.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22453, by decide⟩ ⟨22454, by decide⟩ ⟨22455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137402) = [(22453, 2), (22454, 2), (22455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum236 (mem112 Elkies28.K28Q012.datum236 hm0) ⟨22453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum237 (mem112 Elkies28.K28Q012.datum237 hm1) ⟨22454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum238 (mem112 Elkies28.K28Q012.datum238 hm2) ⟨22455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137402

namespace Row137403
local instance : Fact (Nat.Prime 255191) := ⟨Elkies28.K28Q012.datum243.prime⟩
noncomputable def split : SplitData 255191 where
  t0 := Elkies28.K28Q012.datum243.translatedRoot
  t1 := Elkies28.K28Q012.datum244.translatedRoot
  t2 := Elkies28.K28Q012.datum245.translatedRoot
  exponent := Elkies28.K28Q012.datum243.exponent
  root0 := Elkies28.K28Q012.datum243.root
  root1 := Elkies28.K28Q012.datum244.root
  root2 := Elkies28.K28Q012.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22460, by decide⟩ ⟨22461, by decide⟩ ⟨22462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137403) = [(22460, 2), (22461, 2), (22462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum243 (mem112 Elkies28.K28Q012.datum243 hm0) ⟨22460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum244 (mem112 Elkies28.K28Q012.datum244 hm1) ⟨22461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum245 (mem112 Elkies28.K28Q012.datum245 hm2) ⟨22462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137403

namespace Row137404
local instance : Fact (Nat.Prime 255239) := ⟨Elkies28.K28Q012.datum250.prime⟩
noncomputable def split : SplitData 255239 where
  t0 := Elkies28.K28Q012.datum250.translatedRoot
  t1 := Elkies28.K28Q012.datum251.translatedRoot
  t2 := Elkies28.K28Q012.datum252.translatedRoot
  exponent := Elkies28.K28Q012.datum250.exponent
  root0 := Elkies28.K28Q012.datum250.root
  root1 := Elkies28.K28Q012.datum251.root
  root2 := Elkies28.K28Q012.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22467, by decide⟩ ⟨22468, by decide⟩ ⟨22469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137404) = [(22467, 2), (22468, 2), (22469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum250 (mem112 Elkies28.K28Q012.datum250 hm0) ⟨22467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum251 (mem112 Elkies28.K28Q012.datum251 hm1) ⟨22468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum252 (mem112 Elkies28.K28Q012.datum252 hm2) ⟨22469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137404

namespace Row137405
local instance : Fact (Nat.Prime 255247) := ⟨Elkies28.K28Q012.datum253.prime⟩
noncomputable def split : SplitData 255247 where
  t0 := Elkies28.K28Q012.datum253.translatedRoot
  t1 := Elkies28.K28Q012.datum254.translatedRoot
  t2 := Elkies28.K28Q012.datum255.translatedRoot
  exponent := Elkies28.K28Q012.datum253.exponent
  root0 := Elkies28.K28Q012.datum253.root
  root1 := Elkies28.K28Q012.datum254.root
  root2 := Elkies28.K28Q012.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22470, by decide⟩ ⟨22471, by decide⟩ ⟨22472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137405) = [(22470, 2), (22471, 2), (22472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum253 (mem112 Elkies28.K28Q012.datum253 hm0) ⟨22470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum254 (mem112 Elkies28.K28Q012.datum254 hm1) ⟨22471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum255 (mem112 Elkies28.K28Q012.datum255 hm2) ⟨22472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137405

namespace Row137406
local instance : Fact (Nat.Prime 255313) := ⟨Elkies28.K28Q012.datum257.prime⟩
noncomputable def split : SplitData 255313 where
  t0 := Elkies28.K28Q012.datum257.translatedRoot
  t1 := Elkies28.K28Q012.datum258.translatedRoot
  t2 := Elkies28.K28Q012.datum259.translatedRoot
  exponent := Elkies28.K28Q012.datum257.exponent
  root0 := Elkies28.K28Q012.datum257.root
  root1 := Elkies28.K28Q012.datum258.root
  root2 := Elkies28.K28Q012.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22474, by decide⟩ ⟨22475, by decide⟩ ⟨22476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137406) = [(22474, 2), (22475, 2), (22476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum257 (mem112 Elkies28.K28Q012.datum257 hm0) ⟨22474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum258 (mem112 Elkies28.K28Q012.datum258 hm1) ⟨22475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum259 (mem112 Elkies28.K28Q012.datum259 hm2) ⟨22476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137406

namespace Row137407
local instance : Fact (Nat.Prime 255329) := ⟨Elkies28.K28Q012.datum260.prime⟩
noncomputable def split : SplitData 255329 where
  t0 := Elkies28.K28Q012.datum260.translatedRoot
  t1 := Elkies28.K28Q012.datum261.translatedRoot
  t2 := Elkies28.K28Q012.datum262.translatedRoot
  exponent := Elkies28.K28Q012.datum260.exponent
  root0 := Elkies28.K28Q012.datum260.root
  root1 := Elkies28.K28Q012.datum261.root
  root2 := Elkies28.K28Q012.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22477, by decide⟩ ⟨22478, by decide⟩ ⟨22479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137407) = [(22477, 2), (22478, 2), (22479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum260 (mem112 Elkies28.K28Q012.datum260 hm0) ⟨22477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum261 (mem112 Elkies28.K28Q012.datum261 hm1) ⟨22478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum262 (mem112 Elkies28.K28Q012.datum262 hm2) ⟨22479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137407

namespace Row137408
local instance : Fact (Nat.Prime 255443) := ⟨Elkies28.K28Q012.datum266.prime⟩
noncomputable def split : SplitData 255443 where
  t0 := Elkies28.K28Q012.datum266.translatedRoot
  t1 := Elkies28.K28Q012.datum267.translatedRoot
  t2 := Elkies28.K28Q012.datum268.translatedRoot
  exponent := Elkies28.K28Q012.datum266.exponent
  root0 := Elkies28.K28Q012.datum266.root
  root1 := Elkies28.K28Q012.datum267.root
  root2 := Elkies28.K28Q012.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22483, by decide⟩ ⟨22484, by decide⟩ ⟨22485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137408) = [(22483, 2), (22484, 2), (22485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum266 (mem112 Elkies28.K28Q012.datum266 hm0) ⟨22483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum267 (mem112 Elkies28.K28Q012.datum267 hm1) ⟨22484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum268 (mem112 Elkies28.K28Q012.datum268 hm2) ⟨22485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137408

namespace Row137409
local instance : Fact (Nat.Prime 255499) := ⟨Elkies28.K28Q012.datum273.prime⟩
noncomputable def split : SplitData 255499 where
  t0 := Elkies28.K28Q012.datum273.translatedRoot
  t1 := Elkies28.K28Q012.datum274.translatedRoot
  t2 := Elkies28.K28Q012.datum275.translatedRoot
  exponent := Elkies28.K28Q012.datum273.exponent
  root0 := Elkies28.K28Q012.datum273.root
  root1 := Elkies28.K28Q012.datum274.root
  root2 := Elkies28.K28Q012.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22490, by decide⟩ ⟨22491, by decide⟩ ⟨22492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137409) = [(22490, 2), (22491, 2), (22492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum273 (mem112 Elkies28.K28Q012.datum273 hm0) ⟨22490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum274 (mem112 Elkies28.K28Q012.datum274 hm1) ⟨22491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum275 (mem112 Elkies28.K28Q012.datum275 hm2) ⟨22492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137409

namespace Row137410
local instance : Fact (Nat.Prime 255503) := ⟨Elkies28.K28Q012.datum276.prime⟩
noncomputable def split : SplitData 255503 where
  t0 := Elkies28.K28Q012.datum276.translatedRoot
  t1 := Elkies28.K28Q012.datum277.translatedRoot
  t2 := Elkies28.K28Q012.datum278.translatedRoot
  exponent := Elkies28.K28Q012.datum276.exponent
  root0 := Elkies28.K28Q012.datum276.root
  root1 := Elkies28.K28Q012.datum277.root
  root2 := Elkies28.K28Q012.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22493, by decide⟩ ⟨22494, by decide⟩ ⟨22495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137410) = [(22493, 2), (22494, 2), (22495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum276 (mem112 Elkies28.K28Q012.datum276 hm0) ⟨22493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum277 (mem112 Elkies28.K28Q012.datum277 hm1) ⟨22494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum278 (mem112 Elkies28.K28Q012.datum278 hm2) ⟨22495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137410

namespace Row137411
local instance : Fact (Nat.Prime 255637) := ⟨Elkies28.K28Q012.datum282.prime⟩
noncomputable def split : SplitData 255637 where
  t0 := Elkies28.K28Q012.datum282.translatedRoot
  t1 := Elkies28.K28Q012.datum283.translatedRoot
  t2 := Elkies28.K28Q012.datum284.translatedRoot
  exponent := Elkies28.K28Q012.datum282.exponent
  root0 := Elkies28.K28Q012.datum282.root
  root1 := Elkies28.K28Q012.datum283.root
  root2 := Elkies28.K28Q012.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22499, by decide⟩ ⟨22500, by decide⟩ ⟨22501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137411) = [(22499, 2), (22500, 2), (22501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum282 (mem112 Elkies28.K28Q012.datum282 hm0) ⟨22499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum283 (mem112 Elkies28.K28Q012.datum283 hm1) ⟨22500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum284 (mem112 Elkies28.K28Q012.datum284 hm2) ⟨22501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137411

namespace Row137412
local instance : Fact (Nat.Prime 255653) := ⟨Elkies28.K28Q012.datum286.prime⟩
noncomputable def split : SplitData 255653 where
  t0 := Elkies28.K28Q012.datum286.translatedRoot
  t1 := Elkies28.K28Q012.datum287.translatedRoot
  t2 := Elkies28.K28Q012.datum288.translatedRoot
  exponent := Elkies28.K28Q012.datum286.exponent
  root0 := Elkies28.K28Q012.datum286.root
  root1 := Elkies28.K28Q012.datum287.root
  root2 := Elkies28.K28Q012.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22503, by decide⟩ ⟨22504, by decide⟩ ⟨22505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137412) = [(22503, 2), (22504, 2), (22505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum286 (mem112 Elkies28.K28Q012.datum286 hm0) ⟨22503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum287 (mem112 Elkies28.K28Q012.datum287 hm1) ⟨22504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum288 (mem112 Elkies28.K28Q012.datum288 hm2) ⟨22505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137412

namespace Row137413
local instance : Fact (Nat.Prime 255667) := ⟨Elkies28.K28Q012.datum289.prime⟩
noncomputable def split : SplitData 255667 where
  t0 := Elkies28.K28Q012.datum289.translatedRoot
  t1 := Elkies28.K28Q012.datum290.translatedRoot
  t2 := Elkies28.K28Q012.datum291.translatedRoot
  exponent := Elkies28.K28Q012.datum289.exponent
  root0 := Elkies28.K28Q012.datum289.root
  root1 := Elkies28.K28Q012.datum290.root
  root2 := Elkies28.K28Q012.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22506, by decide⟩ ⟨22507, by decide⟩ ⟨22508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137413) = [(22506, 2), (22507, 2), (22508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum289 (mem112 Elkies28.K28Q012.datum289 hm0) ⟨22506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum290 (mem112 Elkies28.K28Q012.datum290 hm1) ⟨22507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum291 (mem112 Elkies28.K28Q012.datum291 hm2) ⟨22508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137413

namespace Row137414
local instance : Fact (Nat.Prime 255763) := ⟨Elkies28.K28Q012.datum295.prime⟩
noncomputable def split : SplitData 255763 where
  t0 := Elkies28.K28Q012.datum295.translatedRoot
  t1 := Elkies28.K28Q012.datum296.translatedRoot
  t2 := Elkies28.K28Q012.datum297.translatedRoot
  exponent := Elkies28.K28Q012.datum295.exponent
  root0 := Elkies28.K28Q012.datum295.root
  root1 := Elkies28.K28Q012.datum296.root
  root2 := Elkies28.K28Q012.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22512, by decide⟩ ⟨22513, by decide⟩ ⟨22514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137414) = [(22512, 2), (22513, 2), (22514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum295 (mem112 Elkies28.K28Q012.datum295 hm0) ⟨22512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum296 (mem112 Elkies28.K28Q012.datum296 hm1) ⟨22513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum297 (mem112 Elkies28.K28Q012.datum297 hm2) ⟨22514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137414

namespace Row137415
local instance : Fact (Nat.Prime 255767) := ⟨Elkies28.K28Q012.datum298.prime⟩
noncomputable def split : SplitData 255767 where
  t0 := Elkies28.K28Q012.datum298.translatedRoot
  t1 := Elkies28.K28Q012.datum299.translatedRoot
  t2 := Elkies28.K28Q012.datum300.translatedRoot
  exponent := Elkies28.K28Q012.datum298.exponent
  root0 := Elkies28.K28Q012.datum298.root
  root1 := Elkies28.K28Q012.datum299.root
  root2 := Elkies28.K28Q012.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22515, by decide⟩ ⟨22516, by decide⟩ ⟨22517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137415) = [(22515, 2), (22516, 2), (22517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum298 (mem112 Elkies28.K28Q012.datum298 hm0) ⟨22515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum299 (mem112 Elkies28.K28Q012.datum299 hm1) ⟨22516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum300 (mem112 Elkies28.K28Q012.datum300 hm2) ⟨22517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137415

namespace Row137416
local instance : Fact (Nat.Prime 255851) := ⟨Elkies28.K28Q012.datum303.prime⟩
noncomputable def split : SplitData 255851 where
  t0 := Elkies28.K28Q012.datum303.translatedRoot
  t1 := Elkies28.K28Q012.datum304.translatedRoot
  t2 := Elkies28.K28Q012.datum305.translatedRoot
  exponent := Elkies28.K28Q012.datum303.exponent
  root0 := Elkies28.K28Q012.datum303.root
  root1 := Elkies28.K28Q012.datum304.root
  root2 := Elkies28.K28Q012.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22520, by decide⟩ ⟨22521, by decide⟩ ⟨22522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137416) = [(22520, 2), (22521, 2), (22522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum303 (mem112 Elkies28.K28Q012.datum303 hm0) ⟨22520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum304 (mem112 Elkies28.K28Q012.datum304 hm1) ⟨22521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum305 (mem112 Elkies28.K28Q012.datum305 hm2) ⟨22522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137416

namespace Row137417
local instance : Fact (Nat.Prime 255859) := ⟨Elkies28.K28Q012.datum306.prime⟩
noncomputable def split : SplitData 255859 where
  t0 := Elkies28.K28Q012.datum306.translatedRoot
  t1 := Elkies28.K28Q012.datum307.translatedRoot
  t2 := Elkies28.K28Q012.datum308.translatedRoot
  exponent := Elkies28.K28Q012.datum306.exponent
  root0 := Elkies28.K28Q012.datum306.root
  root1 := Elkies28.K28Q012.datum307.root
  root2 := Elkies28.K28Q012.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22523, by decide⟩ ⟨22524, by decide⟩ ⟨22525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137417) = [(22523, 2), (22524, 2), (22525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum306 (mem112 Elkies28.K28Q012.datum306 hm0) ⟨22523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum307 (mem112 Elkies28.K28Q012.datum307 hm1) ⟨22524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum308 (mem112 Elkies28.K28Q012.datum308 hm2) ⟨22525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137417

namespace Row137418
local instance : Fact (Nat.Prime 255877) := ⟨Elkies28.K28Q012.datum310.prime⟩
noncomputable def split : SplitData 255877 where
  t0 := Elkies28.K28Q012.datum310.translatedRoot
  t1 := Elkies28.K28Q012.datum311.translatedRoot
  t2 := Elkies28.K28Q012.datum312.translatedRoot
  exponent := Elkies28.K28Q012.datum310.exponent
  root0 := Elkies28.K28Q012.datum310.root
  root1 := Elkies28.K28Q012.datum311.root
  root2 := Elkies28.K28Q012.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22527, by decide⟩ ⟨22528, by decide⟩ ⟨22529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137418) = [(22527, 2), (22528, 2), (22529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum310 (mem112 Elkies28.K28Q012.datum310 hm0) ⟨22527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum311 (mem112 Elkies28.K28Q012.datum311 hm1) ⟨22528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum312 (mem112 Elkies28.K28Q012.datum312 hm2) ⟨22529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137418

namespace Row137419
local instance : Fact (Nat.Prime 255923) := ⟨Elkies28.K28Q012.datum316.prime⟩
noncomputable def split : SplitData 255923 where
  t0 := Elkies28.K28Q012.datum316.translatedRoot
  t1 := Elkies28.K28Q012.datum317.translatedRoot
  t2 := Elkies28.K28Q012.datum318.translatedRoot
  exponent := Elkies28.K28Q012.datum316.exponent
  root0 := Elkies28.K28Q012.datum316.root
  root1 := Elkies28.K28Q012.datum317.root
  root2 := Elkies28.K28Q012.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22533, by decide⟩ ⟨22534, by decide⟩ ⟨22535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137419) = [(22533, 2), (22534, 2), (22535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum316 (mem112 Elkies28.K28Q012.datum316 hm0) ⟨22533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum317 (mem112 Elkies28.K28Q012.datum317 hm1) ⟨22534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum318 (mem112 Elkies28.K28Q012.datum318 hm2) ⟨22535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137419

namespace Row137420
local instance : Fact (Nat.Prime 255947) := ⟨Elkies28.K28Q012.datum319.prime⟩
noncomputable def split : SplitData 255947 where
  t0 := Elkies28.K28Q012.datum319.translatedRoot
  t1 := Elkies28.K28Q012.datum320.translatedRoot
  t2 := Elkies28.K28Q012.datum321.translatedRoot
  exponent := Elkies28.K28Q012.datum319.exponent
  root0 := Elkies28.K28Q012.datum319.root
  root1 := Elkies28.K28Q012.datum320.root
  root2 := Elkies28.K28Q012.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22536, by decide⟩ ⟨22537, by decide⟩ ⟨22538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137420) = [(22536, 2), (22537, 2), (22538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum319 (mem112 Elkies28.K28Q012.datum319 hm0) ⟨22536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum320 (mem112 Elkies28.K28Q012.datum320 hm1) ⟨22537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum321 (mem112 Elkies28.K28Q012.datum321 hm2) ⟨22538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137420

namespace Row137421
local instance : Fact (Nat.Prime 255973) := ⟨Elkies28.K28Q012.datum322.prime⟩
noncomputable def split : SplitData 255973 where
  t0 := Elkies28.K28Q012.datum322.translatedRoot
  t1 := Elkies28.K28Q012.datum323.translatedRoot
  t2 := Elkies28.K28Q012.datum324.translatedRoot
  exponent := Elkies28.K28Q012.datum322.exponent
  root0 := Elkies28.K28Q012.datum322.root
  root1 := Elkies28.K28Q012.datum323.root
  root2 := Elkies28.K28Q012.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22539, by decide⟩ ⟨22540, by decide⟩ ⟨22541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137421) = [(22539, 2), (22540, 2), (22541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum322 (mem112 Elkies28.K28Q012.datum322 hm0) ⟨22539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum323 (mem112 Elkies28.K28Q012.datum323 hm1) ⟨22540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum324 (mem112 Elkies28.K28Q012.datum324 hm2) ⟨22541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137421

namespace Row137422
local instance : Fact (Nat.Prime 255989) := ⟨Elkies28.K28Q012.datum326.prime⟩
noncomputable def split : SplitData 255989 where
  t0 := Elkies28.K28Q012.datum326.translatedRoot
  t1 := Elkies28.K28Q012.datum327.translatedRoot
  t2 := Elkies28.K28Q012.datum328.translatedRoot
  exponent := Elkies28.K28Q012.datum326.exponent
  root0 := Elkies28.K28Q012.datum326.root
  root1 := Elkies28.K28Q012.datum327.root
  root2 := Elkies28.K28Q012.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22543, by decide⟩ ⟨22544, by decide⟩ ⟨22545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137422) = [(22543, 2), (22544, 2), (22545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum326 (mem112 Elkies28.K28Q012.datum326 hm0) ⟨22543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum327 (mem112 Elkies28.K28Q012.datum327 hm1) ⟨22544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum328 (mem112 Elkies28.K28Q012.datum328 hm2) ⟨22545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137422

namespace Row137423
local instance : Fact (Nat.Prime 256393) := ⟨Elkies28.K28Q012.datum350.prime⟩
noncomputable def split : SplitData 256393 where
  t0 := Elkies28.K28Q012.datum350.translatedRoot
  t1 := Elkies28.K28Q012.datum351.translatedRoot
  t2 := Elkies28.K28Q012.datum352.translatedRoot
  exponent := Elkies28.K28Q012.datum350.exponent
  root0 := Elkies28.K28Q012.datum350.root
  root1 := Elkies28.K28Q012.datum351.root
  root2 := Elkies28.K28Q012.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22567, by decide⟩ ⟨22568, by decide⟩ ⟨22569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137423) = [(22567, 2), (22568, 2), (22569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum350 (mem112 Elkies28.K28Q012.datum350 hm0) ⟨22567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum351 (mem112 Elkies28.K28Q012.datum351 hm1) ⟨22568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum352 (mem112 Elkies28.K28Q012.datum352 hm2) ⟨22569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137423

namespace Row137424
local instance : Fact (Nat.Prime 256471) := ⟨Elkies28.K28Q012.datum355.prime⟩
noncomputable def split : SplitData 256471 where
  t0 := Elkies28.K28Q012.datum355.translatedRoot
  t1 := Elkies28.K28Q012.datum356.translatedRoot
  t2 := Elkies28.K28Q012.datum357.translatedRoot
  exponent := Elkies28.K28Q012.datum355.exponent
  root0 := Elkies28.K28Q012.datum355.root
  root1 := Elkies28.K28Q012.datum356.root
  root2 := Elkies28.K28Q012.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22572, by decide⟩ ⟨22573, by decide⟩ ⟨22574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137424) = [(22572, 2), (22573, 2), (22574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum355 (mem112 Elkies28.K28Q012.datum355 hm0) ⟨22572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum356 (mem112 Elkies28.K28Q012.datum356 hm1) ⟨22573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum357 (mem112 Elkies28.K28Q012.datum357 hm2) ⟨22574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137424

namespace Row137425
local instance : Fact (Nat.Prime 256889) := ⟨Elkies28.K28Q012.datum375.prime⟩
noncomputable def split : SplitData 256889 where
  t0 := Elkies28.K28Q012.datum375.translatedRoot
  t1 := Elkies28.K28Q012.datum376.translatedRoot
  t2 := Elkies28.K28Q012.datum377.translatedRoot
  exponent := Elkies28.K28Q012.datum375.exponent
  root0 := Elkies28.K28Q012.datum375.root
  root1 := Elkies28.K28Q012.datum376.root
  root2 := Elkies28.K28Q012.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22592, by decide⟩ ⟨22593, by decide⟩ ⟨22594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137425) = [(22592, 2), (22593, 2), (22594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ Elkies28.K28C112.rawData := by simp [Elkies28.K28C112.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum375 (mem112 Elkies28.K28Q012.datum375 hm0) ⟨22592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum376 (mem112 Elkies28.K28Q012.datum376 hm1) ⟨22593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum377 (mem112 Elkies28.K28Q012.datum377 hm2) ⟨22594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137425

namespace Row137426
local instance : Fact (Nat.Prime 257017) := ⟨Elkies28.K28Q012.datum383.prime⟩
noncomputable def split : SplitData 257017 where
  t0 := Elkies28.K28Q012.datum383.translatedRoot
  t1 := Elkies28.K28Q012.datum384.translatedRoot
  t2 := Elkies28.K28Q012.datum385.translatedRoot
  exponent := Elkies28.K28Q012.datum383.exponent
  root0 := Elkies28.K28Q012.datum383.root
  root1 := Elkies28.K28Q012.datum384.root
  root2 := Elkies28.K28Q012.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22600, by decide⟩ ⟨22601, by decide⟩ ⟨22602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137426) = [(22600, 2), (22601, 2), (22602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum383 (mem113 Elkies28.K28Q012.datum383 hm0) ⟨22600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum384 (mem113 Elkies28.K28Q012.datum384 hm1) ⟨22601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum385 (mem113 Elkies28.K28Q012.datum385 hm2) ⟨22602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137426

namespace Row137427
local instance : Fact (Nat.Prime 257053) := ⟨Elkies28.K28Q012.datum386.prime⟩
noncomputable def split : SplitData 257053 where
  t0 := Elkies28.K28Q012.datum386.translatedRoot
  t1 := Elkies28.K28Q012.datum387.translatedRoot
  t2 := Elkies28.K28Q012.datum388.translatedRoot
  exponent := Elkies28.K28Q012.datum386.exponent
  root0 := Elkies28.K28Q012.datum386.root
  root1 := Elkies28.K28Q012.datum387.root
  root2 := Elkies28.K28Q012.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22603, by decide⟩ ⟨22604, by decide⟩ ⟨22605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137427) = [(22603, 2), (22604, 2), (22605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum386 (mem113 Elkies28.K28Q012.datum386 hm0) ⟨22603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum387 (mem113 Elkies28.K28Q012.datum387 hm1) ⟨22604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum388 (mem113 Elkies28.K28Q012.datum388 hm2) ⟨22605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137427

namespace Row137428
local instance : Fact (Nat.Prime 257069) := ⟨Elkies28.K28Q012.datum389.prime⟩
noncomputable def split : SplitData 257069 where
  t0 := Elkies28.K28Q012.datum389.translatedRoot
  t1 := Elkies28.K28Q012.datum390.translatedRoot
  t2 := Elkies28.K28Q012.datum391.translatedRoot
  exponent := Elkies28.K28Q012.datum389.exponent
  root0 := Elkies28.K28Q012.datum389.root
  root1 := Elkies28.K28Q012.datum390.root
  root2 := Elkies28.K28Q012.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22606, by decide⟩ ⟨22607, by decide⟩ ⟨22608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137428) = [(22606, 2), (22607, 2), (22608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum389 (mem113 Elkies28.K28Q012.datum389 hm0) ⟨22606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum390 (mem113 Elkies28.K28Q012.datum390 hm1) ⟨22607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum391 (mem113 Elkies28.K28Q012.datum391 hm2) ⟨22608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137428

namespace Row137429
local instance : Fact (Nat.Prime 257107) := ⟨Elkies28.K28Q012.datum394.prime⟩
noncomputable def split : SplitData 257107 where
  t0 := Elkies28.K28Q012.datum394.translatedRoot
  t1 := Elkies28.K28Q012.datum395.translatedRoot
  t2 := Elkies28.K28Q012.datum396.translatedRoot
  exponent := Elkies28.K28Q012.datum394.exponent
  root0 := Elkies28.K28Q012.datum394.root
  root1 := Elkies28.K28Q012.datum395.root
  root2 := Elkies28.K28Q012.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22611, by decide⟩ ⟨22612, by decide⟩ ⟨22613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137429) = [(22611, 2), (22612, 2), (22613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q012.datum394 (mem113 Elkies28.K28Q012.datum394 hm0) ⟨22611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum395 (mem113 Elkies28.K28Q012.datum395 hm1) ⟨22612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q012.datum396 (mem113 Elkies28.K28Q012.datum396 hm2) ⟨22613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137429

namespace Row137430
local instance : Fact (Nat.Prime 257239) := ⟨Elkies28.K28Q013.datum002.prime⟩
noncomputable def split : SplitData 257239 where
  t0 := Elkies28.K28Q013.datum002.translatedRoot
  t1 := Elkies28.K28Q013.datum003.translatedRoot
  t2 := Elkies28.K28Q013.datum004.translatedRoot
  exponent := Elkies28.K28Q013.datum002.exponent
  root0 := Elkies28.K28Q013.datum002.root
  root1 := Elkies28.K28Q013.datum003.root
  root2 := Elkies28.K28Q013.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22619, by decide⟩ ⟨22620, by decide⟩ ⟨22621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137430) = [(22619, 2), (22620, 2), (22621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum002 (mem113 Elkies28.K28Q013.datum002 hm0) ⟨22619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum003 (mem113 Elkies28.K28Q013.datum003 hm1) ⟨22620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum004 (mem113 Elkies28.K28Q013.datum004 hm2) ⟨22621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137430

namespace Row137431
local instance : Fact (Nat.Prime 257351) := ⟨Elkies28.K28Q013.datum011.prime⟩
noncomputable def split : SplitData 257351 where
  t0 := Elkies28.K28Q013.datum011.translatedRoot
  t1 := Elkies28.K28Q013.datum012.translatedRoot
  t2 := Elkies28.K28Q013.datum013.translatedRoot
  exponent := Elkies28.K28Q013.datum011.exponent
  root0 := Elkies28.K28Q013.datum011.root
  root1 := Elkies28.K28Q013.datum012.root
  root2 := Elkies28.K28Q013.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22628, by decide⟩ ⟨22629, by decide⟩ ⟨22630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137431) = [(22628, 2), (22629, 2), (22630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum011 (mem113 Elkies28.K28Q013.datum011 hm0) ⟨22628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum012 (mem113 Elkies28.K28Q013.datum012 hm1) ⟨22629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum013 (mem113 Elkies28.K28Q013.datum013 hm2) ⟨22630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137431

namespace Row137432
local instance : Fact (Nat.Prime 257371) := ⟨Elkies28.K28Q013.datum015.prime⟩
noncomputable def split : SplitData 257371 where
  t0 := Elkies28.K28Q013.datum015.translatedRoot
  t1 := Elkies28.K28Q013.datum016.translatedRoot
  t2 := Elkies28.K28Q013.datum017.translatedRoot
  exponent := Elkies28.K28Q013.datum015.exponent
  root0 := Elkies28.K28Q013.datum015.root
  root1 := Elkies28.K28Q013.datum016.root
  root2 := Elkies28.K28Q013.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22632, by decide⟩ ⟨22633, by decide⟩ ⟨22634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137432) = [(22632, 2), (22633, 2), (22634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum015 (mem113 Elkies28.K28Q013.datum015 hm0) ⟨22632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum016 (mem113 Elkies28.K28Q013.datum016 hm1) ⟨22633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum017 (mem113 Elkies28.K28Q013.datum017 hm2) ⟨22634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137432

namespace Row137433
local instance : Fact (Nat.Prime 257399) := ⟨Elkies28.K28Q013.datum018.prime⟩
noncomputable def split : SplitData 257399 where
  t0 := Elkies28.K28Q013.datum018.translatedRoot
  t1 := Elkies28.K28Q013.datum019.translatedRoot
  t2 := Elkies28.K28Q013.datum020.translatedRoot
  exponent := Elkies28.K28Q013.datum018.exponent
  root0 := Elkies28.K28Q013.datum018.root
  root1 := Elkies28.K28Q013.datum019.root
  root2 := Elkies28.K28Q013.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22635, by decide⟩ ⟨22636, by decide⟩ ⟨22637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137433) = [(22635, 2), (22636, 2), (22637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum018 (mem113 Elkies28.K28Q013.datum018 hm0) ⟨22635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum019 (mem113 Elkies28.K28Q013.datum019 hm1) ⟨22636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum020 (mem113 Elkies28.K28Q013.datum020 hm2) ⟨22637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137433

namespace Row137434
local instance : Fact (Nat.Prime 257501) := ⟨Elkies28.K28Q013.datum029.prime⟩
noncomputable def split : SplitData 257501 where
  t0 := Elkies28.K28Q013.datum029.translatedRoot
  t1 := Elkies28.K28Q013.datum030.translatedRoot
  t2 := Elkies28.K28Q013.datum031.translatedRoot
  exponent := Elkies28.K28Q013.datum029.exponent
  root0 := Elkies28.K28Q013.datum029.root
  root1 := Elkies28.K28Q013.datum030.root
  root2 := Elkies28.K28Q013.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22646, by decide⟩ ⟨22647, by decide⟩ ⟨22648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137434) = [(22646, 2), (22647, 2), (22648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum029 (mem113 Elkies28.K28Q013.datum029 hm0) ⟨22646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum030 (mem113 Elkies28.K28Q013.datum030 hm1) ⟨22647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum031 (mem113 Elkies28.K28Q013.datum031 hm2) ⟨22648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137434

namespace Row137435
local instance : Fact (Nat.Prime 257503) := ⟨Elkies28.K28Q013.datum032.prime⟩
noncomputable def split : SplitData 257503 where
  t0 := Elkies28.K28Q013.datum032.translatedRoot
  t1 := Elkies28.K28Q013.datum033.translatedRoot
  t2 := Elkies28.K28Q013.datum034.translatedRoot
  exponent := Elkies28.K28Q013.datum032.exponent
  root0 := Elkies28.K28Q013.datum032.root
  root1 := Elkies28.K28Q013.datum033.root
  root2 := Elkies28.K28Q013.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22649, by decide⟩ ⟨22650, by decide⟩ ⟨22651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137435) = [(22649, 2), (22650, 2), (22651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum032 (mem113 Elkies28.K28Q013.datum032 hm0) ⟨22649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum033 (mem113 Elkies28.K28Q013.datum033 hm1) ⟨22650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum034 (mem113 Elkies28.K28Q013.datum034 hm2) ⟨22651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137435

namespace Row137436
local instance : Fact (Nat.Prime 257561) := ⟨Elkies28.K28Q013.datum037.prime⟩
noncomputable def split : SplitData 257561 where
  t0 := Elkies28.K28Q013.datum037.translatedRoot
  t1 := Elkies28.K28Q013.datum038.translatedRoot
  t2 := Elkies28.K28Q013.datum039.translatedRoot
  exponent := Elkies28.K28Q013.datum037.exponent
  root0 := Elkies28.K28Q013.datum037.root
  root1 := Elkies28.K28Q013.datum038.root
  root2 := Elkies28.K28Q013.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22654, by decide⟩ ⟨22655, by decide⟩ ⟨22656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137436) = [(22654, 2), (22655, 2), (22656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum037 (mem113 Elkies28.K28Q013.datum037 hm0) ⟨22654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum038 (mem113 Elkies28.K28Q013.datum038 hm1) ⟨22655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum039 (mem113 Elkies28.K28Q013.datum039 hm2) ⟨22656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137436

namespace Row137437
local instance : Fact (Nat.Prime 257711) := ⟨Elkies28.K28Q013.datum046.prime⟩
noncomputable def split : SplitData 257711 where
  t0 := Elkies28.K28Q013.datum046.translatedRoot
  t1 := Elkies28.K28Q013.datum047.translatedRoot
  t2 := Elkies28.K28Q013.datum048.translatedRoot
  exponent := Elkies28.K28Q013.datum046.exponent
  root0 := Elkies28.K28Q013.datum046.root
  root1 := Elkies28.K28Q013.datum047.root
  root2 := Elkies28.K28Q013.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22663, by decide⟩ ⟨22664, by decide⟩ ⟨22665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137437) = [(22663, 2), (22664, 2), (22665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum046 (mem113 Elkies28.K28Q013.datum046 hm0) ⟨22663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum047 (mem113 Elkies28.K28Q013.datum047 hm1) ⟨22664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum048 (mem113 Elkies28.K28Q013.datum048 hm2) ⟨22665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137437

namespace Row137438
local instance : Fact (Nat.Prime 257947) := ⟨Elkies28.K28Q013.datum060.prime⟩
noncomputable def split : SplitData 257947 where
  t0 := Elkies28.K28Q013.datum060.translatedRoot
  t1 := Elkies28.K28Q013.datum061.translatedRoot
  t2 := Elkies28.K28Q013.datum062.translatedRoot
  exponent := Elkies28.K28Q013.datum060.exponent
  root0 := Elkies28.K28Q013.datum060.root
  root1 := Elkies28.K28Q013.datum061.root
  root2 := Elkies28.K28Q013.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22677, by decide⟩ ⟨22678, by decide⟩ ⟨22679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137438) = [(22677, 2), (22678, 2), (22679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum060 (mem113 Elkies28.K28Q013.datum060 hm0) ⟨22677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum061 (mem113 Elkies28.K28Q013.datum061 hm1) ⟨22678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum062 (mem113 Elkies28.K28Q013.datum062 hm2) ⟨22679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137438

namespace Row137439
local instance : Fact (Nat.Prime 257993) := ⟨Elkies28.K28Q013.datum064.prime⟩
noncomputable def split : SplitData 257993 where
  t0 := Elkies28.K28Q013.datum064.translatedRoot
  t1 := Elkies28.K28Q013.datum065.translatedRoot
  t2 := Elkies28.K28Q013.datum066.translatedRoot
  exponent := Elkies28.K28Q013.datum064.exponent
  root0 := Elkies28.K28Q013.datum064.root
  root1 := Elkies28.K28Q013.datum065.root
  root2 := Elkies28.K28Q013.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22681, by decide⟩ ⟨22682, by decide⟩ ⟨22683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137439) = [(22681, 2), (22682, 2), (22683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum064 (mem113 Elkies28.K28Q013.datum064 hm0) ⟨22681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum065 (mem113 Elkies28.K28Q013.datum065 hm1) ⟨22682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum066 (mem113 Elkies28.K28Q013.datum066 hm2) ⟨22683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137439

namespace Row137440
local instance : Fact (Nat.Prime 258131) := ⟨Elkies28.K28Q013.datum074.prime⟩
noncomputable def split : SplitData 258131 where
  t0 := Elkies28.K28Q013.datum074.translatedRoot
  t1 := Elkies28.K28Q013.datum075.translatedRoot
  t2 := Elkies28.K28Q013.datum076.translatedRoot
  exponent := Elkies28.K28Q013.datum074.exponent
  root0 := Elkies28.K28Q013.datum074.root
  root1 := Elkies28.K28Q013.datum075.root
  root2 := Elkies28.K28Q013.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22691, by decide⟩ ⟨22692, by decide⟩ ⟨22693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137440) = [(22691, 2), (22692, 2), (22693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum074 (mem113 Elkies28.K28Q013.datum074 hm0) ⟨22691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum075 (mem113 Elkies28.K28Q013.datum075 hm1) ⟨22692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum076 (mem113 Elkies28.K28Q013.datum076 hm2) ⟨22693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137440

namespace Row137441
local instance : Fact (Nat.Prime 258241) := ⟨Elkies28.K28Q013.datum079.prime⟩
noncomputable def split : SplitData 258241 where
  t0 := Elkies28.K28Q013.datum079.translatedRoot
  t1 := Elkies28.K28Q013.datum080.translatedRoot
  t2 := Elkies28.K28Q013.datum081.translatedRoot
  exponent := Elkies28.K28Q013.datum079.exponent
  root0 := Elkies28.K28Q013.datum079.root
  root1 := Elkies28.K28Q013.datum080.root
  root2 := Elkies28.K28Q013.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22696, by decide⟩ ⟨22697, by decide⟩ ⟨22698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137441) = [(22696, 2), (22697, 2), (22698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum079 (mem113 Elkies28.K28Q013.datum079 hm0) ⟨22696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum080 (mem113 Elkies28.K28Q013.datum080 hm1) ⟨22697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum081 (mem113 Elkies28.K28Q013.datum081 hm2) ⟨22698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137441

namespace Row137442
local instance : Fact (Nat.Prime 258331) := ⟨Elkies28.K28Q013.datum086.prime⟩
noncomputable def split : SplitData 258331 where
  t0 := Elkies28.K28Q013.datum086.translatedRoot
  t1 := Elkies28.K28Q013.datum087.translatedRoot
  t2 := Elkies28.K28Q013.datum088.translatedRoot
  exponent := Elkies28.K28Q013.datum086.exponent
  root0 := Elkies28.K28Q013.datum086.root
  root1 := Elkies28.K28Q013.datum087.root
  root2 := Elkies28.K28Q013.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22703, by decide⟩ ⟨22704, by decide⟩ ⟨22705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137442) = [(22703, 2), (22704, 2), (22705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum086 (mem113 Elkies28.K28Q013.datum086 hm0) ⟨22703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum087 (mem113 Elkies28.K28Q013.datum087 hm1) ⟨22704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum088 (mem113 Elkies28.K28Q013.datum088 hm2) ⟨22705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137442

namespace Row137443
local instance : Fact (Nat.Prime 258407) := ⟨Elkies28.K28Q013.datum092.prime⟩
noncomputable def split : SplitData 258407 where
  t0 := Elkies28.K28Q013.datum092.translatedRoot
  t1 := Elkies28.K28Q013.datum093.translatedRoot
  t2 := Elkies28.K28Q013.datum094.translatedRoot
  exponent := Elkies28.K28Q013.datum092.exponent
  root0 := Elkies28.K28Q013.datum092.root
  root1 := Elkies28.K28Q013.datum093.root
  root2 := Elkies28.K28Q013.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22709, by decide⟩ ⟨22710, by decide⟩ ⟨22711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137443) = [(22709, 2), (22710, 2), (22711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum092 (mem113 Elkies28.K28Q013.datum092 hm0) ⟨22709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum093 (mem113 Elkies28.K28Q013.datum093 hm1) ⟨22710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum094 (mem113 Elkies28.K28Q013.datum094 hm2) ⟨22711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137443

namespace Row137444
local instance : Fact (Nat.Prime 258449) := ⟨Elkies28.K28Q013.datum097.prime⟩
noncomputable def split : SplitData 258449 where
  t0 := Elkies28.K28Q013.datum097.translatedRoot
  t1 := Elkies28.K28Q013.datum098.translatedRoot
  t2 := Elkies28.K28Q013.datum099.translatedRoot
  exponent := Elkies28.K28Q013.datum097.exponent
  root0 := Elkies28.K28Q013.datum097.root
  root1 := Elkies28.K28Q013.datum098.root
  root2 := Elkies28.K28Q013.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22714, by decide⟩ ⟨22715, by decide⟩ ⟨22716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137444) = [(22714, 2), (22715, 2), (22716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum097 (mem113 Elkies28.K28Q013.datum097 hm0) ⟨22714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum098 (mem113 Elkies28.K28Q013.datum098 hm1) ⟨22715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum099 (mem113 Elkies28.K28Q013.datum099 hm2) ⟨22716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137444

namespace Row137445
local instance : Fact (Nat.Prime 258521) := ⟨Elkies28.K28Q013.datum101.prime⟩
noncomputable def split : SplitData 258521 where
  t0 := Elkies28.K28Q013.datum101.translatedRoot
  t1 := Elkies28.K28Q013.datum102.translatedRoot
  t2 := Elkies28.K28Q013.datum103.translatedRoot
  exponent := Elkies28.K28Q013.datum101.exponent
  root0 := Elkies28.K28Q013.datum101.root
  root1 := Elkies28.K28Q013.datum102.root
  root2 := Elkies28.K28Q013.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22718, by decide⟩ ⟨22719, by decide⟩ ⟨22720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137445) = [(22718, 2), (22719, 2), (22720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum101 (mem113 Elkies28.K28Q013.datum101 hm0) ⟨22718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum102 (mem113 Elkies28.K28Q013.datum102 hm1) ⟨22719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum103 (mem113 Elkies28.K28Q013.datum103 hm2) ⟨22720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137445

namespace Row137446
local instance : Fact (Nat.Prime 258539) := ⟨Elkies28.K28Q013.datum105.prime⟩
noncomputable def split : SplitData 258539 where
  t0 := Elkies28.K28Q013.datum105.translatedRoot
  t1 := Elkies28.K28Q013.datum106.translatedRoot
  t2 := Elkies28.K28Q013.datum107.translatedRoot
  exponent := Elkies28.K28Q013.datum105.exponent
  root0 := Elkies28.K28Q013.datum105.root
  root1 := Elkies28.K28Q013.datum106.root
  root2 := Elkies28.K28Q013.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22722, by decide⟩ ⟨22723, by decide⟩ ⟨22724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137446) = [(22722, 2), (22723, 2), (22724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum105 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum106 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum107 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum105 (mem113 Elkies28.K28Q013.datum105 hm0) ⟨22722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum106 (mem113 Elkies28.K28Q013.datum106 hm1) ⟨22723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum107 (mem113 Elkies28.K28Q013.datum107 hm2) ⟨22724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137446

namespace Row137447
local instance : Fact (Nat.Prime 258551) := ⟨Elkies28.K28Q013.datum108.prime⟩
noncomputable def split : SplitData 258551 where
  t0 := Elkies28.K28Q013.datum108.translatedRoot
  t1 := Elkies28.K28Q013.datum109.translatedRoot
  t2 := Elkies28.K28Q013.datum110.translatedRoot
  exponent := Elkies28.K28Q013.datum108.exponent
  root0 := Elkies28.K28Q013.datum108.root
  root1 := Elkies28.K28Q013.datum109.root
  root2 := Elkies28.K28Q013.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22725, by decide⟩ ⟨22726, by decide⟩ ⟨22727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137447) = [(22725, 2), (22726, 2), (22727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum108 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum109 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum110 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum108 (mem113 Elkies28.K28Q013.datum108 hm0) ⟨22725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum109 (mem113 Elkies28.K28Q013.datum109 hm1) ⟨22726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum110 (mem113 Elkies28.K28Q013.datum110 hm2) ⟨22727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137447

def part000 : List (Fin 149155) := [rowFin 137348, rowFin 137349, rowFin 137350, rowFin 137351, rowFin 137352, rowFin 137353, rowFin 137354, rowFin 137355, rowFin 137356, rowFin 137357]

def part001 : List (Fin 149155) := [rowFin 137358, rowFin 137359, rowFin 137360, rowFin 137361, rowFin 137362, rowFin 137363, rowFin 137364, rowFin 137365, rowFin 137366, rowFin 137367]

def part002 : List (Fin 149155) := [rowFin 137368, rowFin 137369, rowFin 137370, rowFin 137371, rowFin 137372, rowFin 137373, rowFin 137374, rowFin 137375, rowFin 137376, rowFin 137377]

def part003 : List (Fin 149155) := [rowFin 137378, rowFin 137379, rowFin 137380, rowFin 137381, rowFin 137382, rowFin 137383, rowFin 137384, rowFin 137385, rowFin 137386, rowFin 137387]

def part004 : List (Fin 149155) := [rowFin 137388, rowFin 137389, rowFin 137390, rowFin 137391, rowFin 137392, rowFin 137393, rowFin 137394, rowFin 137395, rowFin 137396, rowFin 137397]

def part005 : List (Fin 149155) := [rowFin 137398, rowFin 137399, rowFin 137400, rowFin 137401, rowFin 137402, rowFin 137403, rowFin 137404, rowFin 137405, rowFin 137406, rowFin 137407]

def part006 : List (Fin 149155) := [rowFin 137408, rowFin 137409, rowFin 137410, rowFin 137411, rowFin 137412, rowFin 137413, rowFin 137414, rowFin 137415, rowFin 137416, rowFin 137417]

def part007 : List (Fin 149155) := [rowFin 137418, rowFin 137419, rowFin 137420, rowFin 137421, rowFin 137422, rowFin 137423, rowFin 137424, rowFin 137425, rowFin 137426, rowFin 137427]

def part008 : List (Fin 149155) := [rowFin 137428, rowFin 137429, rowFin 137430, rowFin 137431, rowFin 137432, rowFin 137433, rowFin 137434, rowFin 137435, rowFin 137436, rowFin 137437]

def part009 : List (Fin 149155) := [rowFin 137438, rowFin 137439, rowFin 137440, rowFin 137441, rowFin 137442, rowFin 137443, rowFin 137444, rowFin 137445, rowFin 137446, rowFin 137447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137348.done (And.intro Row137349.done (And.intro Row137350.done (And.intro Row137351.done (And.intro Row137352.done (And.intro Row137353.done (And.intro Row137354.done (And.intro Row137355.done (And.intro Row137356.done (Row137357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137358.done (And.intro Row137359.done (And.intro Row137360.done (And.intro Row137361.done (And.intro Row137362.done (And.intro Row137363.done (And.intro Row137364.done (And.intro Row137365.done (And.intro Row137366.done (Row137367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137368.done (And.intro Row137369.done (And.intro Row137370.done (And.intro Row137371.done (And.intro Row137372.done (And.intro Row137373.done (And.intro Row137374.done (And.intro Row137375.done (And.intro Row137376.done (Row137377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137378.done (And.intro Row137379.done (And.intro Row137380.done (And.intro Row137381.done (And.intro Row137382.done (And.intro Row137383.done (And.intro Row137384.done (And.intro Row137385.done (And.intro Row137386.done (Row137387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137388.done (And.intro Row137389.done (And.intro Row137390.done (And.intro Row137391.done (And.intro Row137392.done (And.intro Row137393.done (And.intro Row137394.done (And.intro Row137395.done (And.intro Row137396.done (Row137397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137398.done (And.intro Row137399.done (And.intro Row137400.done (And.intro Row137401.done (And.intro Row137402.done (And.intro Row137403.done (And.intro Row137404.done (And.intro Row137405.done (And.intro Row137406.done (Row137407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137408.done (And.intro Row137409.done (And.intro Row137410.done (And.intro Row137411.done (And.intro Row137412.done (And.intro Row137413.done (And.intro Row137414.done (And.intro Row137415.done (And.intro Row137416.done (Row137417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137418.done (And.intro Row137419.done (And.intro Row137420.done (And.intro Row137421.done (And.intro Row137422.done (And.intro Row137423.done (And.intro Row137424.done (And.intro Row137425.done (And.intro Row137426.done (Row137427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137428.done (And.intro Row137429.done (And.intro Row137430.done (And.intro Row137431.done (And.intro Row137432.done (And.intro Row137433.done (And.intro Row137434.done (And.intro Row137435.done (And.intro Row137436.done (Row137437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137438.done (And.intro Row137439.done (And.intro Row137440.done (And.intro Row137441.done (And.intro Row137442.done (And.intro Row137443.done (And.intro Row137444.done (And.intro Row137445.done (And.intro Row137446.done (Row137447.done)))))))))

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
end Elkies28.ScalarShards.G038
