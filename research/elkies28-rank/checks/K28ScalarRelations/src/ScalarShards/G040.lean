import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q014
import roots.K28Q015
import roots.K28Q016

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G040
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem116 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C116.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem117 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C117.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem118 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C118.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem119 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C119.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

namespace Row137548
local instance : Fact (Nat.Prime 265819) := ⟨Elkies28.K28Q014.datum276.prime⟩
noncomputable def split : SplitData 265819 where
  t0 := Elkies28.K28Q014.datum276.translatedRoot
  t1 := Elkies28.K28Q014.datum277.translatedRoot
  t2 := Elkies28.K28Q014.datum278.translatedRoot
  exponent := Elkies28.K28Q014.datum276.exponent
  root0 := Elkies28.K28Q014.datum276.root
  root1 := Elkies28.K28Q014.datum277.root
  root2 := Elkies28.K28Q014.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23293, by decide⟩ ⟨23294, by decide⟩ ⟨23295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137548) = [(23293, 2), (23294, 2), (23295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum276 (mem116 Elkies28.K28Q014.datum276 hm0) ⟨23293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum277 (mem116 Elkies28.K28Q014.datum277 hm1) ⟨23294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum278 (mem116 Elkies28.K28Q014.datum278 hm2) ⟨23295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137548

namespace Row137549
local instance : Fact (Nat.Prime 265847) := ⟨Elkies28.K28Q014.datum279.prime⟩
noncomputable def split : SplitData 265847 where
  t0 := Elkies28.K28Q014.datum279.translatedRoot
  t1 := Elkies28.K28Q014.datum280.translatedRoot
  t2 := Elkies28.K28Q014.datum281.translatedRoot
  exponent := Elkies28.K28Q014.datum279.exponent
  root0 := Elkies28.K28Q014.datum279.root
  root1 := Elkies28.K28Q014.datum280.root
  root2 := Elkies28.K28Q014.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23296, by decide⟩ ⟨23297, by decide⟩ ⟨23298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137549) = [(23296, 2), (23297, 2), (23298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum279 (mem116 Elkies28.K28Q014.datum279 hm0) ⟨23296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum280 (mem116 Elkies28.K28Q014.datum280 hm1) ⟨23297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum281 (mem116 Elkies28.K28Q014.datum281 hm2) ⟨23298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137549

namespace Row137550
local instance : Fact (Nat.Prime 266023) := ⟨Elkies28.K28Q014.datum289.prime⟩
noncomputable def split : SplitData 266023 where
  t0 := Elkies28.K28Q014.datum289.translatedRoot
  t1 := Elkies28.K28Q014.datum290.translatedRoot
  t2 := Elkies28.K28Q014.datum291.translatedRoot
  exponent := Elkies28.K28Q014.datum289.exponent
  root0 := Elkies28.K28Q014.datum289.root
  root1 := Elkies28.K28Q014.datum290.root
  root2 := Elkies28.K28Q014.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23306, by decide⟩ ⟨23307, by decide⟩ ⟨23308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137550) = [(23306, 2), (23307, 2), (23308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum289 (mem116 Elkies28.K28Q014.datum289 hm0) ⟨23306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum290 (mem116 Elkies28.K28Q014.datum290 hm1) ⟨23307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum291 (mem116 Elkies28.K28Q014.datum291 hm2) ⟨23308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137550

namespace Row137551
local instance : Fact (Nat.Prime 266029) := ⟨Elkies28.K28Q014.datum293.prime⟩
noncomputable def split : SplitData 266029 where
  t0 := Elkies28.K28Q014.datum293.translatedRoot
  t1 := Elkies28.K28Q014.datum294.translatedRoot
  t2 := Elkies28.K28Q014.datum295.translatedRoot
  exponent := Elkies28.K28Q014.datum293.exponent
  root0 := Elkies28.K28Q014.datum293.root
  root1 := Elkies28.K28Q014.datum294.root
  root2 := Elkies28.K28Q014.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23310, by decide⟩ ⟨23311, by decide⟩ ⟨23312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137551) = [(23310, 2), (23311, 2), (23312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum293 (mem116 Elkies28.K28Q014.datum293 hm0) ⟨23310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum294 (mem116 Elkies28.K28Q014.datum294 hm1) ⟨23311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum295 (mem116 Elkies28.K28Q014.datum295 hm2) ⟨23312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137551

namespace Row137552
local instance : Fact (Nat.Prime 266093) := ⟨Elkies28.K28Q014.datum297.prime⟩
noncomputable def split : SplitData 266093 where
  t0 := Elkies28.K28Q014.datum297.translatedRoot
  t1 := Elkies28.K28Q014.datum298.translatedRoot
  t2 := Elkies28.K28Q014.datum299.translatedRoot
  exponent := Elkies28.K28Q014.datum297.exponent
  root0 := Elkies28.K28Q014.datum297.root
  root1 := Elkies28.K28Q014.datum298.root
  root2 := Elkies28.K28Q014.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23314, by decide⟩ ⟨23315, by decide⟩ ⟨23316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137552) = [(23314, 2), (23315, 2), (23316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum297 (mem116 Elkies28.K28Q014.datum297 hm0) ⟨23314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum298 (mem116 Elkies28.K28Q014.datum298 hm1) ⟨23315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum299 (mem116 Elkies28.K28Q014.datum299 hm2) ⟨23316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137552

namespace Row137553
local instance : Fact (Nat.Prime 266183) := ⟨Elkies28.K28Q014.datum304.prime⟩
noncomputable def split : SplitData 266183 where
  t0 := Elkies28.K28Q014.datum304.translatedRoot
  t1 := Elkies28.K28Q014.datum305.translatedRoot
  t2 := Elkies28.K28Q014.datum306.translatedRoot
  exponent := Elkies28.K28Q014.datum304.exponent
  root0 := Elkies28.K28Q014.datum304.root
  root1 := Elkies28.K28Q014.datum305.root
  root2 := Elkies28.K28Q014.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23321, by decide⟩ ⟨23322, by decide⟩ ⟨23323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137553) = [(23321, 2), (23322, 2), (23323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum304 (mem116 Elkies28.K28Q014.datum304 hm0) ⟨23321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum305 (mem116 Elkies28.K28Q014.datum305 hm1) ⟨23322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum306 (mem116 Elkies28.K28Q014.datum306 hm2) ⟨23323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137553

namespace Row137554
local instance : Fact (Nat.Prime 266269) := ⟨Elkies28.K28Q014.datum310.prime⟩
noncomputable def split : SplitData 266269 where
  t0 := Elkies28.K28Q014.datum310.translatedRoot
  t1 := Elkies28.K28Q014.datum311.translatedRoot
  t2 := Elkies28.K28Q014.datum312.translatedRoot
  exponent := Elkies28.K28Q014.datum310.exponent
  root0 := Elkies28.K28Q014.datum310.root
  root1 := Elkies28.K28Q014.datum311.root
  root2 := Elkies28.K28Q014.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23327, by decide⟩ ⟨23328, by decide⟩ ⟨23329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137554) = [(23327, 2), (23328, 2), (23329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum310 (mem116 Elkies28.K28Q014.datum310 hm0) ⟨23327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum311 (mem116 Elkies28.K28Q014.datum311 hm1) ⟨23328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum312 (mem116 Elkies28.K28Q014.datum312 hm2) ⟨23329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137554

namespace Row137555
local instance : Fact (Nat.Prime 266281) := ⟨Elkies28.K28Q014.datum313.prime⟩
noncomputable def split : SplitData 266281 where
  t0 := Elkies28.K28Q014.datum313.translatedRoot
  t1 := Elkies28.K28Q014.datum314.translatedRoot
  t2 := Elkies28.K28Q014.datum315.translatedRoot
  exponent := Elkies28.K28Q014.datum313.exponent
  root0 := Elkies28.K28Q014.datum313.root
  root1 := Elkies28.K28Q014.datum314.root
  root2 := Elkies28.K28Q014.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23330, by decide⟩ ⟨23331, by decide⟩ ⟨23332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137555) = [(23330, 2), (23331, 2), (23332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum313 (mem116 Elkies28.K28Q014.datum313 hm0) ⟨23330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum314 (mem116 Elkies28.K28Q014.datum314 hm1) ⟨23331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum315 (mem116 Elkies28.K28Q014.datum315 hm2) ⟨23332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137555

namespace Row137556
local instance : Fact (Nat.Prime 266369) := ⟨Elkies28.K28Q014.datum321.prime⟩
noncomputable def split : SplitData 266369 where
  t0 := Elkies28.K28Q014.datum321.translatedRoot
  t1 := Elkies28.K28Q014.datum322.translatedRoot
  t2 := Elkies28.K28Q014.datum323.translatedRoot
  exponent := Elkies28.K28Q014.datum321.exponent
  root0 := Elkies28.K28Q014.datum321.root
  root1 := Elkies28.K28Q014.datum322.root
  root2 := Elkies28.K28Q014.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23338, by decide⟩ ⟨23339, by decide⟩ ⟨23340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137556) = [(23338, 2), (23339, 2), (23340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum321 (mem116 Elkies28.K28Q014.datum321 hm0) ⟨23338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum322 (mem116 Elkies28.K28Q014.datum322 hm1) ⟨23339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum323 (mem116 Elkies28.K28Q014.datum323 hm2) ⟨23340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137556

namespace Row137557
local instance : Fact (Nat.Prime 266489) := ⟨Elkies28.K28Q014.datum328.prime⟩
noncomputable def split : SplitData 266489 where
  t0 := Elkies28.K28Q014.datum328.translatedRoot
  t1 := Elkies28.K28Q014.datum329.translatedRoot
  t2 := Elkies28.K28Q014.datum330.translatedRoot
  exponent := Elkies28.K28Q014.datum328.exponent
  root0 := Elkies28.K28Q014.datum328.root
  root1 := Elkies28.K28Q014.datum329.root
  root2 := Elkies28.K28Q014.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23345, by decide⟩ ⟨23346, by decide⟩ ⟨23347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137557) = [(23345, 2), (23346, 2), (23347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum328 (mem116 Elkies28.K28Q014.datum328 hm0) ⟨23345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum329 (mem116 Elkies28.K28Q014.datum329 hm1) ⟨23346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum330 (mem116 Elkies28.K28Q014.datum330 hm2) ⟨23347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137557

namespace Row137558
local instance : Fact (Nat.Prime 266677) := ⟨Elkies28.K28Q014.datum336.prime⟩
noncomputable def split : SplitData 266677 where
  t0 := Elkies28.K28Q014.datum336.translatedRoot
  t1 := Elkies28.K28Q014.datum337.translatedRoot
  t2 := Elkies28.K28Q014.datum338.translatedRoot
  exponent := Elkies28.K28Q014.datum336.exponent
  root0 := Elkies28.K28Q014.datum336.root
  root1 := Elkies28.K28Q014.datum337.root
  root2 := Elkies28.K28Q014.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23353, by decide⟩ ⟨23354, by decide⟩ ⟨23355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137558) = [(23353, 2), (23354, 2), (23355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum336 (mem116 Elkies28.K28Q014.datum336 hm0) ⟨23353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum337 (mem116 Elkies28.K28Q014.datum337 hm1) ⟨23354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum338 (mem116 Elkies28.K28Q014.datum338 hm2) ⟨23355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137558

namespace Row137559
local instance : Fact (Nat.Prime 266681) := ⟨Elkies28.K28Q014.datum339.prime⟩
noncomputable def split : SplitData 266681 where
  t0 := Elkies28.K28Q014.datum339.translatedRoot
  t1 := Elkies28.K28Q014.datum340.translatedRoot
  t2 := Elkies28.K28Q014.datum341.translatedRoot
  exponent := Elkies28.K28Q014.datum339.exponent
  root0 := Elkies28.K28Q014.datum339.root
  root1 := Elkies28.K28Q014.datum340.root
  root2 := Elkies28.K28Q014.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23356, by decide⟩ ⟨23357, by decide⟩ ⟨23358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137559) = [(23356, 2), (23357, 2), (23358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum339 (mem116 Elkies28.K28Q014.datum339 hm0) ⟨23356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum340 (mem116 Elkies28.K28Q014.datum340 hm1) ⟨23357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum341 (mem116 Elkies28.K28Q014.datum341 hm2) ⟨23358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137559

namespace Row137560
local instance : Fact (Nat.Prime 266759) := ⟨Elkies28.K28Q014.datum344.prime⟩
noncomputable def split : SplitData 266759 where
  t0 := Elkies28.K28Q014.datum344.translatedRoot
  t1 := Elkies28.K28Q014.datum345.translatedRoot
  t2 := Elkies28.K28Q014.datum346.translatedRoot
  exponent := Elkies28.K28Q014.datum344.exponent
  root0 := Elkies28.K28Q014.datum344.root
  root1 := Elkies28.K28Q014.datum345.root
  root2 := Elkies28.K28Q014.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23361, by decide⟩ ⟨23362, by decide⟩ ⟨23363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137560) = [(23361, 2), (23362, 2), (23363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum344 (mem116 Elkies28.K28Q014.datum344 hm0) ⟨23361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum345 (mem116 Elkies28.K28Q014.datum345 hm1) ⟨23362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum346 (mem116 Elkies28.K28Q014.datum346 hm2) ⟨23363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137560

namespace Row137561
local instance : Fact (Nat.Prime 266797) := ⟨Elkies28.K28Q014.datum348.prime⟩
noncomputable def split : SplitData 266797 where
  t0 := Elkies28.K28Q014.datum348.translatedRoot
  t1 := Elkies28.K28Q014.datum349.translatedRoot
  t2 := Elkies28.K28Q014.datum350.translatedRoot
  exponent := Elkies28.K28Q014.datum348.exponent
  root0 := Elkies28.K28Q014.datum348.root
  root1 := Elkies28.K28Q014.datum349.root
  root2 := Elkies28.K28Q014.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23365, by decide⟩ ⟨23366, by decide⟩ ⟨23367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137561) = [(23365, 2), (23366, 2), (23367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum348 (mem116 Elkies28.K28Q014.datum348 hm0) ⟨23365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum349 (mem116 Elkies28.K28Q014.datum349 hm1) ⟨23366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum350 (mem116 Elkies28.K28Q014.datum350 hm2) ⟨23367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137561

namespace Row137562
local instance : Fact (Nat.Prime 266839) := ⟨Elkies28.K28Q014.datum353.prime⟩
noncomputable def split : SplitData 266839 where
  t0 := Elkies28.K28Q014.datum353.translatedRoot
  t1 := Elkies28.K28Q014.datum354.translatedRoot
  t2 := Elkies28.K28Q014.datum355.translatedRoot
  exponent := Elkies28.K28Q014.datum353.exponent
  root0 := Elkies28.K28Q014.datum353.root
  root1 := Elkies28.K28Q014.datum354.root
  root2 := Elkies28.K28Q014.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23370, by decide⟩ ⟨23371, by decide⟩ ⟨23372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137562) = [(23370, 2), (23371, 2), (23372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum353 (mem116 Elkies28.K28Q014.datum353 hm0) ⟨23370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum354 (mem116 Elkies28.K28Q014.datum354 hm1) ⟨23371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum355 (mem116 Elkies28.K28Q014.datum355 hm2) ⟨23372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137562

namespace Row137563
local instance : Fact (Nat.Prime 266863) := ⟨Elkies28.K28Q014.datum356.prime⟩
noncomputable def split : SplitData 266863 where
  t0 := Elkies28.K28Q014.datum356.translatedRoot
  t1 := Elkies28.K28Q014.datum357.translatedRoot
  t2 := Elkies28.K28Q014.datum358.translatedRoot
  exponent := Elkies28.K28Q014.datum356.exponent
  root0 := Elkies28.K28Q014.datum356.root
  root1 := Elkies28.K28Q014.datum357.root
  root2 := Elkies28.K28Q014.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23373, by decide⟩ ⟨23374, by decide⟩ ⟨23375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137563) = [(23373, 2), (23374, 2), (23375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum356 (mem116 Elkies28.K28Q014.datum356 hm0) ⟨23373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum357 (mem116 Elkies28.K28Q014.datum357 hm1) ⟨23374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum358 (mem116 Elkies28.K28Q014.datum358 hm2) ⟨23375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137563

namespace Row137564
local instance : Fact (Nat.Prime 266897) := ⟨Elkies28.K28Q014.datum360.prime⟩
noncomputable def split : SplitData 266897 where
  t0 := Elkies28.K28Q014.datum360.translatedRoot
  t1 := Elkies28.K28Q014.datum361.translatedRoot
  t2 := Elkies28.K28Q014.datum362.translatedRoot
  exponent := Elkies28.K28Q014.datum360.exponent
  root0 := Elkies28.K28Q014.datum360.root
  root1 := Elkies28.K28Q014.datum361.root
  root2 := Elkies28.K28Q014.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23377, by decide⟩ ⟨23378, by decide⟩ ⟨23379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137564) = [(23377, 2), (23378, 2), (23379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum360 (mem116 Elkies28.K28Q014.datum360 hm0) ⟨23377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum361 (mem116 Elkies28.K28Q014.datum361 hm1) ⟨23378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum362 (mem116 Elkies28.K28Q014.datum362 hm2) ⟨23379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137564

namespace Row137565
local instance : Fact (Nat.Prime 266947) := ⟨Elkies28.K28Q014.datum366.prime⟩
noncomputable def split : SplitData 266947 where
  t0 := Elkies28.K28Q014.datum366.translatedRoot
  t1 := Elkies28.K28Q014.datum367.translatedRoot
  t2 := Elkies28.K28Q014.datum368.translatedRoot
  exponent := Elkies28.K28Q014.datum366.exponent
  root0 := Elkies28.K28Q014.datum366.root
  root1 := Elkies28.K28Q014.datum367.root
  root2 := Elkies28.K28Q014.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23383, by decide⟩ ⟨23384, by decide⟩ ⟨23385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137565) = [(23383, 2), (23384, 2), (23385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum366 (mem116 Elkies28.K28Q014.datum366 hm0) ⟨23383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum367 (mem116 Elkies28.K28Q014.datum367 hm1) ⟨23384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum368 (mem116 Elkies28.K28Q014.datum368 hm2) ⟨23385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137565

namespace Row137566
local instance : Fact (Nat.Prime 267143) := ⟨Elkies28.K28Q014.datum379.prime⟩
noncomputable def split : SplitData 267143 where
  t0 := Elkies28.K28Q014.datum379.translatedRoot
  t1 := Elkies28.K28Q014.datum380.translatedRoot
  t2 := Elkies28.K28Q014.datum381.translatedRoot
  exponent := Elkies28.K28Q014.datum379.exponent
  root0 := Elkies28.K28Q014.datum379.root
  root1 := Elkies28.K28Q014.datum380.root
  root2 := Elkies28.K28Q014.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23396, by decide⟩ ⟨23397, by decide⟩ ⟨23398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137566) = [(23396, 2), (23397, 2), (23398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum379 (mem116 Elkies28.K28Q014.datum379 hm0) ⟨23396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum380 (mem116 Elkies28.K28Q014.datum380 hm1) ⟨23397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum381 (mem116 Elkies28.K28Q014.datum381 hm2) ⟨23398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137566

namespace Row137567
local instance : Fact (Nat.Prime 267299) := ⟨Elkies28.K28Q014.datum389.prime⟩
noncomputable def split : SplitData 267299 where
  t0 := Elkies28.K28Q014.datum389.translatedRoot
  t1 := Elkies28.K28Q014.datum390.translatedRoot
  t2 := Elkies28.K28Q014.datum391.translatedRoot
  exponent := Elkies28.K28Q014.datum389.exponent
  root0 := Elkies28.K28Q014.datum389.root
  root1 := Elkies28.K28Q014.datum390.root
  root2 := Elkies28.K28Q014.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23406, by decide⟩ ⟨23407, by decide⟩ ⟨23408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137567) = [(23406, 2), (23407, 2), (23408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum389 (mem117 Elkies28.K28Q014.datum389 hm0) ⟨23406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum390 (mem117 Elkies28.K28Q014.datum390 hm1) ⟨23407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum391 (mem117 Elkies28.K28Q014.datum391 hm2) ⟨23408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137567

namespace Row137568
local instance : Fact (Nat.Prime 267341) := ⟨Elkies28.K28Q014.datum394.prime⟩
noncomputable def split : SplitData 267341 where
  t0 := Elkies28.K28Q014.datum394.translatedRoot
  t1 := Elkies28.K28Q014.datum395.translatedRoot
  t2 := Elkies28.K28Q014.datum396.translatedRoot
  exponent := Elkies28.K28Q014.datum394.exponent
  root0 := Elkies28.K28Q014.datum394.root
  root1 := Elkies28.K28Q014.datum395.root
  root2 := Elkies28.K28Q014.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23411, by decide⟩ ⟨23412, by decide⟩ ⟨23413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137568) = [(23411, 2), (23412, 2), (23413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum394 (mem117 Elkies28.K28Q014.datum394 hm0) ⟨23411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum395 (mem117 Elkies28.K28Q014.datum395 hm1) ⟨23412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum396 (mem117 Elkies28.K28Q014.datum396 hm2) ⟨23413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137568

namespace Row137569
local instance : Fact (Nat.Prime 267413) := ⟨Elkies28.K28Q015.datum001.prime⟩
noncomputable def split : SplitData 267413 where
  t0 := Elkies28.K28Q015.datum001.translatedRoot
  t1 := Elkies28.K28Q015.datum002.translatedRoot
  t2 := Elkies28.K28Q015.datum003.translatedRoot
  exponent := Elkies28.K28Q015.datum001.exponent
  root0 := Elkies28.K28Q015.datum001.root
  root1 := Elkies28.K28Q015.datum002.root
  root2 := Elkies28.K28Q015.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23418, by decide⟩ ⟨23419, by decide⟩ ⟨23420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137569) = [(23418, 2), (23419, 2), (23420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum001 (mem117 Elkies28.K28Q015.datum001 hm0) ⟨23418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum002 (mem117 Elkies28.K28Q015.datum002 hm1) ⟨23419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum003 (mem117 Elkies28.K28Q015.datum003 hm2) ⟨23420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137569

namespace Row137570
local instance : Fact (Nat.Prime 267431) := ⟨Elkies28.K28Q015.datum005.prime⟩
noncomputable def split : SplitData 267431 where
  t0 := Elkies28.K28Q015.datum005.translatedRoot
  t1 := Elkies28.K28Q015.datum006.translatedRoot
  t2 := Elkies28.K28Q015.datum007.translatedRoot
  exponent := Elkies28.K28Q015.datum005.exponent
  root0 := Elkies28.K28Q015.datum005.root
  root1 := Elkies28.K28Q015.datum006.root
  root2 := Elkies28.K28Q015.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23422, by decide⟩ ⟨23423, by decide⟩ ⟨23424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137570) = [(23422, 2), (23423, 2), (23424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum005 (mem117 Elkies28.K28Q015.datum005 hm0) ⟨23422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum006 (mem117 Elkies28.K28Q015.datum006 hm1) ⟨23423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum007 (mem117 Elkies28.K28Q015.datum007 hm2) ⟨23424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137570

namespace Row137571
local instance : Fact (Nat.Prime 267469) := ⟨Elkies28.K28Q015.datum009.prime⟩
noncomputable def split : SplitData 267469 where
  t0 := Elkies28.K28Q015.datum009.translatedRoot
  t1 := Elkies28.K28Q015.datum010.translatedRoot
  t2 := Elkies28.K28Q015.datum011.translatedRoot
  exponent := Elkies28.K28Q015.datum009.exponent
  root0 := Elkies28.K28Q015.datum009.root
  root1 := Elkies28.K28Q015.datum010.root
  root2 := Elkies28.K28Q015.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23426, by decide⟩ ⟨23427, by decide⟩ ⟨23428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137571) = [(23426, 2), (23427, 2), (23428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum009 (mem117 Elkies28.K28Q015.datum009 hm0) ⟨23426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum010 (mem117 Elkies28.K28Q015.datum010 hm1) ⟨23427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum011 (mem117 Elkies28.K28Q015.datum011 hm2) ⟨23428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137571

namespace Row137572
local instance : Fact (Nat.Prime 267481) := ⟨Elkies28.K28Q015.datum013.prime⟩
noncomputable def split : SplitData 267481 where
  t0 := Elkies28.K28Q015.datum013.translatedRoot
  t1 := Elkies28.K28Q015.datum014.translatedRoot
  t2 := Elkies28.K28Q015.datum015.translatedRoot
  exponent := Elkies28.K28Q015.datum013.exponent
  root0 := Elkies28.K28Q015.datum013.root
  root1 := Elkies28.K28Q015.datum014.root
  root2 := Elkies28.K28Q015.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23430, by decide⟩ ⟨23431, by decide⟩ ⟨23432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137572) = [(23430, 2), (23431, 2), (23432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum013 (mem117 Elkies28.K28Q015.datum013 hm0) ⟨23430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum014 (mem117 Elkies28.K28Q015.datum014 hm1) ⟨23431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum015 (mem117 Elkies28.K28Q015.datum015 hm2) ⟨23432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137572

namespace Row137573
local instance : Fact (Nat.Prime 267521) := ⟨Elkies28.K28Q015.datum018.prime⟩
noncomputable def split : SplitData 267521 where
  t0 := Elkies28.K28Q015.datum018.translatedRoot
  t1 := Elkies28.K28Q015.datum019.translatedRoot
  t2 := Elkies28.K28Q015.datum020.translatedRoot
  exponent := Elkies28.K28Q015.datum018.exponent
  root0 := Elkies28.K28Q015.datum018.root
  root1 := Elkies28.K28Q015.datum019.root
  root2 := Elkies28.K28Q015.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23435, by decide⟩ ⟨23436, by decide⟩ ⟨23437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137573) = [(23435, 2), (23436, 2), (23437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum018 (mem117 Elkies28.K28Q015.datum018 hm0) ⟨23435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum019 (mem117 Elkies28.K28Q015.datum019 hm1) ⟨23436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum020 (mem117 Elkies28.K28Q015.datum020 hm2) ⟨23437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137573

namespace Row137574
local instance : Fact (Nat.Prime 267581) := ⟨Elkies28.K28Q015.datum023.prime⟩
noncomputable def split : SplitData 267581 where
  t0 := Elkies28.K28Q015.datum023.translatedRoot
  t1 := Elkies28.K28Q015.datum024.translatedRoot
  t2 := Elkies28.K28Q015.datum025.translatedRoot
  exponent := Elkies28.K28Q015.datum023.exponent
  root0 := Elkies28.K28Q015.datum023.root
  root1 := Elkies28.K28Q015.datum024.root
  root2 := Elkies28.K28Q015.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23440, by decide⟩ ⟨23441, by decide⟩ ⟨23442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137574) = [(23440, 2), (23441, 2), (23442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum023 (mem117 Elkies28.K28Q015.datum023 hm0) ⟨23440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum024 (mem117 Elkies28.K28Q015.datum024 hm1) ⟨23441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum025 (mem117 Elkies28.K28Q015.datum025 hm2) ⟨23442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137574

namespace Row137575
local instance : Fact (Nat.Prime 267587) := ⟨Elkies28.K28Q015.datum026.prime⟩
noncomputable def split : SplitData 267587 where
  t0 := Elkies28.K28Q015.datum026.translatedRoot
  t1 := Elkies28.K28Q015.datum027.translatedRoot
  t2 := Elkies28.K28Q015.datum028.translatedRoot
  exponent := Elkies28.K28Q015.datum026.exponent
  root0 := Elkies28.K28Q015.datum026.root
  root1 := Elkies28.K28Q015.datum027.root
  root2 := Elkies28.K28Q015.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23443, by decide⟩ ⟨23444, by decide⟩ ⟨23445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137575) = [(23443, 2), (23444, 2), (23445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum026 (mem117 Elkies28.K28Q015.datum026 hm0) ⟨23443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum027 (mem117 Elkies28.K28Q015.datum027 hm1) ⟨23444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum028 (mem117 Elkies28.K28Q015.datum028 hm2) ⟨23445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137575

namespace Row137576
local instance : Fact (Nat.Prime 267613) := ⟨Elkies28.K28Q015.datum031.prime⟩
noncomputable def split : SplitData 267613 where
  t0 := Elkies28.K28Q015.datum031.translatedRoot
  t1 := Elkies28.K28Q015.datum032.translatedRoot
  t2 := Elkies28.K28Q015.datum033.translatedRoot
  exponent := Elkies28.K28Q015.datum031.exponent
  root0 := Elkies28.K28Q015.datum031.root
  root1 := Elkies28.K28Q015.datum032.root
  root2 := Elkies28.K28Q015.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23448, by decide⟩ ⟨23449, by decide⟩ ⟨23450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137576) = [(23448, 2), (23449, 2), (23450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum031 (mem117 Elkies28.K28Q015.datum031 hm0) ⟨23448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum032 (mem117 Elkies28.K28Q015.datum032 hm1) ⟨23449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum033 (mem117 Elkies28.K28Q015.datum033 hm2) ⟨23450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137576

namespace Row137577
local instance : Fact (Nat.Prime 267667) := ⟨Elkies28.K28Q015.datum038.prime⟩
noncomputable def split : SplitData 267667 where
  t0 := Elkies28.K28Q015.datum038.translatedRoot
  t1 := Elkies28.K28Q015.datum039.translatedRoot
  t2 := Elkies28.K28Q015.datum040.translatedRoot
  exponent := Elkies28.K28Q015.datum038.exponent
  root0 := Elkies28.K28Q015.datum038.root
  root1 := Elkies28.K28Q015.datum039.root
  root2 := Elkies28.K28Q015.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23455, by decide⟩ ⟨23456, by decide⟩ ⟨23457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137577) = [(23455, 2), (23456, 2), (23457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum038 (mem117 Elkies28.K28Q015.datum038 hm0) ⟨23455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum039 (mem117 Elkies28.K28Q015.datum039 hm1) ⟨23456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum040 (mem117 Elkies28.K28Q015.datum040 hm2) ⟨23457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137577

namespace Row137578
local instance : Fact (Nat.Prime 267679) := ⟨Elkies28.K28Q015.datum042.prime⟩
noncomputable def split : SplitData 267679 where
  t0 := Elkies28.K28Q015.datum042.translatedRoot
  t1 := Elkies28.K28Q015.datum043.translatedRoot
  t2 := Elkies28.K28Q015.datum044.translatedRoot
  exponent := Elkies28.K28Q015.datum042.exponent
  root0 := Elkies28.K28Q015.datum042.root
  root1 := Elkies28.K28Q015.datum043.root
  root2 := Elkies28.K28Q015.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23459, by decide⟩ ⟨23460, by decide⟩ ⟨23461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137578) = [(23459, 2), (23460, 2), (23461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum042 (mem117 Elkies28.K28Q015.datum042 hm0) ⟨23459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum043 (mem117 Elkies28.K28Q015.datum043 hm1) ⟨23460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum044 (mem117 Elkies28.K28Q015.datum044 hm2) ⟨23461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137578

namespace Row137579
local instance : Fact (Nat.Prime 267781) := ⟨Elkies28.K28Q015.datum049.prime⟩
noncomputable def split : SplitData 267781 where
  t0 := Elkies28.K28Q015.datum049.translatedRoot
  t1 := Elkies28.K28Q015.datum050.translatedRoot
  t2 := Elkies28.K28Q015.datum051.translatedRoot
  exponent := Elkies28.K28Q015.datum049.exponent
  root0 := Elkies28.K28Q015.datum049.root
  root1 := Elkies28.K28Q015.datum050.root
  root2 := Elkies28.K28Q015.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23466, by decide⟩ ⟨23467, by decide⟩ ⟨23468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137579) = [(23466, 2), (23467, 2), (23468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum049 (mem117 Elkies28.K28Q015.datum049 hm0) ⟨23466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum050 (mem117 Elkies28.K28Q015.datum050 hm1) ⟨23467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum051 (mem117 Elkies28.K28Q015.datum051 hm2) ⟨23468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137579

namespace Row137580
local instance : Fact (Nat.Prime 267829) := ⟨Elkies28.K28Q015.datum054.prime⟩
noncomputable def split : SplitData 267829 where
  t0 := Elkies28.K28Q015.datum054.translatedRoot
  t1 := Elkies28.K28Q015.datum055.translatedRoot
  t2 := Elkies28.K28Q015.datum056.translatedRoot
  exponent := Elkies28.K28Q015.datum054.exponent
  root0 := Elkies28.K28Q015.datum054.root
  root1 := Elkies28.K28Q015.datum055.root
  root2 := Elkies28.K28Q015.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23471, by decide⟩ ⟨23472, by decide⟩ ⟨23473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137580) = [(23471, 2), (23472, 2), (23473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum054 (mem117 Elkies28.K28Q015.datum054 hm0) ⟨23471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum055 (mem117 Elkies28.K28Q015.datum055 hm1) ⟨23472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum056 (mem117 Elkies28.K28Q015.datum056 hm2) ⟨23473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137580

namespace Row137581
local instance : Fact (Nat.Prime 267887) := ⟨Elkies28.K28Q015.datum060.prime⟩
noncomputable def split : SplitData 267887 where
  t0 := Elkies28.K28Q015.datum060.translatedRoot
  t1 := Elkies28.K28Q015.datum061.translatedRoot
  t2 := Elkies28.K28Q015.datum062.translatedRoot
  exponent := Elkies28.K28Q015.datum060.exponent
  root0 := Elkies28.K28Q015.datum060.root
  root1 := Elkies28.K28Q015.datum061.root
  root2 := Elkies28.K28Q015.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23477, by decide⟩ ⟨23478, by decide⟩ ⟨23479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137581) = [(23477, 2), (23478, 2), (23479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum060 (mem117 Elkies28.K28Q015.datum060 hm0) ⟨23477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum061 (mem117 Elkies28.K28Q015.datum061 hm1) ⟨23478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum062 (mem117 Elkies28.K28Q015.datum062 hm2) ⟨23479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137581

namespace Row137582
local instance : Fact (Nat.Prime 267899) := ⟨Elkies28.K28Q015.datum064.prime⟩
noncomputable def split : SplitData 267899 where
  t0 := Elkies28.K28Q015.datum064.translatedRoot
  t1 := Elkies28.K28Q015.datum065.translatedRoot
  t2 := Elkies28.K28Q015.datum066.translatedRoot
  exponent := Elkies28.K28Q015.datum064.exponent
  root0 := Elkies28.K28Q015.datum064.root
  root1 := Elkies28.K28Q015.datum065.root
  root2 := Elkies28.K28Q015.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23481, by decide⟩ ⟨23482, by decide⟩ ⟨23483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137582) = [(23481, 2), (23482, 2), (23483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum064 (mem117 Elkies28.K28Q015.datum064 hm0) ⟨23481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum065 (mem117 Elkies28.K28Q015.datum065 hm1) ⟨23482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum066 (mem117 Elkies28.K28Q015.datum066 hm2) ⟨23483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137582

namespace Row137583
local instance : Fact (Nat.Prime 267959) := ⟨Elkies28.K28Q015.datum070.prime⟩
noncomputable def split : SplitData 267959 where
  t0 := Elkies28.K28Q015.datum070.translatedRoot
  t1 := Elkies28.K28Q015.datum071.translatedRoot
  t2 := Elkies28.K28Q015.datum072.translatedRoot
  exponent := Elkies28.K28Q015.datum070.exponent
  root0 := Elkies28.K28Q015.datum070.root
  root1 := Elkies28.K28Q015.datum071.root
  root2 := Elkies28.K28Q015.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23487, by decide⟩ ⟨23488, by decide⟩ ⟨23489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137583) = [(23487, 2), (23488, 2), (23489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum070 (mem117 Elkies28.K28Q015.datum070 hm0) ⟨23487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum071 (mem117 Elkies28.K28Q015.datum071 hm1) ⟨23488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum072 (mem117 Elkies28.K28Q015.datum072 hm2) ⟨23489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137583

namespace Row137584
local instance : Fact (Nat.Prime 268487) := ⟨Elkies28.K28Q015.datum093.prime⟩
noncomputable def split : SplitData 268487 where
  t0 := Elkies28.K28Q015.datum093.translatedRoot
  t1 := Elkies28.K28Q015.datum094.translatedRoot
  t2 := Elkies28.K28Q015.datum095.translatedRoot
  exponent := Elkies28.K28Q015.datum093.exponent
  root0 := Elkies28.K28Q015.datum093.root
  root1 := Elkies28.K28Q015.datum094.root
  root2 := Elkies28.K28Q015.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23510, by decide⟩ ⟨23511, by decide⟩ ⟨23512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137584) = [(23510, 2), (23511, 2), (23512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum093 (mem117 Elkies28.K28Q015.datum093 hm0) ⟨23510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum094 (mem117 Elkies28.K28Q015.datum094 hm1) ⟨23511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum095 (mem117 Elkies28.K28Q015.datum095 hm2) ⟨23512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137584

namespace Row137585
local instance : Fact (Nat.Prime 268643) := ⟨Elkies28.K28Q015.datum105.prime⟩
noncomputable def split : SplitData 268643 where
  t0 := Elkies28.K28Q015.datum105.translatedRoot
  t1 := Elkies28.K28Q015.datum106.translatedRoot
  t2 := Elkies28.K28Q015.datum107.translatedRoot
  exponent := Elkies28.K28Q015.datum105.exponent
  root0 := Elkies28.K28Q015.datum105.root
  root1 := Elkies28.K28Q015.datum106.root
  root2 := Elkies28.K28Q015.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23522, by decide⟩ ⟨23523, by decide⟩ ⟨23524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137585) = [(23522, 2), (23523, 2), (23524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum105 (mem117 Elkies28.K28Q015.datum105 hm0) ⟨23522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum106 (mem117 Elkies28.K28Q015.datum106 hm1) ⟨23523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum107 (mem117 Elkies28.K28Q015.datum107 hm2) ⟨23524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137585

namespace Row137586
local instance : Fact (Nat.Prime 268693) := ⟨Elkies28.K28Q015.datum109.prime⟩
noncomputable def split : SplitData 268693 where
  t0 := Elkies28.K28Q015.datum109.translatedRoot
  t1 := Elkies28.K28Q015.datum110.translatedRoot
  t2 := Elkies28.K28Q015.datum111.translatedRoot
  exponent := Elkies28.K28Q015.datum109.exponent
  root0 := Elkies28.K28Q015.datum109.root
  root1 := Elkies28.K28Q015.datum110.root
  root2 := Elkies28.K28Q015.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23526, by decide⟩ ⟨23527, by decide⟩ ⟨23528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137586) = [(23526, 2), (23527, 2), (23528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum109 (mem117 Elkies28.K28Q015.datum109 hm0) ⟨23526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum110 (mem117 Elkies28.K28Q015.datum110 hm1) ⟨23527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum111 (mem117 Elkies28.K28Q015.datum111 hm2) ⟨23528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137586

namespace Row137587
local instance : Fact (Nat.Prime 268733) := ⟨Elkies28.K28Q015.datum113.prime⟩
noncomputable def split : SplitData 268733 where
  t0 := Elkies28.K28Q015.datum113.translatedRoot
  t1 := Elkies28.K28Q015.datum114.translatedRoot
  t2 := Elkies28.K28Q015.datum115.translatedRoot
  exponent := Elkies28.K28Q015.datum113.exponent
  root0 := Elkies28.K28Q015.datum113.root
  root1 := Elkies28.K28Q015.datum114.root
  root2 := Elkies28.K28Q015.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23530, by decide⟩ ⟨23531, by decide⟩ ⟨23532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137587) = [(23530, 2), (23531, 2), (23532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum113 (mem117 Elkies28.K28Q015.datum113 hm0) ⟨23530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum114 (mem117 Elkies28.K28Q015.datum114 hm1) ⟨23531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum115 (mem117 Elkies28.K28Q015.datum115 hm2) ⟨23532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137587

namespace Row137588
local instance : Fact (Nat.Prime 268747) := ⟨Elkies28.K28Q015.datum116.prime⟩
noncomputable def split : SplitData 268747 where
  t0 := Elkies28.K28Q015.datum116.translatedRoot
  t1 := Elkies28.K28Q015.datum117.translatedRoot
  t2 := Elkies28.K28Q015.datum118.translatedRoot
  exponent := Elkies28.K28Q015.datum116.exponent
  root0 := Elkies28.K28Q015.datum116.root
  root1 := Elkies28.K28Q015.datum117.root
  root2 := Elkies28.K28Q015.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23533, by decide⟩ ⟨23534, by decide⟩ ⟨23535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137588) = [(23533, 2), (23534, 2), (23535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum116 (mem117 Elkies28.K28Q015.datum116 hm0) ⟨23533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum117 (mem117 Elkies28.K28Q015.datum117 hm1) ⟨23534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum118 (mem117 Elkies28.K28Q015.datum118 hm2) ⟨23535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137588

namespace Row137589
local instance : Fact (Nat.Prime 268789) := ⟨Elkies28.K28Q015.datum125.prime⟩
noncomputable def split : SplitData 268789 where
  t0 := Elkies28.K28Q015.datum125.translatedRoot
  t1 := Elkies28.K28Q015.datum126.translatedRoot
  t2 := Elkies28.K28Q015.datum127.translatedRoot
  exponent := Elkies28.K28Q015.datum125.exponent
  root0 := Elkies28.K28Q015.datum125.root
  root1 := Elkies28.K28Q015.datum126.root
  root2 := Elkies28.K28Q015.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23542, by decide⟩ ⟨23543, by decide⟩ ⟨23544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137589) = [(23542, 2), (23543, 2), (23544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum125 (mem117 Elkies28.K28Q015.datum125 hm0) ⟨23542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum126 (mem117 Elkies28.K28Q015.datum126 hm1) ⟨23543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum127 (mem117 Elkies28.K28Q015.datum127 hm2) ⟨23544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137589

namespace Row137590
local instance : Fact (Nat.Prime 268883) := ⟨Elkies28.K28Q015.datum134.prime⟩
noncomputable def split : SplitData 268883 where
  t0 := Elkies28.K28Q015.datum134.translatedRoot
  t1 := Elkies28.K28Q015.datum135.translatedRoot
  t2 := Elkies28.K28Q015.datum136.translatedRoot
  exponent := Elkies28.K28Q015.datum134.exponent
  root0 := Elkies28.K28Q015.datum134.root
  root1 := Elkies28.K28Q015.datum135.root
  root2 := Elkies28.K28Q015.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23551, by decide⟩ ⟨23552, by decide⟩ ⟨23553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137590) = [(23551, 2), (23552, 2), (23553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum134 (mem117 Elkies28.K28Q015.datum134 hm0) ⟨23551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum135 (mem117 Elkies28.K28Q015.datum135 hm1) ⟨23552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum136 (mem117 Elkies28.K28Q015.datum136 hm2) ⟨23553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137590

namespace Row137591
local instance : Fact (Nat.Prime 268997) := ⟨Elkies28.K28Q015.datum144.prime⟩
noncomputable def split : SplitData 268997 where
  t0 := Elkies28.K28Q015.datum144.translatedRoot
  t1 := Elkies28.K28Q015.datum145.translatedRoot
  t2 := Elkies28.K28Q015.datum146.translatedRoot
  exponent := Elkies28.K28Q015.datum144.exponent
  root0 := Elkies28.K28Q015.datum144.root
  root1 := Elkies28.K28Q015.datum145.root
  root2 := Elkies28.K28Q015.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23561, by decide⟩ ⟨23562, by decide⟩ ⟨23563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137591) = [(23561, 2), (23562, 2), (23563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum144 (mem117 Elkies28.K28Q015.datum144 hm0) ⟨23561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum145 (mem117 Elkies28.K28Q015.datum145 hm1) ⟨23562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum146 (mem117 Elkies28.K28Q015.datum146 hm2) ⟨23563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137591

namespace Row137592
local instance : Fact (Nat.Prime 269063) := ⟨Elkies28.K28Q015.datum150.prime⟩
noncomputable def split : SplitData 269063 where
  t0 := Elkies28.K28Q015.datum150.translatedRoot
  t1 := Elkies28.K28Q015.datum151.translatedRoot
  t2 := Elkies28.K28Q015.datum152.translatedRoot
  exponent := Elkies28.K28Q015.datum150.exponent
  root0 := Elkies28.K28Q015.datum150.root
  root1 := Elkies28.K28Q015.datum151.root
  root2 := Elkies28.K28Q015.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23567, by decide⟩ ⟨23568, by decide⟩ ⟨23569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137592) = [(23567, 2), (23568, 2), (23569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum150 (mem117 Elkies28.K28Q015.datum150 hm0) ⟨23567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum151 (mem117 Elkies28.K28Q015.datum151 hm1) ⟨23568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum152 (mem117 Elkies28.K28Q015.datum152 hm2) ⟨23569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137592

namespace Row137593
local instance : Fact (Nat.Prime 269069) := ⟨Elkies28.K28Q015.datum153.prime⟩
noncomputable def split : SplitData 269069 where
  t0 := Elkies28.K28Q015.datum153.translatedRoot
  t1 := Elkies28.K28Q015.datum154.translatedRoot
  t2 := Elkies28.K28Q015.datum155.translatedRoot
  exponent := Elkies28.K28Q015.datum153.exponent
  root0 := Elkies28.K28Q015.datum153.root
  root1 := Elkies28.K28Q015.datum154.root
  root2 := Elkies28.K28Q015.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23570, by decide⟩ ⟨23571, by decide⟩ ⟨23572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137593) = [(23570, 2), (23571, 2), (23572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum153 (mem117 Elkies28.K28Q015.datum153 hm0) ⟨23570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum154 (mem117 Elkies28.K28Q015.datum154 hm1) ⟨23571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum155 (mem117 Elkies28.K28Q015.datum155 hm2) ⟨23572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137593

namespace Row137594
local instance : Fact (Nat.Prime 269141) := ⟨Elkies28.K28Q015.datum158.prime⟩
noncomputable def split : SplitData 269141 where
  t0 := Elkies28.K28Q015.datum158.translatedRoot
  t1 := Elkies28.K28Q015.datum159.translatedRoot
  t2 := Elkies28.K28Q015.datum160.translatedRoot
  exponent := Elkies28.K28Q015.datum158.exponent
  root0 := Elkies28.K28Q015.datum158.root
  root1 := Elkies28.K28Q015.datum159.root
  root2 := Elkies28.K28Q015.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23575, by decide⟩ ⟨23576, by decide⟩ ⟨23577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137594) = [(23575, 2), (23576, 2), (23577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum158 (mem117 Elkies28.K28Q015.datum158 hm0) ⟨23575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum159 (mem117 Elkies28.K28Q015.datum159 hm1) ⟨23576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum160 (mem117 Elkies28.K28Q015.datum160 hm2) ⟨23577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137594

namespace Row137595
local instance : Fact (Nat.Prime 269177) := ⟨Elkies28.K28Q015.datum161.prime⟩
noncomputable def split : SplitData 269177 where
  t0 := Elkies28.K28Q015.datum161.translatedRoot
  t1 := Elkies28.K28Q015.datum162.translatedRoot
  t2 := Elkies28.K28Q015.datum163.translatedRoot
  exponent := Elkies28.K28Q015.datum161.exponent
  root0 := Elkies28.K28Q015.datum161.root
  root1 := Elkies28.K28Q015.datum162.root
  root2 := Elkies28.K28Q015.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23578, by decide⟩ ⟨23579, by decide⟩ ⟨23580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137595) = [(23578, 2), (23579, 2), (23580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum161 (mem117 Elkies28.K28Q015.datum161 hm0) ⟨23578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum162 (mem117 Elkies28.K28Q015.datum162 hm1) ⟨23579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum163 (mem117 Elkies28.K28Q015.datum163 hm2) ⟨23580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137595

namespace Row137596
local instance : Fact (Nat.Prime 269179) := ⟨Elkies28.K28Q015.datum164.prime⟩
noncomputable def split : SplitData 269179 where
  t0 := Elkies28.K28Q015.datum164.translatedRoot
  t1 := Elkies28.K28Q015.datum165.translatedRoot
  t2 := Elkies28.K28Q015.datum166.translatedRoot
  exponent := Elkies28.K28Q015.datum164.exponent
  root0 := Elkies28.K28Q015.datum164.root
  root1 := Elkies28.K28Q015.datum165.root
  root2 := Elkies28.K28Q015.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23581, by decide⟩ ⟨23582, by decide⟩ ⟨23583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137596) = [(23581, 2), (23582, 2), (23583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum164 (mem117 Elkies28.K28Q015.datum164 hm0) ⟨23581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum165 (mem117 Elkies28.K28Q015.datum165 hm1) ⟨23582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum166 (mem117 Elkies28.K28Q015.datum166 hm2) ⟨23583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137596

namespace Row137597
local instance : Fact (Nat.Prime 269189) := ⟨Elkies28.K28Q015.datum168.prime⟩
noncomputable def split : SplitData 269189 where
  t0 := Elkies28.K28Q015.datum168.translatedRoot
  t1 := Elkies28.K28Q015.datum169.translatedRoot
  t2 := Elkies28.K28Q015.datum170.translatedRoot
  exponent := Elkies28.K28Q015.datum168.exponent
  root0 := Elkies28.K28Q015.datum168.root
  root1 := Elkies28.K28Q015.datum169.root
  root2 := Elkies28.K28Q015.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23585, by decide⟩ ⟨23586, by decide⟩ ⟨23587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137597) = [(23585, 2), (23586, 2), (23587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum168 (mem117 Elkies28.K28Q015.datum168 hm0) ⟨23585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum169 (mem117 Elkies28.K28Q015.datum169 hm1) ⟨23586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum170 (mem117 Elkies28.K28Q015.datum170 hm2) ⟨23587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137597

namespace Row137598
local instance : Fact (Nat.Prime 269209) := ⟨Elkies28.K28Q015.datum172.prime⟩
noncomputable def split : SplitData 269209 where
  t0 := Elkies28.K28Q015.datum172.translatedRoot
  t1 := Elkies28.K28Q015.datum173.translatedRoot
  t2 := Elkies28.K28Q015.datum174.translatedRoot
  exponent := Elkies28.K28Q015.datum172.exponent
  root0 := Elkies28.K28Q015.datum172.root
  root1 := Elkies28.K28Q015.datum173.root
  root2 := Elkies28.K28Q015.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23589, by decide⟩ ⟨23590, by decide⟩ ⟨23591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137598) = [(23589, 2), (23590, 2), (23591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ Elkies28.K28C117.rawData := by simp [Elkies28.K28C117.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum172 (mem117 Elkies28.K28Q015.datum172 hm0) ⟨23589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum173 (mem117 Elkies28.K28Q015.datum173 hm1) ⟨23590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum174 (mem117 Elkies28.K28Q015.datum174 hm2) ⟨23591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137598

namespace Row137599
local instance : Fact (Nat.Prime 269327) := ⟨Elkies28.K28Q015.datum183.prime⟩
noncomputable def split : SplitData 269327 where
  t0 := Elkies28.K28Q015.datum183.translatedRoot
  t1 := Elkies28.K28Q015.datum184.translatedRoot
  t2 := Elkies28.K28Q015.datum185.translatedRoot
  exponent := Elkies28.K28Q015.datum183.exponent
  root0 := Elkies28.K28Q015.datum183.root
  root1 := Elkies28.K28Q015.datum184.root
  root2 := Elkies28.K28Q015.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23600, by decide⟩ ⟨23601, by decide⟩ ⟨23602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137599) = [(23600, 2), (23601, 2), (23602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum183 (mem118 Elkies28.K28Q015.datum183 hm0) ⟨23600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum184 (mem118 Elkies28.K28Q015.datum184 hm1) ⟨23601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum185 (mem118 Elkies28.K28Q015.datum185 hm2) ⟨23602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137599

namespace Row137600
local instance : Fact (Nat.Prime 269387) := ⟨Elkies28.K28Q015.datum188.prime⟩
noncomputable def split : SplitData 269387 where
  t0 := Elkies28.K28Q015.datum188.translatedRoot
  t1 := Elkies28.K28Q015.datum189.translatedRoot
  t2 := Elkies28.K28Q015.datum190.translatedRoot
  exponent := Elkies28.K28Q015.datum188.exponent
  root0 := Elkies28.K28Q015.datum188.root
  root1 := Elkies28.K28Q015.datum189.root
  root2 := Elkies28.K28Q015.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23605, by decide⟩ ⟨23606, by decide⟩ ⟨23607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137600) = [(23605, 2), (23606, 2), (23607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum188 (mem118 Elkies28.K28Q015.datum188 hm0) ⟨23605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum189 (mem118 Elkies28.K28Q015.datum189 hm1) ⟨23606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum190 (mem118 Elkies28.K28Q015.datum190 hm2) ⟨23607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137600

namespace Row137601
local instance : Fact (Nat.Prime 269393) := ⟨Elkies28.K28Q015.datum192.prime⟩
noncomputable def split : SplitData 269393 where
  t0 := Elkies28.K28Q015.datum192.translatedRoot
  t1 := Elkies28.K28Q015.datum193.translatedRoot
  t2 := Elkies28.K28Q015.datum194.translatedRoot
  exponent := Elkies28.K28Q015.datum192.exponent
  root0 := Elkies28.K28Q015.datum192.root
  root1 := Elkies28.K28Q015.datum193.root
  root2 := Elkies28.K28Q015.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23609, by decide⟩ ⟨23610, by decide⟩ ⟨23611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137601) = [(23609, 2), (23610, 2), (23611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum192 (mem118 Elkies28.K28Q015.datum192 hm0) ⟨23609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum193 (mem118 Elkies28.K28Q015.datum193 hm1) ⟨23610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum194 (mem118 Elkies28.K28Q015.datum194 hm2) ⟨23611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137601

namespace Row137602
local instance : Fact (Nat.Prime 269513) := ⟨Elkies28.K28Q015.datum198.prime⟩
noncomputable def split : SplitData 269513 where
  t0 := Elkies28.K28Q015.datum198.translatedRoot
  t1 := Elkies28.K28Q015.datum199.translatedRoot
  t2 := Elkies28.K28Q015.datum200.translatedRoot
  exponent := Elkies28.K28Q015.datum198.exponent
  root0 := Elkies28.K28Q015.datum198.root
  root1 := Elkies28.K28Q015.datum199.root
  root2 := Elkies28.K28Q015.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23615, by decide⟩ ⟨23616, by decide⟩ ⟨23617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137602) = [(23615, 2), (23616, 2), (23617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum198 (mem118 Elkies28.K28Q015.datum198 hm0) ⟨23615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum199 (mem118 Elkies28.K28Q015.datum199 hm1) ⟨23616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum200 (mem118 Elkies28.K28Q015.datum200 hm2) ⟨23617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137602

namespace Row137603
local instance : Fact (Nat.Prime 269519) := ⟨Elkies28.K28Q015.datum201.prime⟩
noncomputable def split : SplitData 269519 where
  t0 := Elkies28.K28Q015.datum201.translatedRoot
  t1 := Elkies28.K28Q015.datum202.translatedRoot
  t2 := Elkies28.K28Q015.datum203.translatedRoot
  exponent := Elkies28.K28Q015.datum201.exponent
  root0 := Elkies28.K28Q015.datum201.root
  root1 := Elkies28.K28Q015.datum202.root
  root2 := Elkies28.K28Q015.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23618, by decide⟩ ⟨23619, by decide⟩ ⟨23620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137603) = [(23618, 2), (23619, 2), (23620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum201 (mem118 Elkies28.K28Q015.datum201 hm0) ⟨23618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum202 (mem118 Elkies28.K28Q015.datum202 hm1) ⟨23619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum203 (mem118 Elkies28.K28Q015.datum203 hm2) ⟨23620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137603

namespace Row137604
local instance : Fact (Nat.Prime 269527) := ⟨Elkies28.K28Q015.datum204.prime⟩
noncomputable def split : SplitData 269527 where
  t0 := Elkies28.K28Q015.datum204.translatedRoot
  t1 := Elkies28.K28Q015.datum205.translatedRoot
  t2 := Elkies28.K28Q015.datum206.translatedRoot
  exponent := Elkies28.K28Q015.datum204.exponent
  root0 := Elkies28.K28Q015.datum204.root
  root1 := Elkies28.K28Q015.datum205.root
  root2 := Elkies28.K28Q015.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23621, by decide⟩ ⟨23622, by decide⟩ ⟨23623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137604) = [(23621, 2), (23622, 2), (23623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum204 (mem118 Elkies28.K28Q015.datum204 hm0) ⟨23621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum205 (mem118 Elkies28.K28Q015.datum205 hm1) ⟨23622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum206 (mem118 Elkies28.K28Q015.datum206 hm2) ⟨23623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137604

namespace Row137605
local instance : Fact (Nat.Prime 269561) := ⟨Elkies28.K28Q015.datum208.prime⟩
noncomputable def split : SplitData 269561 where
  t0 := Elkies28.K28Q015.datum208.translatedRoot
  t1 := Elkies28.K28Q015.datum209.translatedRoot
  t2 := Elkies28.K28Q015.datum210.translatedRoot
  exponent := Elkies28.K28Q015.datum208.exponent
  root0 := Elkies28.K28Q015.datum208.root
  root1 := Elkies28.K28Q015.datum209.root
  root2 := Elkies28.K28Q015.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23625, by decide⟩ ⟨23626, by decide⟩ ⟨23627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137605) = [(23625, 2), (23626, 2), (23627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum208 (mem118 Elkies28.K28Q015.datum208 hm0) ⟨23625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum209 (mem118 Elkies28.K28Q015.datum209 hm1) ⟨23626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum210 (mem118 Elkies28.K28Q015.datum210 hm2) ⟨23627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137605

namespace Row137606
local instance : Fact (Nat.Prime 269617) := ⟨Elkies28.K28Q015.datum213.prime⟩
noncomputable def split : SplitData 269617 where
  t0 := Elkies28.K28Q015.datum213.translatedRoot
  t1 := Elkies28.K28Q015.datum214.translatedRoot
  t2 := Elkies28.K28Q015.datum215.translatedRoot
  exponent := Elkies28.K28Q015.datum213.exponent
  root0 := Elkies28.K28Q015.datum213.root
  root1 := Elkies28.K28Q015.datum214.root
  root2 := Elkies28.K28Q015.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23630, by decide⟩ ⟨23631, by decide⟩ ⟨23632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137606) = [(23630, 2), (23631, 2), (23632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum213 (mem118 Elkies28.K28Q015.datum213 hm0) ⟨23630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum214 (mem118 Elkies28.K28Q015.datum214 hm1) ⟨23631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum215 (mem118 Elkies28.K28Q015.datum215 hm2) ⟨23632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137606

namespace Row137607
local instance : Fact (Nat.Prime 269701) := ⟨Elkies28.K28Q015.datum217.prime⟩
noncomputable def split : SplitData 269701 where
  t0 := Elkies28.K28Q015.datum217.translatedRoot
  t1 := Elkies28.K28Q015.datum218.translatedRoot
  t2 := Elkies28.K28Q015.datum219.translatedRoot
  exponent := Elkies28.K28Q015.datum217.exponent
  root0 := Elkies28.K28Q015.datum217.root
  root1 := Elkies28.K28Q015.datum218.root
  root2 := Elkies28.K28Q015.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23634, by decide⟩ ⟨23635, by decide⟩ ⟨23636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137607) = [(23634, 2), (23635, 2), (23636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum217 (mem118 Elkies28.K28Q015.datum217 hm0) ⟨23634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum218 (mem118 Elkies28.K28Q015.datum218 hm1) ⟨23635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum219 (mem118 Elkies28.K28Q015.datum219 hm2) ⟨23636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137607

namespace Row137608
local instance : Fact (Nat.Prime 269947) := ⟨Elkies28.K28Q015.datum231.prime⟩
noncomputable def split : SplitData 269947 where
  t0 := Elkies28.K28Q015.datum231.translatedRoot
  t1 := Elkies28.K28Q015.datum232.translatedRoot
  t2 := Elkies28.K28Q015.datum233.translatedRoot
  exponent := Elkies28.K28Q015.datum231.exponent
  root0 := Elkies28.K28Q015.datum231.root
  root1 := Elkies28.K28Q015.datum232.root
  root2 := Elkies28.K28Q015.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23648, by decide⟩ ⟨23649, by decide⟩ ⟨23650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137608) = [(23648, 2), (23649, 2), (23650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum231 (mem118 Elkies28.K28Q015.datum231 hm0) ⟨23648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum232 (mem118 Elkies28.K28Q015.datum232 hm1) ⟨23649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum233 (mem118 Elkies28.K28Q015.datum233 hm2) ⟨23650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137608

namespace Row137609
local instance : Fact (Nat.Prime 269953) := ⟨Elkies28.K28Q015.datum234.prime⟩
noncomputable def split : SplitData 269953 where
  t0 := Elkies28.K28Q015.datum234.translatedRoot
  t1 := Elkies28.K28Q015.datum235.translatedRoot
  t2 := Elkies28.K28Q015.datum236.translatedRoot
  exponent := Elkies28.K28Q015.datum234.exponent
  root0 := Elkies28.K28Q015.datum234.root
  root1 := Elkies28.K28Q015.datum235.root
  root2 := Elkies28.K28Q015.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23651, by decide⟩ ⟨23652, by decide⟩ ⟨23653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137609) = [(23651, 2), (23652, 2), (23653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum234 (mem118 Elkies28.K28Q015.datum234 hm0) ⟨23651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum235 (mem118 Elkies28.K28Q015.datum235 hm1) ⟨23652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum236 (mem118 Elkies28.K28Q015.datum236 hm2) ⟨23653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137609

namespace Row137610
local instance : Fact (Nat.Prime 270071) := ⟨Elkies28.K28Q015.datum243.prime⟩
noncomputable def split : SplitData 270071 where
  t0 := Elkies28.K28Q015.datum243.translatedRoot
  t1 := Elkies28.K28Q015.datum244.translatedRoot
  t2 := Elkies28.K28Q015.datum245.translatedRoot
  exponent := Elkies28.K28Q015.datum243.exponent
  root0 := Elkies28.K28Q015.datum243.root
  root1 := Elkies28.K28Q015.datum244.root
  root2 := Elkies28.K28Q015.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23660, by decide⟩ ⟨23661, by decide⟩ ⟨23662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137610) = [(23660, 2), (23661, 2), (23662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum243 (mem118 Elkies28.K28Q015.datum243 hm0) ⟨23660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum244 (mem118 Elkies28.K28Q015.datum244 hm1) ⟨23661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum245 (mem118 Elkies28.K28Q015.datum245 hm2) ⟨23662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137610

namespace Row137611
local instance : Fact (Nat.Prime 270167) := ⟨Elkies28.K28Q015.datum251.prime⟩
noncomputable def split : SplitData 270167 where
  t0 := Elkies28.K28Q015.datum251.translatedRoot
  t1 := Elkies28.K28Q015.datum252.translatedRoot
  t2 := Elkies28.K28Q015.datum253.translatedRoot
  exponent := Elkies28.K28Q015.datum251.exponent
  root0 := Elkies28.K28Q015.datum251.root
  root1 := Elkies28.K28Q015.datum252.root
  root2 := Elkies28.K28Q015.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23668, by decide⟩ ⟨23669, by decide⟩ ⟨23670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137611) = [(23668, 2), (23669, 2), (23670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum251 (mem118 Elkies28.K28Q015.datum251 hm0) ⟨23668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum252 (mem118 Elkies28.K28Q015.datum252 hm1) ⟨23669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum253 (mem118 Elkies28.K28Q015.datum253 hm2) ⟨23670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137611

namespace Row137612
local instance : Fact (Nat.Prime 270191) := ⟨Elkies28.K28Q015.datum254.prime⟩
noncomputable def split : SplitData 270191 where
  t0 := Elkies28.K28Q015.datum254.translatedRoot
  t1 := Elkies28.K28Q015.datum255.translatedRoot
  t2 := Elkies28.K28Q015.datum256.translatedRoot
  exponent := Elkies28.K28Q015.datum254.exponent
  root0 := Elkies28.K28Q015.datum254.root
  root1 := Elkies28.K28Q015.datum255.root
  root2 := Elkies28.K28Q015.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23671, by decide⟩ ⟨23672, by decide⟩ ⟨23673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137612) = [(23671, 2), (23672, 2), (23673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum254 (mem118 Elkies28.K28Q015.datum254 hm0) ⟨23671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum255 (mem118 Elkies28.K28Q015.datum255 hm1) ⟨23672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum256 (mem118 Elkies28.K28Q015.datum256 hm2) ⟨23673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137612

namespace Row137613
local instance : Fact (Nat.Prime 270229) := ⟨Elkies28.K28Q015.datum259.prime⟩
noncomputable def split : SplitData 270229 where
  t0 := Elkies28.K28Q015.datum259.translatedRoot
  t1 := Elkies28.K28Q015.datum260.translatedRoot
  t2 := Elkies28.K28Q015.datum261.translatedRoot
  exponent := Elkies28.K28Q015.datum259.exponent
  root0 := Elkies28.K28Q015.datum259.root
  root1 := Elkies28.K28Q015.datum260.root
  root2 := Elkies28.K28Q015.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23676, by decide⟩ ⟨23677, by decide⟩ ⟨23678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137613) = [(23676, 2), (23677, 2), (23678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum259 (mem118 Elkies28.K28Q015.datum259 hm0) ⟨23676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum260 (mem118 Elkies28.K28Q015.datum260 hm1) ⟨23677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum261 (mem118 Elkies28.K28Q015.datum261 hm2) ⟨23678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137613

namespace Row137614
local instance : Fact (Nat.Prime 270271) := ⟨Elkies28.K28Q015.datum264.prime⟩
noncomputable def split : SplitData 270271 where
  t0 := Elkies28.K28Q015.datum264.translatedRoot
  t1 := Elkies28.K28Q015.datum265.translatedRoot
  t2 := Elkies28.K28Q015.datum266.translatedRoot
  exponent := Elkies28.K28Q015.datum264.exponent
  root0 := Elkies28.K28Q015.datum264.root
  root1 := Elkies28.K28Q015.datum265.root
  root2 := Elkies28.K28Q015.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23681, by decide⟩ ⟨23682, by decide⟩ ⟨23683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137614) = [(23681, 2), (23682, 2), (23683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum264 (mem118 Elkies28.K28Q015.datum264 hm0) ⟨23681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum265 (mem118 Elkies28.K28Q015.datum265 hm1) ⟨23682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum266 (mem118 Elkies28.K28Q015.datum266 hm2) ⟨23683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137614

namespace Row137615
local instance : Fact (Nat.Prime 270311) := ⟨Elkies28.K28Q015.datum269.prime⟩
noncomputable def split : SplitData 270311 where
  t0 := Elkies28.K28Q015.datum269.translatedRoot
  t1 := Elkies28.K28Q015.datum270.translatedRoot
  t2 := Elkies28.K28Q015.datum271.translatedRoot
  exponent := Elkies28.K28Q015.datum269.exponent
  root0 := Elkies28.K28Q015.datum269.root
  root1 := Elkies28.K28Q015.datum270.root
  root2 := Elkies28.K28Q015.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23686, by decide⟩ ⟨23687, by decide⟩ ⟨23688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137615) = [(23686, 2), (23687, 2), (23688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum269 (mem118 Elkies28.K28Q015.datum269 hm0) ⟨23686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum270 (mem118 Elkies28.K28Q015.datum270 hm1) ⟨23687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum271 (mem118 Elkies28.K28Q015.datum271 hm2) ⟨23688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137615

namespace Row137616
local instance : Fact (Nat.Prime 270451) := ⟨Elkies28.K28Q015.datum277.prime⟩
noncomputable def split : SplitData 270451 where
  t0 := Elkies28.K28Q015.datum277.translatedRoot
  t1 := Elkies28.K28Q015.datum278.translatedRoot
  t2 := Elkies28.K28Q015.datum279.translatedRoot
  exponent := Elkies28.K28Q015.datum277.exponent
  root0 := Elkies28.K28Q015.datum277.root
  root1 := Elkies28.K28Q015.datum278.root
  root2 := Elkies28.K28Q015.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23694, by decide⟩ ⟨23695, by decide⟩ ⟨23696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137616) = [(23694, 2), (23695, 2), (23696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum277 (mem118 Elkies28.K28Q015.datum277 hm0) ⟨23694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum278 (mem118 Elkies28.K28Q015.datum278 hm1) ⟨23695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum279 (mem118 Elkies28.K28Q015.datum279 hm2) ⟨23696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137616

namespace Row137617
local instance : Fact (Nat.Prime 270563) := ⟨Elkies28.K28Q015.datum284.prime⟩
noncomputable def split : SplitData 270563 where
  t0 := Elkies28.K28Q015.datum284.translatedRoot
  t1 := Elkies28.K28Q015.datum285.translatedRoot
  t2 := Elkies28.K28Q015.datum286.translatedRoot
  exponent := Elkies28.K28Q015.datum284.exponent
  root0 := Elkies28.K28Q015.datum284.root
  root1 := Elkies28.K28Q015.datum285.root
  root2 := Elkies28.K28Q015.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23701, by decide⟩ ⟨23702, by decide⟩ ⟨23703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137617) = [(23701, 2), (23702, 2), (23703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum284 (mem118 Elkies28.K28Q015.datum284 hm0) ⟨23701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum285 (mem118 Elkies28.K28Q015.datum285 hm1) ⟨23702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum286 (mem118 Elkies28.K28Q015.datum286 hm2) ⟨23703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137617

namespace Row137618
local instance : Fact (Nat.Prime 270583) := ⟨Elkies28.K28Q015.datum288.prime⟩
noncomputable def split : SplitData 270583 where
  t0 := Elkies28.K28Q015.datum288.translatedRoot
  t1 := Elkies28.K28Q015.datum289.translatedRoot
  t2 := Elkies28.K28Q015.datum290.translatedRoot
  exponent := Elkies28.K28Q015.datum288.exponent
  root0 := Elkies28.K28Q015.datum288.root
  root1 := Elkies28.K28Q015.datum289.root
  root2 := Elkies28.K28Q015.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23705, by decide⟩ ⟨23706, by decide⟩ ⟨23707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137618) = [(23705, 2), (23706, 2), (23707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum288 (mem118 Elkies28.K28Q015.datum288 hm0) ⟨23705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum289 (mem118 Elkies28.K28Q015.datum289 hm1) ⟨23706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum290 (mem118 Elkies28.K28Q015.datum290 hm2) ⟨23707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137618

namespace Row137619
local instance : Fact (Nat.Prime 270587) := ⟨Elkies28.K28Q015.datum291.prime⟩
noncomputable def split : SplitData 270587 where
  t0 := Elkies28.K28Q015.datum291.translatedRoot
  t1 := Elkies28.K28Q015.datum292.translatedRoot
  t2 := Elkies28.K28Q015.datum293.translatedRoot
  exponent := Elkies28.K28Q015.datum291.exponent
  root0 := Elkies28.K28Q015.datum291.root
  root1 := Elkies28.K28Q015.datum292.root
  root2 := Elkies28.K28Q015.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23708, by decide⟩ ⟨23709, by decide⟩ ⟨23710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137619) = [(23708, 2), (23709, 2), (23710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum291 (mem118 Elkies28.K28Q015.datum291 hm0) ⟨23708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum292 (mem118 Elkies28.K28Q015.datum292 hm1) ⟨23709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum293 (mem118 Elkies28.K28Q015.datum293 hm2) ⟨23710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137619

namespace Row137620
local instance : Fact (Nat.Prime 270659) := ⟨Elkies28.K28Q015.datum298.prime⟩
noncomputable def split : SplitData 270659 where
  t0 := Elkies28.K28Q015.datum298.translatedRoot
  t1 := Elkies28.K28Q015.datum299.translatedRoot
  t2 := Elkies28.K28Q015.datum300.translatedRoot
  exponent := Elkies28.K28Q015.datum298.exponent
  root0 := Elkies28.K28Q015.datum298.root
  root1 := Elkies28.K28Q015.datum299.root
  root2 := Elkies28.K28Q015.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23715, by decide⟩ ⟨23716, by decide⟩ ⟨23717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137620) = [(23715, 2), (23716, 2), (23717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum298 (mem118 Elkies28.K28Q015.datum298 hm0) ⟨23715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum299 (mem118 Elkies28.K28Q015.datum299 hm1) ⟨23716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum300 (mem118 Elkies28.K28Q015.datum300 hm2) ⟨23717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137620

namespace Row137621
local instance : Fact (Nat.Prime 270667) := ⟨Elkies28.K28Q015.datum301.prime⟩
noncomputable def split : SplitData 270667 where
  t0 := Elkies28.K28Q015.datum301.translatedRoot
  t1 := Elkies28.K28Q015.datum302.translatedRoot
  t2 := Elkies28.K28Q015.datum303.translatedRoot
  exponent := Elkies28.K28Q015.datum301.exponent
  root0 := Elkies28.K28Q015.datum301.root
  root1 := Elkies28.K28Q015.datum302.root
  root2 := Elkies28.K28Q015.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23718, by decide⟩ ⟨23719, by decide⟩ ⟨23720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137621) = [(23718, 2), (23719, 2), (23720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum301 (mem118 Elkies28.K28Q015.datum301 hm0) ⟨23718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum302 (mem118 Elkies28.K28Q015.datum302 hm1) ⟨23719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum303 (mem118 Elkies28.K28Q015.datum303 hm2) ⟨23720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137621

namespace Row137622
local instance : Fact (Nat.Prime 270679) := ⟨Elkies28.K28Q015.datum304.prime⟩
noncomputable def split : SplitData 270679 where
  t0 := Elkies28.K28Q015.datum304.translatedRoot
  t1 := Elkies28.K28Q015.datum305.translatedRoot
  t2 := Elkies28.K28Q015.datum306.translatedRoot
  exponent := Elkies28.K28Q015.datum304.exponent
  root0 := Elkies28.K28Q015.datum304.root
  root1 := Elkies28.K28Q015.datum305.root
  root2 := Elkies28.K28Q015.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23721, by decide⟩ ⟨23722, by decide⟩ ⟨23723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137622) = [(23721, 2), (23722, 2), (23723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum304 (mem118 Elkies28.K28Q015.datum304 hm0) ⟨23721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum305 (mem118 Elkies28.K28Q015.datum305 hm1) ⟨23722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum306 (mem118 Elkies28.K28Q015.datum306 hm2) ⟨23723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137622

namespace Row137623
local instance : Fact (Nat.Prime 270689) := ⟨Elkies28.K28Q015.datum307.prime⟩
noncomputable def split : SplitData 270689 where
  t0 := Elkies28.K28Q015.datum307.translatedRoot
  t1 := Elkies28.K28Q015.datum308.translatedRoot
  t2 := Elkies28.K28Q015.datum309.translatedRoot
  exponent := Elkies28.K28Q015.datum307.exponent
  root0 := Elkies28.K28Q015.datum307.root
  root1 := Elkies28.K28Q015.datum308.root
  root2 := Elkies28.K28Q015.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23724, by decide⟩ ⟨23725, by decide⟩ ⟨23726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137623) = [(23724, 2), (23725, 2), (23726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum307 (mem118 Elkies28.K28Q015.datum307 hm0) ⟨23724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum308 (mem118 Elkies28.K28Q015.datum308 hm1) ⟨23725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum309 (mem118 Elkies28.K28Q015.datum309 hm2) ⟨23726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137623

namespace Row137624
local instance : Fact (Nat.Prime 270719) := ⟨Elkies28.K28Q015.datum311.prime⟩
noncomputable def split : SplitData 270719 where
  t0 := Elkies28.K28Q015.datum311.translatedRoot
  t1 := Elkies28.K28Q015.datum312.translatedRoot
  t2 := Elkies28.K28Q015.datum313.translatedRoot
  exponent := Elkies28.K28Q015.datum311.exponent
  root0 := Elkies28.K28Q015.datum311.root
  root1 := Elkies28.K28Q015.datum312.root
  root2 := Elkies28.K28Q015.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23728, by decide⟩ ⟨23729, by decide⟩ ⟨23730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137624) = [(23728, 2), (23729, 2), (23730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum311 (mem118 Elkies28.K28Q015.datum311 hm0) ⟨23728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum312 (mem118 Elkies28.K28Q015.datum312 hm1) ⟨23729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum313 (mem118 Elkies28.K28Q015.datum313 hm2) ⟨23730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137624

namespace Row137625
local instance : Fact (Nat.Prime 270737) := ⟨Elkies28.K28Q015.datum314.prime⟩
noncomputable def split : SplitData 270737 where
  t0 := Elkies28.K28Q015.datum314.translatedRoot
  t1 := Elkies28.K28Q015.datum315.translatedRoot
  t2 := Elkies28.K28Q015.datum316.translatedRoot
  exponent := Elkies28.K28Q015.datum314.exponent
  root0 := Elkies28.K28Q015.datum314.root
  root1 := Elkies28.K28Q015.datum315.root
  root2 := Elkies28.K28Q015.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23731, by decide⟩ ⟨23732, by decide⟩ ⟨23733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137625) = [(23731, 2), (23732, 2), (23733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum314 (mem118 Elkies28.K28Q015.datum314 hm0) ⟨23731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum315 (mem118 Elkies28.K28Q015.datum315 hm1) ⟨23732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum316 (mem118 Elkies28.K28Q015.datum316 hm2) ⟨23733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137625

namespace Row137626
local instance : Fact (Nat.Prime 270833) := ⟨Elkies28.K28Q015.datum322.prime⟩
noncomputable def split : SplitData 270833 where
  t0 := Elkies28.K28Q015.datum322.translatedRoot
  t1 := Elkies28.K28Q015.datum323.translatedRoot
  t2 := Elkies28.K28Q015.datum324.translatedRoot
  exponent := Elkies28.K28Q015.datum322.exponent
  root0 := Elkies28.K28Q015.datum322.root
  root1 := Elkies28.K28Q015.datum323.root
  root2 := Elkies28.K28Q015.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23739, by decide⟩ ⟨23740, by decide⟩ ⟨23741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137626) = [(23739, 2), (23740, 2), (23741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum322 (mem118 Elkies28.K28Q015.datum322 hm0) ⟨23739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum323 (mem118 Elkies28.K28Q015.datum323 hm1) ⟨23740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum324 (mem118 Elkies28.K28Q015.datum324 hm2) ⟨23741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137626

namespace Row137627
local instance : Fact (Nat.Prime 270841) := ⟨Elkies28.K28Q015.datum325.prime⟩
noncomputable def split : SplitData 270841 where
  t0 := Elkies28.K28Q015.datum325.translatedRoot
  t1 := Elkies28.K28Q015.datum326.translatedRoot
  t2 := Elkies28.K28Q015.datum327.translatedRoot
  exponent := Elkies28.K28Q015.datum325.exponent
  root0 := Elkies28.K28Q015.datum325.root
  root1 := Elkies28.K28Q015.datum326.root
  root2 := Elkies28.K28Q015.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23742, by decide⟩ ⟨23743, by decide⟩ ⟨23744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137627) = [(23742, 2), (23743, 2), (23744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum325 (mem118 Elkies28.K28Q015.datum325 hm0) ⟨23742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum326 (mem118 Elkies28.K28Q015.datum326 hm1) ⟨23743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum327 (mem118 Elkies28.K28Q015.datum327 hm2) ⟨23744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137627

namespace Row137628
local instance : Fact (Nat.Prime 270899) := ⟨Elkies28.K28Q015.datum328.prime⟩
noncomputable def split : SplitData 270899 where
  t0 := Elkies28.K28Q015.datum328.translatedRoot
  t1 := Elkies28.K28Q015.datum329.translatedRoot
  t2 := Elkies28.K28Q015.datum330.translatedRoot
  exponent := Elkies28.K28Q015.datum328.exponent
  root0 := Elkies28.K28Q015.datum328.root
  root1 := Elkies28.K28Q015.datum329.root
  root2 := Elkies28.K28Q015.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23745, by decide⟩ ⟨23746, by decide⟩ ⟨23747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137628) = [(23745, 2), (23746, 2), (23747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum328 (mem118 Elkies28.K28Q015.datum328 hm0) ⟨23745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum329 (mem118 Elkies28.K28Q015.datum329 hm1) ⟨23746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum330 (mem118 Elkies28.K28Q015.datum330 hm2) ⟨23747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137628

namespace Row137629
local instance : Fact (Nat.Prime 270953) := ⟨Elkies28.K28Q015.datum334.prime⟩
noncomputable def split : SplitData 270953 where
  t0 := Elkies28.K28Q015.datum334.translatedRoot
  t1 := Elkies28.K28Q015.datum335.translatedRoot
  t2 := Elkies28.K28Q015.datum336.translatedRoot
  exponent := Elkies28.K28Q015.datum334.exponent
  root0 := Elkies28.K28Q015.datum334.root
  root1 := Elkies28.K28Q015.datum335.root
  root2 := Elkies28.K28Q015.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23751, by decide⟩ ⟨23752, by decide⟩ ⟨23753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137629) = [(23751, 2), (23752, 2), (23753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum334 (mem118 Elkies28.K28Q015.datum334 hm0) ⟨23751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum335 (mem118 Elkies28.K28Q015.datum335 hm1) ⟨23752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum336 (mem118 Elkies28.K28Q015.datum336 hm2) ⟨23753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137629

namespace Row137630
local instance : Fact (Nat.Prime 271021) := ⟨Elkies28.K28Q015.datum339.prime⟩
noncomputable def split : SplitData 271021 where
  t0 := Elkies28.K28Q015.datum339.translatedRoot
  t1 := Elkies28.K28Q015.datum340.translatedRoot
  t2 := Elkies28.K28Q015.datum341.translatedRoot
  exponent := Elkies28.K28Q015.datum339.exponent
  root0 := Elkies28.K28Q015.datum339.root
  root1 := Elkies28.K28Q015.datum340.root
  root2 := Elkies28.K28Q015.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23756, by decide⟩ ⟨23757, by decide⟩ ⟨23758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137630) = [(23756, 2), (23757, 2), (23758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum339 (mem118 Elkies28.K28Q015.datum339 hm0) ⟨23756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum340 (mem118 Elkies28.K28Q015.datum340 hm1) ⟨23757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum341 (mem118 Elkies28.K28Q015.datum341 hm2) ⟨23758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137630

namespace Row137631
local instance : Fact (Nat.Prime 271057) := ⟨Elkies28.K28Q015.datum344.prime⟩
noncomputable def split : SplitData 271057 where
  t0 := Elkies28.K28Q015.datum344.translatedRoot
  t1 := Elkies28.K28Q015.datum345.translatedRoot
  t2 := Elkies28.K28Q015.datum346.translatedRoot
  exponent := Elkies28.K28Q015.datum344.exponent
  root0 := Elkies28.K28Q015.datum344.root
  root1 := Elkies28.K28Q015.datum345.root
  root2 := Elkies28.K28Q015.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23761, by decide⟩ ⟨23762, by decide⟩ ⟨23763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137631) = [(23761, 2), (23762, 2), (23763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum344 (mem118 Elkies28.K28Q015.datum344 hm0) ⟨23761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum345 (mem118 Elkies28.K28Q015.datum345 hm1) ⟨23762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum346 (mem118 Elkies28.K28Q015.datum346 hm2) ⟨23763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137631

namespace Row137632
local instance : Fact (Nat.Prime 271079) := ⟨Elkies28.K28Q015.datum348.prime⟩
noncomputable def split : SplitData 271079 where
  t0 := Elkies28.K28Q015.datum348.translatedRoot
  t1 := Elkies28.K28Q015.datum349.translatedRoot
  t2 := Elkies28.K28Q015.datum350.translatedRoot
  exponent := Elkies28.K28Q015.datum348.exponent
  root0 := Elkies28.K28Q015.datum348.root
  root1 := Elkies28.K28Q015.datum349.root
  root2 := Elkies28.K28Q015.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23765, by decide⟩ ⟨23766, by decide⟩ ⟨23767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137632) = [(23765, 2), (23766, 2), (23767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum348 (mem118 Elkies28.K28Q015.datum348 hm0) ⟨23765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum349 (mem118 Elkies28.K28Q015.datum349 hm1) ⟨23766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum350 (mem118 Elkies28.K28Q015.datum350 hm2) ⟨23767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137632

namespace Row137633
local instance : Fact (Nat.Prime 271277) := ⟨Elkies28.K28Q015.datum362.prime⟩
noncomputable def split : SplitData 271277 where
  t0 := Elkies28.K28Q015.datum362.translatedRoot
  t1 := Elkies28.K28Q015.datum363.translatedRoot
  t2 := Elkies28.K28Q015.datum364.translatedRoot
  exponent := Elkies28.K28Q015.datum362.exponent
  root0 := Elkies28.K28Q015.datum362.root
  root1 := Elkies28.K28Q015.datum363.root
  root2 := Elkies28.K28Q015.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23779, by decide⟩ ⟨23780, by decide⟩ ⟨23781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137633) = [(23779, 2), (23780, 2), (23781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum362 (mem118 Elkies28.K28Q015.datum362 hm0) ⟨23779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum363 (mem118 Elkies28.K28Q015.datum363 hm1) ⟨23780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum364 (mem118 Elkies28.K28Q015.datum364 hm2) ⟨23781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137633

namespace Row137634
local instance : Fact (Nat.Prime 271357) := ⟨Elkies28.K28Q015.datum367.prime⟩
noncomputable def split : SplitData 271357 where
  t0 := Elkies28.K28Q015.datum367.translatedRoot
  t1 := Elkies28.K28Q015.datum368.translatedRoot
  t2 := Elkies28.K28Q015.datum369.translatedRoot
  exponent := Elkies28.K28Q015.datum367.exponent
  root0 := Elkies28.K28Q015.datum367.root
  root1 := Elkies28.K28Q015.datum368.root
  root2 := Elkies28.K28Q015.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23784, by decide⟩ ⟨23785, by decide⟩ ⟨23786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137634) = [(23784, 2), (23785, 2), (23786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum367 (mem118 Elkies28.K28Q015.datum367 hm0) ⟨23784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum368 (mem118 Elkies28.K28Q015.datum368 hm1) ⟨23785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum369 (mem118 Elkies28.K28Q015.datum369 hm2) ⟨23786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137634

namespace Row137635
local instance : Fact (Nat.Prime 271489) := ⟨Elkies28.K28Q015.datum377.prime⟩
noncomputable def split : SplitData 271489 where
  t0 := Elkies28.K28Q015.datum377.translatedRoot
  t1 := Elkies28.K28Q015.datum378.translatedRoot
  t2 := Elkies28.K28Q015.datum379.translatedRoot
  exponent := Elkies28.K28Q015.datum377.exponent
  root0 := Elkies28.K28Q015.datum377.root
  root1 := Elkies28.K28Q015.datum378.root
  root2 := Elkies28.K28Q015.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23794, by decide⟩ ⟨23795, by decide⟩ ⟨23796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137635) = [(23794, 2), (23795, 2), (23796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum377 (mem118 Elkies28.K28Q015.datum377 hm0) ⟨23794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum378 (mem118 Elkies28.K28Q015.datum378 hm1) ⟨23795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum379 (mem118 Elkies28.K28Q015.datum379 hm2) ⟨23796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137635

namespace Row137636
local instance : Fact (Nat.Prime 271517) := ⟨Elkies28.K28Q015.datum380.prime⟩
noncomputable def split : SplitData 271517 where
  t0 := Elkies28.K28Q015.datum380.translatedRoot
  t1 := Elkies28.K28Q015.datum381.translatedRoot
  t2 := Elkies28.K28Q015.datum382.translatedRoot
  exponent := Elkies28.K28Q015.datum380.exponent
  root0 := Elkies28.K28Q015.datum380.root
  root1 := Elkies28.K28Q015.datum381.root
  root2 := Elkies28.K28Q015.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23797, by decide⟩ ⟨23798, by decide⟩ ⟨23799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137636) = [(23797, 2), (23798, 2), (23799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ Elkies28.K28C118.rawData := by simp [Elkies28.K28C118.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum380 (mem118 Elkies28.K28Q015.datum380 hm0) ⟨23797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum381 (mem118 Elkies28.K28Q015.datum381 hm1) ⟨23798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum382 (mem118 Elkies28.K28Q015.datum382 hm2) ⟨23799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137636

namespace Row137637
local instance : Fact (Nat.Prime 271693) := ⟨Elkies28.K28Q015.datum387.prime⟩
noncomputable def split : SplitData 271693 where
  t0 := Elkies28.K28Q015.datum387.translatedRoot
  t1 := Elkies28.K28Q015.datum388.translatedRoot
  t2 := Elkies28.K28Q015.datum389.translatedRoot
  exponent := Elkies28.K28Q015.datum387.exponent
  root0 := Elkies28.K28Q015.datum387.root
  root1 := Elkies28.K28Q015.datum388.root
  root2 := Elkies28.K28Q015.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23804, by decide⟩ ⟨23805, by decide⟩ ⟨23806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137637) = [(23804, 2), (23805, 2), (23806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q015.datum387 (mem119 Elkies28.K28Q015.datum387 hm0) ⟨23804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum388 (mem119 Elkies28.K28Q015.datum388 hm1) ⟨23805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q015.datum389 (mem119 Elkies28.K28Q015.datum389 hm2) ⟨23806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137637

namespace Row137638
local instance : Fact (Nat.Prime 271867) := ⟨Elkies28.K28Q016.datum001.prime⟩
noncomputable def split : SplitData 271867 where
  t0 := Elkies28.K28Q016.datum001.translatedRoot
  t1 := Elkies28.K28Q016.datum002.translatedRoot
  t2 := Elkies28.K28Q016.datum003.translatedRoot
  exponent := Elkies28.K28Q016.datum001.exponent
  root0 := Elkies28.K28Q016.datum001.root
  root1 := Elkies28.K28Q016.datum002.root
  root2 := Elkies28.K28Q016.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23818, by decide⟩ ⟨23819, by decide⟩ ⟨23820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137638) = [(23818, 2), (23819, 2), (23820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum001 (mem119 Elkies28.K28Q016.datum001 hm0) ⟨23818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum002 (mem119 Elkies28.K28Q016.datum002 hm1) ⟨23819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum003 (mem119 Elkies28.K28Q016.datum003 hm2) ⟨23820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137638

namespace Row137639
local instance : Fact (Nat.Prime 271969) := ⟨Elkies28.K28Q016.datum007.prime⟩
noncomputable def split : SplitData 271969 where
  t0 := Elkies28.K28Q016.datum007.translatedRoot
  t1 := Elkies28.K28Q016.datum008.translatedRoot
  t2 := Elkies28.K28Q016.datum009.translatedRoot
  exponent := Elkies28.K28Q016.datum007.exponent
  root0 := Elkies28.K28Q016.datum007.root
  root1 := Elkies28.K28Q016.datum008.root
  root2 := Elkies28.K28Q016.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23824, by decide⟩ ⟨23825, by decide⟩ ⟨23826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137639) = [(23824, 2), (23825, 2), (23826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum007 (mem119 Elkies28.K28Q016.datum007 hm0) ⟨23824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum008 (mem119 Elkies28.K28Q016.datum008 hm1) ⟨23825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum009 (mem119 Elkies28.K28Q016.datum009 hm2) ⟨23826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137639

namespace Row137640
local instance : Fact (Nat.Prime 272039) := ⟨Elkies28.K28Q016.datum012.prime⟩
noncomputable def split : SplitData 272039 where
  t0 := Elkies28.K28Q016.datum012.translatedRoot
  t1 := Elkies28.K28Q016.datum013.translatedRoot
  t2 := Elkies28.K28Q016.datum014.translatedRoot
  exponent := Elkies28.K28Q016.datum012.exponent
  root0 := Elkies28.K28Q016.datum012.root
  root1 := Elkies28.K28Q016.datum013.root
  root2 := Elkies28.K28Q016.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23829, by decide⟩ ⟨23830, by decide⟩ ⟨23831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137640) = [(23829, 2), (23830, 2), (23831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum012 (mem119 Elkies28.K28Q016.datum012 hm0) ⟨23829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum013 (mem119 Elkies28.K28Q016.datum013 hm1) ⟨23830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum014 (mem119 Elkies28.K28Q016.datum014 hm2) ⟨23831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137640

namespace Row137641
local instance : Fact (Nat.Prime 272203) := ⟨Elkies28.K28Q016.datum020.prime⟩
noncomputable def split : SplitData 272203 where
  t0 := Elkies28.K28Q016.datum020.translatedRoot
  t1 := Elkies28.K28Q016.datum021.translatedRoot
  t2 := Elkies28.K28Q016.datum022.translatedRoot
  exponent := Elkies28.K28Q016.datum020.exponent
  root0 := Elkies28.K28Q016.datum020.root
  root1 := Elkies28.K28Q016.datum021.root
  root2 := Elkies28.K28Q016.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23837, by decide⟩ ⟨23838, by decide⟩ ⟨23839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137641) = [(23837, 2), (23838, 2), (23839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum020 (mem119 Elkies28.K28Q016.datum020 hm0) ⟨23837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum021 (mem119 Elkies28.K28Q016.datum021 hm1) ⟨23838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum022 (mem119 Elkies28.K28Q016.datum022 hm2) ⟨23839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137641

namespace Row137642
local instance : Fact (Nat.Prime 272299) := ⟨Elkies28.K28Q016.datum026.prime⟩
noncomputable def split : SplitData 272299 where
  t0 := Elkies28.K28Q016.datum026.translatedRoot
  t1 := Elkies28.K28Q016.datum027.translatedRoot
  t2 := Elkies28.K28Q016.datum028.translatedRoot
  exponent := Elkies28.K28Q016.datum026.exponent
  root0 := Elkies28.K28Q016.datum026.root
  root1 := Elkies28.K28Q016.datum027.root
  root2 := Elkies28.K28Q016.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23843, by decide⟩ ⟨23844, by decide⟩ ⟨23845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137642) = [(23843, 2), (23844, 2), (23845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum026 (mem119 Elkies28.K28Q016.datum026 hm0) ⟨23843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum027 (mem119 Elkies28.K28Q016.datum027 hm1) ⟨23844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum028 (mem119 Elkies28.K28Q016.datum028 hm2) ⟨23845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137642

namespace Row137643
local instance : Fact (Nat.Prime 272329) := ⟨Elkies28.K28Q016.datum030.prime⟩
noncomputable def split : SplitData 272329 where
  t0 := Elkies28.K28Q016.datum030.translatedRoot
  t1 := Elkies28.K28Q016.datum031.translatedRoot
  t2 := Elkies28.K28Q016.datum032.translatedRoot
  exponent := Elkies28.K28Q016.datum030.exponent
  root0 := Elkies28.K28Q016.datum030.root
  root1 := Elkies28.K28Q016.datum031.root
  root2 := Elkies28.K28Q016.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23847, by decide⟩ ⟨23848, by decide⟩ ⟨23849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137643) = [(23847, 2), (23848, 2), (23849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum030 (mem119 Elkies28.K28Q016.datum030 hm0) ⟨23847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum031 (mem119 Elkies28.K28Q016.datum031 hm1) ⟨23848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum032 (mem119 Elkies28.K28Q016.datum032 hm2) ⟨23849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137643

namespace Row137644
local instance : Fact (Nat.Prime 272333) := ⟨Elkies28.K28Q016.datum033.prime⟩
noncomputable def split : SplitData 272333 where
  t0 := Elkies28.K28Q016.datum033.translatedRoot
  t1 := Elkies28.K28Q016.datum034.translatedRoot
  t2 := Elkies28.K28Q016.datum035.translatedRoot
  exponent := Elkies28.K28Q016.datum033.exponent
  root0 := Elkies28.K28Q016.datum033.root
  root1 := Elkies28.K28Q016.datum034.root
  root2 := Elkies28.K28Q016.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23850, by decide⟩ ⟨23851, by decide⟩ ⟨23852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137644) = [(23850, 2), (23851, 2), (23852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum033 (mem119 Elkies28.K28Q016.datum033 hm0) ⟨23850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum034 (mem119 Elkies28.K28Q016.datum034 hm1) ⟨23851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum035 (mem119 Elkies28.K28Q016.datum035 hm2) ⟨23852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137644

namespace Row137645
local instance : Fact (Nat.Prime 272411) := ⟨Elkies28.K28Q016.datum042.prime⟩
noncomputable def split : SplitData 272411 where
  t0 := Elkies28.K28Q016.datum042.translatedRoot
  t1 := Elkies28.K28Q016.datum043.translatedRoot
  t2 := Elkies28.K28Q016.datum044.translatedRoot
  exponent := Elkies28.K28Q016.datum042.exponent
  root0 := Elkies28.K28Q016.datum042.root
  root1 := Elkies28.K28Q016.datum043.root
  root2 := Elkies28.K28Q016.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23859, by decide⟩ ⟨23860, by decide⟩ ⟨23861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137645) = [(23859, 2), (23860, 2), (23861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum042 (mem119 Elkies28.K28Q016.datum042 hm0) ⟨23859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum043 (mem119 Elkies28.K28Q016.datum043 hm1) ⟨23860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum044 (mem119 Elkies28.K28Q016.datum044 hm2) ⟨23861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137645

namespace Row137646
local instance : Fact (Nat.Prime 272539) := ⟨Elkies28.K28Q016.datum050.prime⟩
noncomputable def split : SplitData 272539 where
  t0 := Elkies28.K28Q016.datum050.translatedRoot
  t1 := Elkies28.K28Q016.datum051.translatedRoot
  t2 := Elkies28.K28Q016.datum052.translatedRoot
  exponent := Elkies28.K28Q016.datum050.exponent
  root0 := Elkies28.K28Q016.datum050.root
  root1 := Elkies28.K28Q016.datum051.root
  root2 := Elkies28.K28Q016.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23867, by decide⟩ ⟨23868, by decide⟩ ⟨23869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137646) = [(23867, 2), (23868, 2), (23869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum050 (mem119 Elkies28.K28Q016.datum050 hm0) ⟨23867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum051 (mem119 Elkies28.K28Q016.datum051 hm1) ⟨23868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum052 (mem119 Elkies28.K28Q016.datum052 hm2) ⟨23869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137646

namespace Row137647
local instance : Fact (Nat.Prime 272549) := ⟨Elkies28.K28Q016.datum053.prime⟩
noncomputable def split : SplitData 272549 where
  t0 := Elkies28.K28Q016.datum053.translatedRoot
  t1 := Elkies28.K28Q016.datum054.translatedRoot
  t2 := Elkies28.K28Q016.datum055.translatedRoot
  exponent := Elkies28.K28Q016.datum053.exponent
  root0 := Elkies28.K28Q016.datum053.root
  root1 := Elkies28.K28Q016.datum054.root
  root2 := Elkies28.K28Q016.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23870, by decide⟩ ⟨23871, by decide⟩ ⟨23872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137647) = [(23870, 2), (23871, 2), (23872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ Elkies28.K28C119.rawData := by simp [Elkies28.K28C119.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q016.datum053 (mem119 Elkies28.K28Q016.datum053 hm0) ⟨23870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum054 (mem119 Elkies28.K28Q016.datum054 hm1) ⟨23871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q016.datum055 (mem119 Elkies28.K28Q016.datum055 hm2) ⟨23872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137647

def part000 : List (Fin 149155) := [rowFin 137548, rowFin 137549, rowFin 137550, rowFin 137551, rowFin 137552, rowFin 137553, rowFin 137554, rowFin 137555, rowFin 137556, rowFin 137557]

def part001 : List (Fin 149155) := [rowFin 137558, rowFin 137559, rowFin 137560, rowFin 137561, rowFin 137562, rowFin 137563, rowFin 137564, rowFin 137565, rowFin 137566, rowFin 137567]

def part002 : List (Fin 149155) := [rowFin 137568, rowFin 137569, rowFin 137570, rowFin 137571, rowFin 137572, rowFin 137573, rowFin 137574, rowFin 137575, rowFin 137576, rowFin 137577]

def part003 : List (Fin 149155) := [rowFin 137578, rowFin 137579, rowFin 137580, rowFin 137581, rowFin 137582, rowFin 137583, rowFin 137584, rowFin 137585, rowFin 137586, rowFin 137587]

def part004 : List (Fin 149155) := [rowFin 137588, rowFin 137589, rowFin 137590, rowFin 137591, rowFin 137592, rowFin 137593, rowFin 137594, rowFin 137595, rowFin 137596, rowFin 137597]

def part005 : List (Fin 149155) := [rowFin 137598, rowFin 137599, rowFin 137600, rowFin 137601, rowFin 137602, rowFin 137603, rowFin 137604, rowFin 137605, rowFin 137606, rowFin 137607]

def part006 : List (Fin 149155) := [rowFin 137608, rowFin 137609, rowFin 137610, rowFin 137611, rowFin 137612, rowFin 137613, rowFin 137614, rowFin 137615, rowFin 137616, rowFin 137617]

def part007 : List (Fin 149155) := [rowFin 137618, rowFin 137619, rowFin 137620, rowFin 137621, rowFin 137622, rowFin 137623, rowFin 137624, rowFin 137625, rowFin 137626, rowFin 137627]

def part008 : List (Fin 149155) := [rowFin 137628, rowFin 137629, rowFin 137630, rowFin 137631, rowFin 137632, rowFin 137633, rowFin 137634, rowFin 137635, rowFin 137636, rowFin 137637]

def part009 : List (Fin 149155) := [rowFin 137638, rowFin 137639, rowFin 137640, rowFin 137641, rowFin 137642, rowFin 137643, rowFin 137644, rowFin 137645, rowFin 137646, rowFin 137647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137548.done (And.intro Row137549.done (And.intro Row137550.done (And.intro Row137551.done (And.intro Row137552.done (And.intro Row137553.done (And.intro Row137554.done (And.intro Row137555.done (And.intro Row137556.done (Row137557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137558.done (And.intro Row137559.done (And.intro Row137560.done (And.intro Row137561.done (And.intro Row137562.done (And.intro Row137563.done (And.intro Row137564.done (And.intro Row137565.done (And.intro Row137566.done (Row137567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137568.done (And.intro Row137569.done (And.intro Row137570.done (And.intro Row137571.done (And.intro Row137572.done (And.intro Row137573.done (And.intro Row137574.done (And.intro Row137575.done (And.intro Row137576.done (Row137577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137578.done (And.intro Row137579.done (And.intro Row137580.done (And.intro Row137581.done (And.intro Row137582.done (And.intro Row137583.done (And.intro Row137584.done (And.intro Row137585.done (And.intro Row137586.done (Row137587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137588.done (And.intro Row137589.done (And.intro Row137590.done (And.intro Row137591.done (And.intro Row137592.done (And.intro Row137593.done (And.intro Row137594.done (And.intro Row137595.done (And.intro Row137596.done (Row137597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137598.done (And.intro Row137599.done (And.intro Row137600.done (And.intro Row137601.done (And.intro Row137602.done (And.intro Row137603.done (And.intro Row137604.done (And.intro Row137605.done (And.intro Row137606.done (Row137607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137608.done (And.intro Row137609.done (And.intro Row137610.done (And.intro Row137611.done (And.intro Row137612.done (And.intro Row137613.done (And.intro Row137614.done (And.intro Row137615.done (And.intro Row137616.done (Row137617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137618.done (And.intro Row137619.done (And.intro Row137620.done (And.intro Row137621.done (And.intro Row137622.done (And.intro Row137623.done (And.intro Row137624.done (And.intro Row137625.done (And.intro Row137626.done (Row137627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137628.done (And.intro Row137629.done (And.intro Row137630.done (And.intro Row137631.done (And.intro Row137632.done (And.intro Row137633.done (And.intro Row137634.done (And.intro Row137635.done (And.intro Row137636.done (Row137637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137638.done (And.intro Row137639.done (And.intro Row137640.done (And.intro Row137641.done (And.intro Row137642.done (And.intro Row137643.done (And.intro Row137644.done (And.intro Row137645.done (And.intro Row137646.done (Row137647.done)))))))))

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
end Elkies28.ScalarShards.G040
