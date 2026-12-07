import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q056
import roots.K28Q057
import roots.K28Q058

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G068
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem200 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C200.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

private lemma mem201 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C201.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem202 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C202.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem203 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C203.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row140348
local instance : Fact (Nat.Prime 482347) := ⟨Elkies28.K28Q056.datum278.prime⟩
noncomputable def split : SplitData 482347 where
  t0 := Elkies28.K28Q056.datum278.translatedRoot
  t1 := Elkies28.K28Q056.datum279.translatedRoot
  t2 := Elkies28.K28Q056.datum280.translatedRoot
  exponent := Elkies28.K28Q056.datum278.exponent
  root0 := Elkies28.K28Q056.datum278.root
  root1 := Elkies28.K28Q056.datum279.root
  root2 := Elkies28.K28Q056.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40095, by decide⟩ ⟨40096, by decide⟩ ⟨40097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140348) = [(40095, 2), (40096, 2), (40097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum278 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum279 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum280 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum278 (mem200 Elkies28.K28Q056.datum278 hm0) ⟨40095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum279 (mem200 Elkies28.K28Q056.datum279 hm1) ⟨40096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum280 (mem200 Elkies28.K28Q056.datum280 hm2) ⟨40097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140348

namespace Row140349
local instance : Fact (Nat.Prime 482399) := ⟨Elkies28.K28Q056.datum284.prime⟩
noncomputable def split : SplitData 482399 where
  t0 := Elkies28.K28Q056.datum284.translatedRoot
  t1 := Elkies28.K28Q056.datum285.translatedRoot
  t2 := Elkies28.K28Q056.datum286.translatedRoot
  exponent := Elkies28.K28Q056.datum284.exponent
  root0 := Elkies28.K28Q056.datum284.root
  root1 := Elkies28.K28Q056.datum285.root
  root2 := Elkies28.K28Q056.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40101, by decide⟩ ⟨40102, by decide⟩ ⟨40103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140349) = [(40101, 2), (40102, 2), (40103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum284 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum285 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum286 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum284 (mem200 Elkies28.K28Q056.datum284 hm0) ⟨40101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum285 (mem200 Elkies28.K28Q056.datum285 hm1) ⟨40102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum286 (mem200 Elkies28.K28Q056.datum286 hm2) ⟨40103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140349

namespace Row140350
local instance : Fact (Nat.Prime 482413) := ⟨Elkies28.K28Q056.datum288.prime⟩
noncomputable def split : SplitData 482413 where
  t0 := Elkies28.K28Q056.datum288.translatedRoot
  t1 := Elkies28.K28Q056.datum289.translatedRoot
  t2 := Elkies28.K28Q056.datum290.translatedRoot
  exponent := Elkies28.K28Q056.datum288.exponent
  root0 := Elkies28.K28Q056.datum288.root
  root1 := Elkies28.K28Q056.datum289.root
  root2 := Elkies28.K28Q056.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40105, by decide⟩ ⟨40106, by decide⟩ ⟨40107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140350) = [(40105, 2), (40106, 2), (40107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum288 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum289 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum290 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum288 (mem200 Elkies28.K28Q056.datum288 hm0) ⟨40105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum289 (mem200 Elkies28.K28Q056.datum289 hm1) ⟨40106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum290 (mem200 Elkies28.K28Q056.datum290 hm2) ⟨40107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140350

namespace Row140351
local instance : Fact (Nat.Prime 482423) := ⟨Elkies28.K28Q056.datum291.prime⟩
noncomputable def split : SplitData 482423 where
  t0 := Elkies28.K28Q056.datum291.translatedRoot
  t1 := Elkies28.K28Q056.datum292.translatedRoot
  t2 := Elkies28.K28Q056.datum293.translatedRoot
  exponent := Elkies28.K28Q056.datum291.exponent
  root0 := Elkies28.K28Q056.datum291.root
  root1 := Elkies28.K28Q056.datum292.root
  root2 := Elkies28.K28Q056.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40108, by decide⟩ ⟨40109, by decide⟩ ⟨40110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140351) = [(40108, 2), (40109, 2), (40110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum291 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum292 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum293 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum291 (mem200 Elkies28.K28Q056.datum291 hm0) ⟨40108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum292 (mem200 Elkies28.K28Q056.datum292 hm1) ⟨40109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum293 (mem200 Elkies28.K28Q056.datum293 hm2) ⟨40110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140351

namespace Row140352
local instance : Fact (Nat.Prime 482483) := ⟨Elkies28.K28Q056.datum295.prime⟩
noncomputable def split : SplitData 482483 where
  t0 := Elkies28.K28Q056.datum295.translatedRoot
  t1 := Elkies28.K28Q056.datum296.translatedRoot
  t2 := Elkies28.K28Q056.datum297.translatedRoot
  exponent := Elkies28.K28Q056.datum295.exponent
  root0 := Elkies28.K28Q056.datum295.root
  root1 := Elkies28.K28Q056.datum296.root
  root2 := Elkies28.K28Q056.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40112, by decide⟩ ⟨40113, by decide⟩ ⟨40114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140352) = [(40112, 2), (40113, 2), (40114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum295 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum296 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum297 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum295 (mem200 Elkies28.K28Q056.datum295 hm0) ⟨40112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum296 (mem200 Elkies28.K28Q056.datum296 hm1) ⟨40113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum297 (mem200 Elkies28.K28Q056.datum297 hm2) ⟨40114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140352

namespace Row140353
local instance : Fact (Nat.Prime 482519) := ⟨Elkies28.K28Q056.datum301.prime⟩
noncomputable def split : SplitData 482519 where
  t0 := Elkies28.K28Q056.datum301.translatedRoot
  t1 := Elkies28.K28Q056.datum302.translatedRoot
  t2 := Elkies28.K28Q056.datum303.translatedRoot
  exponent := Elkies28.K28Q056.datum301.exponent
  root0 := Elkies28.K28Q056.datum301.root
  root1 := Elkies28.K28Q056.datum302.root
  root2 := Elkies28.K28Q056.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40118, by decide⟩ ⟨40119, by decide⟩ ⟨40120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140353) = [(40118, 2), (40119, 2), (40120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum301 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum302 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum303 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum301 (mem200 Elkies28.K28Q056.datum301 hm0) ⟨40118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum302 (mem200 Elkies28.K28Q056.datum302 hm1) ⟨40119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum303 (mem200 Elkies28.K28Q056.datum303 hm2) ⟨40120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140353

namespace Row140354
local instance : Fact (Nat.Prime 482621) := ⟨Elkies28.K28Q056.datum305.prime⟩
noncomputable def split : SplitData 482621 where
  t0 := Elkies28.K28Q056.datum305.translatedRoot
  t1 := Elkies28.K28Q056.datum306.translatedRoot
  t2 := Elkies28.K28Q056.datum307.translatedRoot
  exponent := Elkies28.K28Q056.datum305.exponent
  root0 := Elkies28.K28Q056.datum305.root
  root1 := Elkies28.K28Q056.datum306.root
  root2 := Elkies28.K28Q056.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40122, by decide⟩ ⟨40123, by decide⟩ ⟨40124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140354) = [(40122, 2), (40123, 2), (40124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum305 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum306 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum307 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum305 (mem200 Elkies28.K28Q056.datum305 hm0) ⟨40122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum306 (mem200 Elkies28.K28Q056.datum306 hm1) ⟨40123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum307 (mem200 Elkies28.K28Q056.datum307 hm2) ⟨40124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140354

namespace Row140355
local instance : Fact (Nat.Prime 482659) := ⟨Elkies28.K28Q056.datum308.prime⟩
noncomputable def split : SplitData 482659 where
  t0 := Elkies28.K28Q056.datum308.translatedRoot
  t1 := Elkies28.K28Q056.datum309.translatedRoot
  t2 := Elkies28.K28Q056.datum310.translatedRoot
  exponent := Elkies28.K28Q056.datum308.exponent
  root0 := Elkies28.K28Q056.datum308.root
  root1 := Elkies28.K28Q056.datum309.root
  root2 := Elkies28.K28Q056.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40125, by decide⟩ ⟨40126, by decide⟩ ⟨40127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140355) = [(40125, 2), (40126, 2), (40127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum308 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum309 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum310 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum308 (mem200 Elkies28.K28Q056.datum308 hm0) ⟨40125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum309 (mem200 Elkies28.K28Q056.datum309 hm1) ⟨40126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum310 (mem200 Elkies28.K28Q056.datum310 hm2) ⟨40127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140355

namespace Row140356
local instance : Fact (Nat.Prime 482663) := ⟨Elkies28.K28Q056.datum311.prime⟩
noncomputable def split : SplitData 482663 where
  t0 := Elkies28.K28Q056.datum311.translatedRoot
  t1 := Elkies28.K28Q056.datum312.translatedRoot
  t2 := Elkies28.K28Q056.datum313.translatedRoot
  exponent := Elkies28.K28Q056.datum311.exponent
  root0 := Elkies28.K28Q056.datum311.root
  root1 := Elkies28.K28Q056.datum312.root
  root2 := Elkies28.K28Q056.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40128, by decide⟩ ⟨40129, by decide⟩ ⟨40130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140356) = [(40128, 2), (40129, 2), (40130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum311 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum312 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum313 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum311 (mem200 Elkies28.K28Q056.datum311 hm0) ⟨40128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum312 (mem200 Elkies28.K28Q056.datum312 hm1) ⟨40129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum313 (mem200 Elkies28.K28Q056.datum313 hm2) ⟨40130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140356

namespace Row140357
local instance : Fact (Nat.Prime 482687) := ⟨Elkies28.K28Q056.datum315.prime⟩
noncomputable def split : SplitData 482687 where
  t0 := Elkies28.K28Q056.datum315.translatedRoot
  t1 := Elkies28.K28Q056.datum316.translatedRoot
  t2 := Elkies28.K28Q056.datum317.translatedRoot
  exponent := Elkies28.K28Q056.datum315.exponent
  root0 := Elkies28.K28Q056.datum315.root
  root1 := Elkies28.K28Q056.datum316.root
  root2 := Elkies28.K28Q056.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40132, by decide⟩ ⟨40133, by decide⟩ ⟨40134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140357) = [(40132, 2), (40133, 2), (40134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum315 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum316 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum317 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum315 (mem200 Elkies28.K28Q056.datum315 hm0) ⟨40132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum316 (mem200 Elkies28.K28Q056.datum316 hm1) ⟨40133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum317 (mem200 Elkies28.K28Q056.datum317 hm2) ⟨40134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140357

namespace Row140358
local instance : Fact (Nat.Prime 482717) := ⟨Elkies28.K28Q056.datum320.prime⟩
noncomputable def split : SplitData 482717 where
  t0 := Elkies28.K28Q056.datum320.translatedRoot
  t1 := Elkies28.K28Q056.datum321.translatedRoot
  t2 := Elkies28.K28Q056.datum322.translatedRoot
  exponent := Elkies28.K28Q056.datum320.exponent
  root0 := Elkies28.K28Q056.datum320.root
  root1 := Elkies28.K28Q056.datum321.root
  root2 := Elkies28.K28Q056.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40137, by decide⟩ ⟨40138, by decide⟩ ⟨40139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140358) = [(40137, 2), (40138, 2), (40139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum320 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum321 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum322 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum320 (mem200 Elkies28.K28Q056.datum320 hm0) ⟨40137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum321 (mem200 Elkies28.K28Q056.datum321 hm1) ⟨40138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum322 (mem200 Elkies28.K28Q056.datum322 hm2) ⟨40139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140358

namespace Row140359
local instance : Fact (Nat.Prime 482719) := ⟨Elkies28.K28Q056.datum323.prime⟩
noncomputable def split : SplitData 482719 where
  t0 := Elkies28.K28Q056.datum323.translatedRoot
  t1 := Elkies28.K28Q056.datum324.translatedRoot
  t2 := Elkies28.K28Q056.datum325.translatedRoot
  exponent := Elkies28.K28Q056.datum323.exponent
  root0 := Elkies28.K28Q056.datum323.root
  root1 := Elkies28.K28Q056.datum324.root
  root2 := Elkies28.K28Q056.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40140, by decide⟩ ⟨40141, by decide⟩ ⟨40142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140359) = [(40140, 2), (40141, 2), (40142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum323 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum324 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum325 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum323 (mem200 Elkies28.K28Q056.datum323 hm0) ⟨40140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum324 (mem200 Elkies28.K28Q056.datum324 hm1) ⟨40141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum325 (mem200 Elkies28.K28Q056.datum325 hm2) ⟨40142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140359

namespace Row140360
local instance : Fact (Nat.Prime 482789) := ⟨Elkies28.K28Q056.datum329.prime⟩
noncomputable def split : SplitData 482789 where
  t0 := Elkies28.K28Q056.datum329.translatedRoot
  t1 := Elkies28.K28Q056.datum330.translatedRoot
  t2 := Elkies28.K28Q056.datum331.translatedRoot
  exponent := Elkies28.K28Q056.datum329.exponent
  root0 := Elkies28.K28Q056.datum329.root
  root1 := Elkies28.K28Q056.datum330.root
  root2 := Elkies28.K28Q056.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40146, by decide⟩ ⟨40147, by decide⟩ ⟨40148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140360) = [(40146, 2), (40147, 2), (40148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum329 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum330 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum331 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum329 (mem200 Elkies28.K28Q056.datum329 hm0) ⟨40146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum330 (mem200 Elkies28.K28Q056.datum330 hm1) ⟨40147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum331 (mem200 Elkies28.K28Q056.datum331 hm2) ⟨40148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140360

namespace Row140361
local instance : Fact (Nat.Prime 482873) := ⟨Elkies28.K28Q056.datum337.prime⟩
noncomputable def split : SplitData 482873 where
  t0 := Elkies28.K28Q056.datum337.translatedRoot
  t1 := Elkies28.K28Q056.datum338.translatedRoot
  t2 := Elkies28.K28Q056.datum339.translatedRoot
  exponent := Elkies28.K28Q056.datum337.exponent
  root0 := Elkies28.K28Q056.datum337.root
  root1 := Elkies28.K28Q056.datum338.root
  root2 := Elkies28.K28Q056.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40154, by decide⟩ ⟨40155, by decide⟩ ⟨40156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140361) = [(40154, 2), (40155, 2), (40156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum337 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum338 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum339 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum337 (mem200 Elkies28.K28Q056.datum337 hm0) ⟨40154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum338 (mem200 Elkies28.K28Q056.datum338 hm1) ⟨40155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum339 (mem200 Elkies28.K28Q056.datum339 hm2) ⟨40156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140361

namespace Row140362
local instance : Fact (Nat.Prime 482971) := ⟨Elkies28.K28Q056.datum345.prime⟩
noncomputable def split : SplitData 482971 where
  t0 := Elkies28.K28Q056.datum345.translatedRoot
  t1 := Elkies28.K28Q056.datum346.translatedRoot
  t2 := Elkies28.K28Q056.datum347.translatedRoot
  exponent := Elkies28.K28Q056.datum345.exponent
  root0 := Elkies28.K28Q056.datum345.root
  root1 := Elkies28.K28Q056.datum346.root
  root2 := Elkies28.K28Q056.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40162, by decide⟩ ⟨40163, by decide⟩ ⟨40164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140362) = [(40162, 2), (40163, 2), (40164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum345 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum346 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum347 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum345 (mem200 Elkies28.K28Q056.datum345 hm0) ⟨40162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum346 (mem200 Elkies28.K28Q056.datum346 hm1) ⟨40163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum347 (mem200 Elkies28.K28Q056.datum347 hm2) ⟨40164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140362

namespace Row140363
local instance : Fact (Nat.Prime 483061) := ⟨Elkies28.K28Q056.datum350.prime⟩
noncomputable def split : SplitData 483061 where
  t0 := Elkies28.K28Q056.datum350.translatedRoot
  t1 := Elkies28.K28Q056.datum351.translatedRoot
  t2 := Elkies28.K28Q056.datum352.translatedRoot
  exponent := Elkies28.K28Q056.datum350.exponent
  root0 := Elkies28.K28Q056.datum350.root
  root1 := Elkies28.K28Q056.datum351.root
  root2 := Elkies28.K28Q056.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40167, by decide⟩ ⟨40168, by decide⟩ ⟨40169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140363) = [(40167, 2), (40168, 2), (40169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum350 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum351 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum352 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum350 (mem200 Elkies28.K28Q056.datum350 hm0) ⟨40167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum351 (mem200 Elkies28.K28Q056.datum351 hm1) ⟨40168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum352 (mem200 Elkies28.K28Q056.datum352 hm2) ⟨40169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140363

namespace Row140364
local instance : Fact (Nat.Prime 483071) := ⟨Elkies28.K28Q056.datum353.prime⟩
noncomputable def split : SplitData 483071 where
  t0 := Elkies28.K28Q056.datum353.translatedRoot
  t1 := Elkies28.K28Q056.datum354.translatedRoot
  t2 := Elkies28.K28Q056.datum355.translatedRoot
  exponent := Elkies28.K28Q056.datum353.exponent
  root0 := Elkies28.K28Q056.datum353.root
  root1 := Elkies28.K28Q056.datum354.root
  root2 := Elkies28.K28Q056.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40170, by decide⟩ ⟨40171, by decide⟩ ⟨40172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140364) = [(40170, 2), (40171, 2), (40172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum353 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum354 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum355 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum353 (mem200 Elkies28.K28Q056.datum353 hm0) ⟨40170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum354 (mem200 Elkies28.K28Q056.datum354 hm1) ⟨40171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum355 (mem200 Elkies28.K28Q056.datum355 hm2) ⟨40172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140364

namespace Row140365
local instance : Fact (Nat.Prime 483127) := ⟨Elkies28.K28Q056.datum356.prime⟩
noncomputable def split : SplitData 483127 where
  t0 := Elkies28.K28Q056.datum356.translatedRoot
  t1 := Elkies28.K28Q056.datum357.translatedRoot
  t2 := Elkies28.K28Q056.datum358.translatedRoot
  exponent := Elkies28.K28Q056.datum356.exponent
  root0 := Elkies28.K28Q056.datum356.root
  root1 := Elkies28.K28Q056.datum357.root
  root2 := Elkies28.K28Q056.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40173, by decide⟩ ⟨40174, by decide⟩ ⟨40175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140365) = [(40173, 2), (40174, 2), (40175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum356 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum357 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum358 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum356 (mem200 Elkies28.K28Q056.datum356 hm0) ⟨40173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum357 (mem200 Elkies28.K28Q056.datum357 hm1) ⟨40174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum358 (mem200 Elkies28.K28Q056.datum358 hm2) ⟨40175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140365

namespace Row140366
local instance : Fact (Nat.Prime 483139) := ⟨Elkies28.K28Q056.datum359.prime⟩
noncomputable def split : SplitData 483139 where
  t0 := Elkies28.K28Q056.datum359.translatedRoot
  t1 := Elkies28.K28Q056.datum360.translatedRoot
  t2 := Elkies28.K28Q056.datum361.translatedRoot
  exponent := Elkies28.K28Q056.datum359.exponent
  root0 := Elkies28.K28Q056.datum359.root
  root1 := Elkies28.K28Q056.datum360.root
  root2 := Elkies28.K28Q056.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40176, by decide⟩ ⟨40177, by decide⟩ ⟨40178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140366) = [(40176, 2), (40177, 2), (40178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum359 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum360 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum361 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum359 (mem200 Elkies28.K28Q056.datum359 hm0) ⟨40176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum360 (mem200 Elkies28.K28Q056.datum360 hm1) ⟨40177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum361 (mem200 Elkies28.K28Q056.datum361 hm2) ⟨40178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140366

namespace Row140367
local instance : Fact (Nat.Prime 483229) := ⟨Elkies28.K28Q056.datum368.prime⟩
noncomputable def split : SplitData 483229 where
  t0 := Elkies28.K28Q056.datum368.translatedRoot
  t1 := Elkies28.K28Q056.datum369.translatedRoot
  t2 := Elkies28.K28Q056.datum370.translatedRoot
  exponent := Elkies28.K28Q056.datum368.exponent
  root0 := Elkies28.K28Q056.datum368.root
  root1 := Elkies28.K28Q056.datum369.root
  root2 := Elkies28.K28Q056.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40185, by decide⟩ ⟨40186, by decide⟩ ⟨40187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140367) = [(40185, 2), (40186, 2), (40187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum368 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum369 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum370 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum368 (mem200 Elkies28.K28Q056.datum368 hm0) ⟨40185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum369 (mem200 Elkies28.K28Q056.datum369 hm1) ⟨40186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum370 (mem200 Elkies28.K28Q056.datum370 hm2) ⟨40187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140367

namespace Row140368
local instance : Fact (Nat.Prime 483233) := ⟨Elkies28.K28Q056.datum371.prime⟩
noncomputable def split : SplitData 483233 where
  t0 := Elkies28.K28Q056.datum371.translatedRoot
  t1 := Elkies28.K28Q056.datum372.translatedRoot
  t2 := Elkies28.K28Q056.datum373.translatedRoot
  exponent := Elkies28.K28Q056.datum371.exponent
  root0 := Elkies28.K28Q056.datum371.root
  root1 := Elkies28.K28Q056.datum372.root
  root2 := Elkies28.K28Q056.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40188, by decide⟩ ⟨40189, by decide⟩ ⟨40190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140368) = [(40188, 2), (40189, 2), (40190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum371 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum372 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum373 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum371 (mem200 Elkies28.K28Q056.datum371 hm0) ⟨40188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum372 (mem200 Elkies28.K28Q056.datum372 hm1) ⟨40189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum373 (mem200 Elkies28.K28Q056.datum373 hm2) ⟨40190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140368

namespace Row140369
local instance : Fact (Nat.Prime 483247) := ⟨Elkies28.K28Q056.datum375.prime⟩
noncomputable def split : SplitData 483247 where
  t0 := Elkies28.K28Q056.datum375.translatedRoot
  t1 := Elkies28.K28Q056.datum376.translatedRoot
  t2 := Elkies28.K28Q056.datum377.translatedRoot
  exponent := Elkies28.K28Q056.datum375.exponent
  root0 := Elkies28.K28Q056.datum375.root
  root1 := Elkies28.K28Q056.datum376.root
  root2 := Elkies28.K28Q056.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40192, by decide⟩ ⟨40193, by decide⟩ ⟨40194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140369) = [(40192, 2), (40193, 2), (40194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum375 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum376 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum377 ∈ Elkies28.K28C200.rawData := by simp [Elkies28.K28C200.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum375 (mem200 Elkies28.K28Q056.datum375 hm0) ⟨40192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum376 (mem200 Elkies28.K28Q056.datum376 hm1) ⟨40193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum377 (mem200 Elkies28.K28Q056.datum377 hm2) ⟨40194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140369

namespace Row140370
local instance : Fact (Nat.Prime 483407) := ⟨Elkies28.K28Q056.datum388.prime⟩
noncomputable def split : SplitData 483407 where
  t0 := Elkies28.K28Q056.datum388.translatedRoot
  t1 := Elkies28.K28Q056.datum389.translatedRoot
  t2 := Elkies28.K28Q056.datum390.translatedRoot
  exponent := Elkies28.K28Q056.datum388.exponent
  root0 := Elkies28.K28Q056.datum388.root
  root1 := Elkies28.K28Q056.datum389.root
  root2 := Elkies28.K28Q056.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40205, by decide⟩ ⟨40206, by decide⟩ ⟨40207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140370) = [(40205, 2), (40206, 2), (40207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum388 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum389 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum390 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum388 (mem201 Elkies28.K28Q056.datum388 hm0) ⟨40205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum389 (mem201 Elkies28.K28Q056.datum389 hm1) ⟨40206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum390 (mem201 Elkies28.K28Q056.datum390 hm2) ⟨40207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140370

namespace Row140371
local instance : Fact (Nat.Prime 483499) := ⟨Elkies28.K28Q056.datum393.prime⟩
noncomputable def split : SplitData 483499 where
  t0 := Elkies28.K28Q056.datum393.translatedRoot
  t1 := Elkies28.K28Q056.datum394.translatedRoot
  t2 := Elkies28.K28Q056.datum395.translatedRoot
  exponent := Elkies28.K28Q056.datum393.exponent
  root0 := Elkies28.K28Q056.datum393.root
  root1 := Elkies28.K28Q056.datum394.root
  root2 := Elkies28.K28Q056.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40210, by decide⟩ ⟨40211, by decide⟩ ⟨40212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140371) = [(40210, 2), (40211, 2), (40212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum393 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum394 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum395 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q056.datum393 (mem201 Elkies28.K28Q056.datum393 hm0) ⟨40210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum394 (mem201 Elkies28.K28Q056.datum394 hm1) ⟨40211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q056.datum395 (mem201 Elkies28.K28Q056.datum395 hm2) ⟨40212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140371

namespace Row140372
local instance : Fact (Nat.Prime 483577) := ⟨Elkies28.K28Q057.datum002.prime⟩
noncomputable def split : SplitData 483577 where
  t0 := Elkies28.K28Q057.datum002.translatedRoot
  t1 := Elkies28.K28Q057.datum003.translatedRoot
  t2 := Elkies28.K28Q057.datum004.translatedRoot
  exponent := Elkies28.K28Q057.datum002.exponent
  root0 := Elkies28.K28Q057.datum002.root
  root1 := Elkies28.K28Q057.datum003.root
  root2 := Elkies28.K28Q057.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40219, by decide⟩ ⟨40220, by decide⟩ ⟨40221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140372) = [(40219, 2), (40220, 2), (40221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum002 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum003 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum004 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum002 (mem201 Elkies28.K28Q057.datum002 hm0) ⟨40219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum003 (mem201 Elkies28.K28Q057.datum003 hm1) ⟨40220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum004 (mem201 Elkies28.K28Q057.datum004 hm2) ⟨40221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140372

namespace Row140373
local instance : Fact (Nat.Prime 483649) := ⟨Elkies28.K28Q057.datum008.prime⟩
noncomputable def split : SplitData 483649 where
  t0 := Elkies28.K28Q057.datum008.translatedRoot
  t1 := Elkies28.K28Q057.datum009.translatedRoot
  t2 := Elkies28.K28Q057.datum010.translatedRoot
  exponent := Elkies28.K28Q057.datum008.exponent
  root0 := Elkies28.K28Q057.datum008.root
  root1 := Elkies28.K28Q057.datum009.root
  root2 := Elkies28.K28Q057.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40225, by decide⟩ ⟨40226, by decide⟩ ⟨40227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140373) = [(40225, 2), (40226, 2), (40227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum008 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum009 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum010 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum008 (mem201 Elkies28.K28Q057.datum008 hm0) ⟨40225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum009 (mem201 Elkies28.K28Q057.datum009 hm1) ⟨40226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum010 (mem201 Elkies28.K28Q057.datum010 hm2) ⟨40227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140373

namespace Row140374
local instance : Fact (Nat.Prime 483709) := ⟨Elkies28.K28Q057.datum012.prime⟩
noncomputable def split : SplitData 483709 where
  t0 := Elkies28.K28Q057.datum012.translatedRoot
  t1 := Elkies28.K28Q057.datum013.translatedRoot
  t2 := Elkies28.K28Q057.datum014.translatedRoot
  exponent := Elkies28.K28Q057.datum012.exponent
  root0 := Elkies28.K28Q057.datum012.root
  root1 := Elkies28.K28Q057.datum013.root
  root2 := Elkies28.K28Q057.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40229, by decide⟩ ⟨40230, by decide⟩ ⟨40231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140374) = [(40229, 2), (40230, 2), (40231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum012 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum013 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum014 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum012 (mem201 Elkies28.K28Q057.datum012 hm0) ⟨40229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum013 (mem201 Elkies28.K28Q057.datum013 hm1) ⟨40230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum014 (mem201 Elkies28.K28Q057.datum014 hm2) ⟨40231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140374

namespace Row140375
local instance : Fact (Nat.Prime 483751) := ⟨Elkies28.K28Q057.datum018.prime⟩
noncomputable def split : SplitData 483751 where
  t0 := Elkies28.K28Q057.datum018.translatedRoot
  t1 := Elkies28.K28Q057.datum019.translatedRoot
  t2 := Elkies28.K28Q057.datum020.translatedRoot
  exponent := Elkies28.K28Q057.datum018.exponent
  root0 := Elkies28.K28Q057.datum018.root
  root1 := Elkies28.K28Q057.datum019.root
  root2 := Elkies28.K28Q057.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40235, by decide⟩ ⟨40236, by decide⟩ ⟨40237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140375) = [(40235, 2), (40236, 2), (40237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum018 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum019 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum020 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum018 (mem201 Elkies28.K28Q057.datum018 hm0) ⟨40235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum019 (mem201 Elkies28.K28Q057.datum019 hm1) ⟨40236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum020 (mem201 Elkies28.K28Q057.datum020 hm2) ⟨40237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140375

namespace Row140376
local instance : Fact (Nat.Prime 483853) := ⟨Elkies28.K28Q057.datum028.prime⟩
noncomputable def split : SplitData 483853 where
  t0 := Elkies28.K28Q057.datum028.translatedRoot
  t1 := Elkies28.K28Q057.datum029.translatedRoot
  t2 := Elkies28.K28Q057.datum030.translatedRoot
  exponent := Elkies28.K28Q057.datum028.exponent
  root0 := Elkies28.K28Q057.datum028.root
  root1 := Elkies28.K28Q057.datum029.root
  root2 := Elkies28.K28Q057.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40245, by decide⟩ ⟨40246, by decide⟩ ⟨40247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140376) = [(40245, 2), (40246, 2), (40247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum028 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum029 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum030 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum028 (mem201 Elkies28.K28Q057.datum028 hm0) ⟨40245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum029 (mem201 Elkies28.K28Q057.datum029 hm1) ⟨40246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum030 (mem201 Elkies28.K28Q057.datum030 hm2) ⟨40247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140376

namespace Row140377
local instance : Fact (Nat.Prime 483971) := ⟨Elkies28.K28Q057.datum037.prime⟩
noncomputable def split : SplitData 483971 where
  t0 := Elkies28.K28Q057.datum037.translatedRoot
  t1 := Elkies28.K28Q057.datum038.translatedRoot
  t2 := Elkies28.K28Q057.datum039.translatedRoot
  exponent := Elkies28.K28Q057.datum037.exponent
  root0 := Elkies28.K28Q057.datum037.root
  root1 := Elkies28.K28Q057.datum038.root
  root2 := Elkies28.K28Q057.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40254, by decide⟩ ⟨40255, by decide⟩ ⟨40256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140377) = [(40254, 2), (40255, 2), (40256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum037 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum038 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum039 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum037 (mem201 Elkies28.K28Q057.datum037 hm0) ⟨40254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum038 (mem201 Elkies28.K28Q057.datum038 hm1) ⟨40255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum039 (mem201 Elkies28.K28Q057.datum039 hm2) ⟨40256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140377

namespace Row140378
local instance : Fact (Nat.Prime 484067) := ⟨Elkies28.K28Q057.datum044.prime⟩
noncomputable def split : SplitData 484067 where
  t0 := Elkies28.K28Q057.datum044.translatedRoot
  t1 := Elkies28.K28Q057.datum045.translatedRoot
  t2 := Elkies28.K28Q057.datum046.translatedRoot
  exponent := Elkies28.K28Q057.datum044.exponent
  root0 := Elkies28.K28Q057.datum044.root
  root1 := Elkies28.K28Q057.datum045.root
  root2 := Elkies28.K28Q057.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40261, by decide⟩ ⟨40262, by decide⟩ ⟨40263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140378) = [(40261, 2), (40262, 2), (40263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum044 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum045 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum046 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum044 (mem201 Elkies28.K28Q057.datum044 hm0) ⟨40261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum045 (mem201 Elkies28.K28Q057.datum045 hm1) ⟨40262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum046 (mem201 Elkies28.K28Q057.datum046 hm2) ⟨40263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140378

namespace Row140379
local instance : Fact (Nat.Prime 484111) := ⟨Elkies28.K28Q057.datum047.prime⟩
noncomputable def split : SplitData 484111 where
  t0 := Elkies28.K28Q057.datum047.translatedRoot
  t1 := Elkies28.K28Q057.datum048.translatedRoot
  t2 := Elkies28.K28Q057.datum049.translatedRoot
  exponent := Elkies28.K28Q057.datum047.exponent
  root0 := Elkies28.K28Q057.datum047.root
  root1 := Elkies28.K28Q057.datum048.root
  root2 := Elkies28.K28Q057.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40264, by decide⟩ ⟨40265, by decide⟩ ⟨40266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140379) = [(40264, 2), (40265, 2), (40266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum047 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum048 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum049 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum047 (mem201 Elkies28.K28Q057.datum047 hm0) ⟨40264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum048 (mem201 Elkies28.K28Q057.datum048 hm1) ⟨40265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum049 (mem201 Elkies28.K28Q057.datum049 hm2) ⟨40266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140379

namespace Row140380
local instance : Fact (Nat.Prime 484117) := ⟨Elkies28.K28Q057.datum050.prime⟩
noncomputable def split : SplitData 484117 where
  t0 := Elkies28.K28Q057.datum050.translatedRoot
  t1 := Elkies28.K28Q057.datum051.translatedRoot
  t2 := Elkies28.K28Q057.datum052.translatedRoot
  exponent := Elkies28.K28Q057.datum050.exponent
  root0 := Elkies28.K28Q057.datum050.root
  root1 := Elkies28.K28Q057.datum051.root
  root2 := Elkies28.K28Q057.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40267, by decide⟩ ⟨40268, by decide⟩ ⟨40269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140380) = [(40267, 2), (40268, 2), (40269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum050 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum051 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum052 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum050 (mem201 Elkies28.K28Q057.datum050 hm0) ⟨40267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum051 (mem201 Elkies28.K28Q057.datum051 hm1) ⟨40268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum052 (mem201 Elkies28.K28Q057.datum052 hm2) ⟨40269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140380

namespace Row140381
local instance : Fact (Nat.Prime 484151) := ⟨Elkies28.K28Q057.datum054.prime⟩
noncomputable def split : SplitData 484151 where
  t0 := Elkies28.K28Q057.datum054.translatedRoot
  t1 := Elkies28.K28Q057.datum055.translatedRoot
  t2 := Elkies28.K28Q057.datum056.translatedRoot
  exponent := Elkies28.K28Q057.datum054.exponent
  root0 := Elkies28.K28Q057.datum054.root
  root1 := Elkies28.K28Q057.datum055.root
  root2 := Elkies28.K28Q057.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40271, by decide⟩ ⟨40272, by decide⟩ ⟨40273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140381) = [(40271, 2), (40272, 2), (40273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum054 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum055 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum056 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum054 (mem201 Elkies28.K28Q057.datum054 hm0) ⟨40271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum055 (mem201 Elkies28.K28Q057.datum055 hm1) ⟨40272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum056 (mem201 Elkies28.K28Q057.datum056 hm2) ⟨40273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140381

namespace Row140382
local instance : Fact (Nat.Prime 484259) := ⟨Elkies28.K28Q057.datum063.prime⟩
noncomputable def split : SplitData 484259 where
  t0 := Elkies28.K28Q057.datum063.translatedRoot
  t1 := Elkies28.K28Q057.datum064.translatedRoot
  t2 := Elkies28.K28Q057.datum065.translatedRoot
  exponent := Elkies28.K28Q057.datum063.exponent
  root0 := Elkies28.K28Q057.datum063.root
  root1 := Elkies28.K28Q057.datum064.root
  root2 := Elkies28.K28Q057.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40280, by decide⟩ ⟨40281, by decide⟩ ⟨40282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140382) = [(40280, 2), (40281, 2), (40282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum063 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum064 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum065 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum063 (mem201 Elkies28.K28Q057.datum063 hm0) ⟨40280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum064 (mem201 Elkies28.K28Q057.datum064 hm1) ⟨40281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum065 (mem201 Elkies28.K28Q057.datum065 hm2) ⟨40282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140382

namespace Row140383
local instance : Fact (Nat.Prime 484283) := ⟨Elkies28.K28Q057.datum066.prime⟩
noncomputable def split : SplitData 484283 where
  t0 := Elkies28.K28Q057.datum066.translatedRoot
  t1 := Elkies28.K28Q057.datum067.translatedRoot
  t2 := Elkies28.K28Q057.datum068.translatedRoot
  exponent := Elkies28.K28Q057.datum066.exponent
  root0 := Elkies28.K28Q057.datum066.root
  root1 := Elkies28.K28Q057.datum067.root
  root2 := Elkies28.K28Q057.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40283, by decide⟩ ⟨40284, by decide⟩ ⟨40285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140383) = [(40283, 2), (40284, 2), (40285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum066 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum067 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum068 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum066 (mem201 Elkies28.K28Q057.datum066 hm0) ⟨40283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum067 (mem201 Elkies28.K28Q057.datum067 hm1) ⟨40284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum068 (mem201 Elkies28.K28Q057.datum068 hm2) ⟨40285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140383

namespace Row140384
local instance : Fact (Nat.Prime 484369) := ⟨Elkies28.K28Q057.datum072.prime⟩
noncomputable def split : SplitData 484369 where
  t0 := Elkies28.K28Q057.datum072.translatedRoot
  t1 := Elkies28.K28Q057.datum073.translatedRoot
  t2 := Elkies28.K28Q057.datum074.translatedRoot
  exponent := Elkies28.K28Q057.datum072.exponent
  root0 := Elkies28.K28Q057.datum072.root
  root1 := Elkies28.K28Q057.datum073.root
  root2 := Elkies28.K28Q057.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40289, by decide⟩ ⟨40290, by decide⟩ ⟨40291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140384) = [(40289, 2), (40290, 2), (40291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum072 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum073 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum074 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum072 (mem201 Elkies28.K28Q057.datum072 hm0) ⟨40289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum073 (mem201 Elkies28.K28Q057.datum073 hm1) ⟨40290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum074 (mem201 Elkies28.K28Q057.datum074 hm2) ⟨40291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140384

namespace Row140385
local instance : Fact (Nat.Prime 484397) := ⟨Elkies28.K28Q057.datum076.prime⟩
noncomputable def split : SplitData 484397 where
  t0 := Elkies28.K28Q057.datum076.translatedRoot
  t1 := Elkies28.K28Q057.datum077.translatedRoot
  t2 := Elkies28.K28Q057.datum078.translatedRoot
  exponent := Elkies28.K28Q057.datum076.exponent
  root0 := Elkies28.K28Q057.datum076.root
  root1 := Elkies28.K28Q057.datum077.root
  root2 := Elkies28.K28Q057.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40293, by decide⟩ ⟨40294, by decide⟩ ⟨40295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140385) = [(40293, 2), (40294, 2), (40295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum076 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum077 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum078 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum076 (mem201 Elkies28.K28Q057.datum076 hm0) ⟨40293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum077 (mem201 Elkies28.K28Q057.datum077 hm1) ⟨40294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum078 (mem201 Elkies28.K28Q057.datum078 hm2) ⟨40295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140385

namespace Row140386
local instance : Fact (Nat.Prime 484447) := ⟨Elkies28.K28Q057.datum081.prime⟩
noncomputable def split : SplitData 484447 where
  t0 := Elkies28.K28Q057.datum081.translatedRoot
  t1 := Elkies28.K28Q057.datum082.translatedRoot
  t2 := Elkies28.K28Q057.datum083.translatedRoot
  exponent := Elkies28.K28Q057.datum081.exponent
  root0 := Elkies28.K28Q057.datum081.root
  root1 := Elkies28.K28Q057.datum082.root
  root2 := Elkies28.K28Q057.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40298, by decide⟩ ⟨40299, by decide⟩ ⟨40300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140386) = [(40298, 2), (40299, 2), (40300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum081 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum082 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum083 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum081 (mem201 Elkies28.K28Q057.datum081 hm0) ⟨40298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum082 (mem201 Elkies28.K28Q057.datum082 hm1) ⟨40299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum083 (mem201 Elkies28.K28Q057.datum083 hm2) ⟨40300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140386

namespace Row140387
local instance : Fact (Nat.Prime 484459) := ⟨Elkies28.K28Q057.datum085.prime⟩
noncomputable def split : SplitData 484459 where
  t0 := Elkies28.K28Q057.datum085.translatedRoot
  t1 := Elkies28.K28Q057.datum086.translatedRoot
  t2 := Elkies28.K28Q057.datum087.translatedRoot
  exponent := Elkies28.K28Q057.datum085.exponent
  root0 := Elkies28.K28Q057.datum085.root
  root1 := Elkies28.K28Q057.datum086.root
  root2 := Elkies28.K28Q057.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40302, by decide⟩ ⟨40303, by decide⟩ ⟨40304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140387) = [(40302, 2), (40303, 2), (40304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum085 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum086 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum087 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum085 (mem201 Elkies28.K28Q057.datum085 hm0) ⟨40302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum086 (mem201 Elkies28.K28Q057.datum086 hm1) ⟨40303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum087 (mem201 Elkies28.K28Q057.datum087 hm2) ⟨40304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140387

namespace Row140388
local instance : Fact (Nat.Prime 484853) := ⟨Elkies28.K28Q057.datum099.prime⟩
noncomputable def split : SplitData 484853 where
  t0 := Elkies28.K28Q057.datum099.translatedRoot
  t1 := Elkies28.K28Q057.datum100.translatedRoot
  t2 := Elkies28.K28Q057.datum101.translatedRoot
  exponent := Elkies28.K28Q057.datum099.exponent
  root0 := Elkies28.K28Q057.datum099.root
  root1 := Elkies28.K28Q057.datum100.root
  root2 := Elkies28.K28Q057.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40316, by decide⟩ ⟨40317, by decide⟩ ⟨40318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140388) = [(40316, 2), (40317, 2), (40318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum099 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum100 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum101 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum099 (mem201 Elkies28.K28Q057.datum099 hm0) ⟨40316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum100 (mem201 Elkies28.K28Q057.datum100 hm1) ⟨40317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum101 (mem201 Elkies28.K28Q057.datum101 hm2) ⟨40318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140388

namespace Row140389
local instance : Fact (Nat.Prime 484927) := ⟨Elkies28.K28Q057.datum103.prime⟩
noncomputable def split : SplitData 484927 where
  t0 := Elkies28.K28Q057.datum103.translatedRoot
  t1 := Elkies28.K28Q057.datum104.translatedRoot
  t2 := Elkies28.K28Q057.datum105.translatedRoot
  exponent := Elkies28.K28Q057.datum103.exponent
  root0 := Elkies28.K28Q057.datum103.root
  root1 := Elkies28.K28Q057.datum104.root
  root2 := Elkies28.K28Q057.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40320, by decide⟩ ⟨40321, by decide⟩ ⟨40322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140389) = [(40320, 2), (40321, 2), (40322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum103 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum104 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum105 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum103 (mem201 Elkies28.K28Q057.datum103 hm0) ⟨40320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum104 (mem201 Elkies28.K28Q057.datum104 hm1) ⟨40321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum105 (mem201 Elkies28.K28Q057.datum105 hm2) ⟨40322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140389

namespace Row140390
local instance : Fact (Nat.Prime 485123) := ⟨Elkies28.K28Q057.datum111.prime⟩
noncomputable def split : SplitData 485123 where
  t0 := Elkies28.K28Q057.datum111.translatedRoot
  t1 := Elkies28.K28Q057.datum112.translatedRoot
  t2 := Elkies28.K28Q057.datum113.translatedRoot
  exponent := Elkies28.K28Q057.datum111.exponent
  root0 := Elkies28.K28Q057.datum111.root
  root1 := Elkies28.K28Q057.datum112.root
  root2 := Elkies28.K28Q057.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40328, by decide⟩ ⟨40329, by decide⟩ ⟨40330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140390) = [(40328, 2), (40329, 2), (40330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum111 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum112 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum113 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum111 (mem201 Elkies28.K28Q057.datum111 hm0) ⟨40328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum112 (mem201 Elkies28.K28Q057.datum112 hm1) ⟨40329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum113 (mem201 Elkies28.K28Q057.datum113 hm2) ⟨40330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140390

namespace Row140391
local instance : Fact (Nat.Prime 485137) := ⟨Elkies28.K28Q057.datum115.prime⟩
noncomputable def split : SplitData 485137 where
  t0 := Elkies28.K28Q057.datum115.translatedRoot
  t1 := Elkies28.K28Q057.datum116.translatedRoot
  t2 := Elkies28.K28Q057.datum117.translatedRoot
  exponent := Elkies28.K28Q057.datum115.exponent
  root0 := Elkies28.K28Q057.datum115.root
  root1 := Elkies28.K28Q057.datum116.root
  root2 := Elkies28.K28Q057.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40332, by decide⟩ ⟨40333, by decide⟩ ⟨40334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140391) = [(40332, 2), (40333, 2), (40334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum115 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum116 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum117 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum115 (mem201 Elkies28.K28Q057.datum115 hm0) ⟨40332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum116 (mem201 Elkies28.K28Q057.datum116 hm1) ⟨40333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum117 (mem201 Elkies28.K28Q057.datum117 hm2) ⟨40334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140391

namespace Row140392
local instance : Fact (Nat.Prime 485201) := ⟨Elkies28.K28Q057.datum118.prime⟩
noncomputable def split : SplitData 485201 where
  t0 := Elkies28.K28Q057.datum118.translatedRoot
  t1 := Elkies28.K28Q057.datum119.translatedRoot
  t2 := Elkies28.K28Q057.datum120.translatedRoot
  exponent := Elkies28.K28Q057.datum118.exponent
  root0 := Elkies28.K28Q057.datum118.root
  root1 := Elkies28.K28Q057.datum119.root
  root2 := Elkies28.K28Q057.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40335, by decide⟩ ⟨40336, by decide⟩ ⟨40337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140392) = [(40335, 2), (40336, 2), (40337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum118 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum119 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum120 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum118 (mem201 Elkies28.K28Q057.datum118 hm0) ⟨40335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum119 (mem201 Elkies28.K28Q057.datum119 hm1) ⟨40336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum120 (mem201 Elkies28.K28Q057.datum120 hm2) ⟨40337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140392

namespace Row140393
local instance : Fact (Nat.Prime 485351) := ⟨Elkies28.K28Q057.datum122.prime⟩
noncomputable def split : SplitData 485351 where
  t0 := Elkies28.K28Q057.datum122.translatedRoot
  t1 := Elkies28.K28Q057.datum123.translatedRoot
  t2 := Elkies28.K28Q057.datum124.translatedRoot
  exponent := Elkies28.K28Q057.datum122.exponent
  root0 := Elkies28.K28Q057.datum122.root
  root1 := Elkies28.K28Q057.datum123.root
  root2 := Elkies28.K28Q057.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40339, by decide⟩ ⟨40340, by decide⟩ ⟨40341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140393) = [(40339, 2), (40340, 2), (40341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum122 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum123 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum124 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum122 (mem201 Elkies28.K28Q057.datum122 hm0) ⟨40339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum123 (mem201 Elkies28.K28Q057.datum123 hm1) ⟨40340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum124 (mem201 Elkies28.K28Q057.datum124 hm2) ⟨40341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140393

namespace Row140394
local instance : Fact (Nat.Prime 485363) := ⟨Elkies28.K28Q057.datum125.prime⟩
noncomputable def split : SplitData 485363 where
  t0 := Elkies28.K28Q057.datum125.translatedRoot
  t1 := Elkies28.K28Q057.datum126.translatedRoot
  t2 := Elkies28.K28Q057.datum127.translatedRoot
  exponent := Elkies28.K28Q057.datum125.exponent
  root0 := Elkies28.K28Q057.datum125.root
  root1 := Elkies28.K28Q057.datum126.root
  root2 := Elkies28.K28Q057.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40342, by decide⟩ ⟨40343, by decide⟩ ⟨40344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140394) = [(40342, 2), (40343, 2), (40344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum125 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum126 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum127 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum125 (mem201 Elkies28.K28Q057.datum125 hm0) ⟨40342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum126 (mem201 Elkies28.K28Q057.datum126 hm1) ⟨40343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum127 (mem201 Elkies28.K28Q057.datum127 hm2) ⟨40344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140394

namespace Row140395
local instance : Fact (Nat.Prime 485383) := ⟨Elkies28.K28Q057.datum129.prime⟩
noncomputable def split : SplitData 485383 where
  t0 := Elkies28.K28Q057.datum129.translatedRoot
  t1 := Elkies28.K28Q057.datum130.translatedRoot
  t2 := Elkies28.K28Q057.datum131.translatedRoot
  exponent := Elkies28.K28Q057.datum129.exponent
  root0 := Elkies28.K28Q057.datum129.root
  root1 := Elkies28.K28Q057.datum130.root
  root2 := Elkies28.K28Q057.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40346, by decide⟩ ⟨40347, by decide⟩ ⟨40348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140395) = [(40346, 2), (40347, 2), (40348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum129 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum130 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum131 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum129 (mem201 Elkies28.K28Q057.datum129 hm0) ⟨40346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum130 (mem201 Elkies28.K28Q057.datum130 hm1) ⟨40347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum131 (mem201 Elkies28.K28Q057.datum131 hm2) ⟨40348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140395

namespace Row140396
local instance : Fact (Nat.Prime 485479) := ⟨Elkies28.K28Q057.datum134.prime⟩
noncomputable def split : SplitData 485479 where
  t0 := Elkies28.K28Q057.datum134.translatedRoot
  t1 := Elkies28.K28Q057.datum135.translatedRoot
  t2 := Elkies28.K28Q057.datum136.translatedRoot
  exponent := Elkies28.K28Q057.datum134.exponent
  root0 := Elkies28.K28Q057.datum134.root
  root1 := Elkies28.K28Q057.datum135.root
  root2 := Elkies28.K28Q057.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40351, by decide⟩ ⟨40352, by decide⟩ ⟨40353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140396) = [(40351, 2), (40352, 2), (40353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum134 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum135 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum136 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum134 (mem201 Elkies28.K28Q057.datum134 hm0) ⟨40351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum135 (mem201 Elkies28.K28Q057.datum135 hm1) ⟨40352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum136 (mem201 Elkies28.K28Q057.datum136 hm2) ⟨40353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140396

namespace Row140397
local instance : Fact (Nat.Prime 485497) := ⟨Elkies28.K28Q057.datum137.prime⟩
noncomputable def split : SplitData 485497 where
  t0 := Elkies28.K28Q057.datum137.translatedRoot
  t1 := Elkies28.K28Q057.datum138.translatedRoot
  t2 := Elkies28.K28Q057.datum139.translatedRoot
  exponent := Elkies28.K28Q057.datum137.exponent
  root0 := Elkies28.K28Q057.datum137.root
  root1 := Elkies28.K28Q057.datum138.root
  root2 := Elkies28.K28Q057.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40354, by decide⟩ ⟨40355, by decide⟩ ⟨40356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140397) = [(40354, 2), (40355, 2), (40356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum137 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum138 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum139 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum137 (mem201 Elkies28.K28Q057.datum137 hm0) ⟨40354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum138 (mem201 Elkies28.K28Q057.datum138 hm1) ⟨40355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum139 (mem201 Elkies28.K28Q057.datum139 hm2) ⟨40356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140397

namespace Row140398
local instance : Fact (Nat.Prime 485593) := ⟨Elkies28.K28Q057.datum142.prime⟩
noncomputable def split : SplitData 485593 where
  t0 := Elkies28.K28Q057.datum142.translatedRoot
  t1 := Elkies28.K28Q057.datum143.translatedRoot
  t2 := Elkies28.K28Q057.datum144.translatedRoot
  exponent := Elkies28.K28Q057.datum142.exponent
  root0 := Elkies28.K28Q057.datum142.root
  root1 := Elkies28.K28Q057.datum143.root
  root2 := Elkies28.K28Q057.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40359, by decide⟩ ⟨40360, by decide⟩ ⟨40361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140398) = [(40359, 2), (40360, 2), (40361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum142 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum143 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum144 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum142 (mem201 Elkies28.K28Q057.datum142 hm0) ⟨40359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum143 (mem201 Elkies28.K28Q057.datum143 hm1) ⟨40360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum144 (mem201 Elkies28.K28Q057.datum144 hm2) ⟨40361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140398

namespace Row140399
local instance : Fact (Nat.Prime 485609) := ⟨Elkies28.K28Q057.datum146.prime⟩
noncomputable def split : SplitData 485609 where
  t0 := Elkies28.K28Q057.datum146.translatedRoot
  t1 := Elkies28.K28Q057.datum147.translatedRoot
  t2 := Elkies28.K28Q057.datum148.translatedRoot
  exponent := Elkies28.K28Q057.datum146.exponent
  root0 := Elkies28.K28Q057.datum146.root
  root1 := Elkies28.K28Q057.datum147.root
  root2 := Elkies28.K28Q057.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40363, by decide⟩ ⟨40364, by decide⟩ ⟨40365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140399) = [(40363, 2), (40364, 2), (40365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum146 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum147 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum148 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum146 (mem201 Elkies28.K28Q057.datum146 hm0) ⟨40363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum147 (mem201 Elkies28.K28Q057.datum147 hm1) ⟨40364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum148 (mem201 Elkies28.K28Q057.datum148 hm2) ⟨40365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140399

namespace Row140400
local instance : Fact (Nat.Prime 485657) := ⟨Elkies28.K28Q057.datum150.prime⟩
noncomputable def split : SplitData 485657 where
  t0 := Elkies28.K28Q057.datum150.translatedRoot
  t1 := Elkies28.K28Q057.datum151.translatedRoot
  t2 := Elkies28.K28Q057.datum152.translatedRoot
  exponent := Elkies28.K28Q057.datum150.exponent
  root0 := Elkies28.K28Q057.datum150.root
  root1 := Elkies28.K28Q057.datum151.root
  root2 := Elkies28.K28Q057.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40367, by decide⟩ ⟨40368, by decide⟩ ⟨40369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140400) = [(40367, 2), (40368, 2), (40369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum150 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum151 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum152 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum150 (mem201 Elkies28.K28Q057.datum150 hm0) ⟨40367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum151 (mem201 Elkies28.K28Q057.datum151 hm1) ⟨40368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum152 (mem201 Elkies28.K28Q057.datum152 hm2) ⟨40369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140400

namespace Row140401
local instance : Fact (Nat.Prime 485731) := ⟨Elkies28.K28Q057.datum156.prime⟩
noncomputable def split : SplitData 485731 where
  t0 := Elkies28.K28Q057.datum156.translatedRoot
  t1 := Elkies28.K28Q057.datum157.translatedRoot
  t2 := Elkies28.K28Q057.datum158.translatedRoot
  exponent := Elkies28.K28Q057.datum156.exponent
  root0 := Elkies28.K28Q057.datum156.root
  root1 := Elkies28.K28Q057.datum157.root
  root2 := Elkies28.K28Q057.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40373, by decide⟩ ⟨40374, by decide⟩ ⟨40375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140401) = [(40373, 2), (40374, 2), (40375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum156 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum157 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum158 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum156 (mem201 Elkies28.K28Q057.datum156 hm0) ⟨40373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum157 (mem201 Elkies28.K28Q057.datum157 hm1) ⟨40374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum158 (mem201 Elkies28.K28Q057.datum158 hm2) ⟨40375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140401

namespace Row140402
local instance : Fact (Nat.Prime 485831) := ⟨Elkies28.K28Q057.datum161.prime⟩
noncomputable def split : SplitData 485831 where
  t0 := Elkies28.K28Q057.datum161.translatedRoot
  t1 := Elkies28.K28Q057.datum162.translatedRoot
  t2 := Elkies28.K28Q057.datum163.translatedRoot
  exponent := Elkies28.K28Q057.datum161.exponent
  root0 := Elkies28.K28Q057.datum161.root
  root1 := Elkies28.K28Q057.datum162.root
  root2 := Elkies28.K28Q057.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40378, by decide⟩ ⟨40379, by decide⟩ ⟨40380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140402) = [(40378, 2), (40379, 2), (40380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum161 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum162 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum163 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum161 (mem201 Elkies28.K28Q057.datum161 hm0) ⟨40378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum162 (mem201 Elkies28.K28Q057.datum162 hm1) ⟨40379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum163 (mem201 Elkies28.K28Q057.datum163 hm2) ⟨40380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140402

namespace Row140403
local instance : Fact (Nat.Prime 485909) := ⟨Elkies28.K28Q057.datum165.prime⟩
noncomputable def split : SplitData 485909 where
  t0 := Elkies28.K28Q057.datum165.translatedRoot
  t1 := Elkies28.K28Q057.datum166.translatedRoot
  t2 := Elkies28.K28Q057.datum167.translatedRoot
  exponent := Elkies28.K28Q057.datum165.exponent
  root0 := Elkies28.K28Q057.datum165.root
  root1 := Elkies28.K28Q057.datum166.root
  root2 := Elkies28.K28Q057.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40382, by decide⟩ ⟨40383, by decide⟩ ⟨40384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140403) = [(40382, 2), (40383, 2), (40384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum165 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum166 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum167 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum165 (mem201 Elkies28.K28Q057.datum165 hm0) ⟨40382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum166 (mem201 Elkies28.K28Q057.datum166 hm1) ⟨40383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum167 (mem201 Elkies28.K28Q057.datum167 hm2) ⟨40384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140403

namespace Row140404
local instance : Fact (Nat.Prime 485923) := ⟨Elkies28.K28Q057.datum168.prime⟩
noncomputable def split : SplitData 485923 where
  t0 := Elkies28.K28Q057.datum168.translatedRoot
  t1 := Elkies28.K28Q057.datum169.translatedRoot
  t2 := Elkies28.K28Q057.datum170.translatedRoot
  exponent := Elkies28.K28Q057.datum168.exponent
  root0 := Elkies28.K28Q057.datum168.root
  root1 := Elkies28.K28Q057.datum169.root
  root2 := Elkies28.K28Q057.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40385, by decide⟩ ⟨40386, by decide⟩ ⟨40387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140404) = [(40385, 2), (40386, 2), (40387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum168 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum169 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum170 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum168 (mem201 Elkies28.K28Q057.datum168 hm0) ⟨40385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum169 (mem201 Elkies28.K28Q057.datum169 hm1) ⟨40386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum170 (mem201 Elkies28.K28Q057.datum170 hm2) ⟨40387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140404

namespace Row140405
local instance : Fact (Nat.Prime 485977) := ⟨Elkies28.K28Q057.datum173.prime⟩
noncomputable def split : SplitData 485977 where
  t0 := Elkies28.K28Q057.datum173.translatedRoot
  t1 := Elkies28.K28Q057.datum174.translatedRoot
  t2 := Elkies28.K28Q057.datum175.translatedRoot
  exponent := Elkies28.K28Q057.datum173.exponent
  root0 := Elkies28.K28Q057.datum173.root
  root1 := Elkies28.K28Q057.datum174.root
  root2 := Elkies28.K28Q057.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40390, by decide⟩ ⟨40391, by decide⟩ ⟨40392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140405) = [(40390, 2), (40391, 2), (40392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum173 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum174 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum175 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum173 (mem201 Elkies28.K28Q057.datum173 hm0) ⟨40390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum174 (mem201 Elkies28.K28Q057.datum174 hm1) ⟨40391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum175 (mem201 Elkies28.K28Q057.datum175 hm2) ⟨40392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140405

namespace Row140406
local instance : Fact (Nat.Prime 486037) := ⟨Elkies28.K28Q057.datum176.prime⟩
noncomputable def split : SplitData 486037 where
  t0 := Elkies28.K28Q057.datum176.translatedRoot
  t1 := Elkies28.K28Q057.datum177.translatedRoot
  t2 := Elkies28.K28Q057.datum178.translatedRoot
  exponent := Elkies28.K28Q057.datum176.exponent
  root0 := Elkies28.K28Q057.datum176.root
  root1 := Elkies28.K28Q057.datum177.root
  root2 := Elkies28.K28Q057.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40393, by decide⟩ ⟨40394, by decide⟩ ⟨40395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140406) = [(40393, 2), (40394, 2), (40395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum176 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum177 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum178 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum176 (mem201 Elkies28.K28Q057.datum176 hm0) ⟨40393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum177 (mem201 Elkies28.K28Q057.datum177 hm1) ⟨40394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum178 (mem201 Elkies28.K28Q057.datum178 hm2) ⟨40395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140406

namespace Row140407
local instance : Fact (Nat.Prime 486053) := ⟨Elkies28.K28Q057.datum179.prime⟩
noncomputable def split : SplitData 486053 where
  t0 := Elkies28.K28Q057.datum179.translatedRoot
  t1 := Elkies28.K28Q057.datum180.translatedRoot
  t2 := Elkies28.K28Q057.datum181.translatedRoot
  exponent := Elkies28.K28Q057.datum179.exponent
  root0 := Elkies28.K28Q057.datum179.root
  root1 := Elkies28.K28Q057.datum180.root
  root2 := Elkies28.K28Q057.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40396, by decide⟩ ⟨40397, by decide⟩ ⟨40398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140407) = [(40396, 2), (40397, 2), (40398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum179 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum180 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum181 ∈ Elkies28.K28C201.rawData := by simp [Elkies28.K28C201.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum179 (mem201 Elkies28.K28Q057.datum179 hm0) ⟨40396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum180 (mem201 Elkies28.K28Q057.datum180 hm1) ⟨40397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum181 (mem201 Elkies28.K28Q057.datum181 hm2) ⟨40398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140407

namespace Row140408
local instance : Fact (Nat.Prime 486071) := ⟨Elkies28.K28Q057.datum183.prime⟩
noncomputable def split : SplitData 486071 where
  t0 := Elkies28.K28Q057.datum183.translatedRoot
  t1 := Elkies28.K28Q057.datum184.translatedRoot
  t2 := Elkies28.K28Q057.datum185.translatedRoot
  exponent := Elkies28.K28Q057.datum183.exponent
  root0 := Elkies28.K28Q057.datum183.root
  root1 := Elkies28.K28Q057.datum184.root
  root2 := Elkies28.K28Q057.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40400, by decide⟩ ⟨40401, by decide⟩ ⟨40402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140408) = [(40400, 2), (40401, 2), (40402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum183 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum184 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum185 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum183 (mem202 Elkies28.K28Q057.datum183 hm0) ⟨40400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum184 (mem202 Elkies28.K28Q057.datum184 hm1) ⟨40401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum185 (mem202 Elkies28.K28Q057.datum185 hm2) ⟨40402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140408

namespace Row140409
local instance : Fact (Nat.Prime 486163) := ⟨Elkies28.K28Q057.datum190.prime⟩
noncomputable def split : SplitData 486163 where
  t0 := Elkies28.K28Q057.datum190.translatedRoot
  t1 := Elkies28.K28Q057.datum191.translatedRoot
  t2 := Elkies28.K28Q057.datum192.translatedRoot
  exponent := Elkies28.K28Q057.datum190.exponent
  root0 := Elkies28.K28Q057.datum190.root
  root1 := Elkies28.K28Q057.datum191.root
  root2 := Elkies28.K28Q057.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40407, by decide⟩ ⟨40408, by decide⟩ ⟨40409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140409) = [(40407, 2), (40408, 2), (40409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum190 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum191 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum192 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum190 (mem202 Elkies28.K28Q057.datum190 hm0) ⟨40407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum191 (mem202 Elkies28.K28Q057.datum191 hm1) ⟨40408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum192 (mem202 Elkies28.K28Q057.datum192 hm2) ⟨40409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140409

namespace Row140410
local instance : Fact (Nat.Prime 486223) := ⟨Elkies28.K28Q057.datum197.prime⟩
noncomputable def split : SplitData 486223 where
  t0 := Elkies28.K28Q057.datum197.translatedRoot
  t1 := Elkies28.K28Q057.datum198.translatedRoot
  t2 := Elkies28.K28Q057.datum199.translatedRoot
  exponent := Elkies28.K28Q057.datum197.exponent
  root0 := Elkies28.K28Q057.datum197.root
  root1 := Elkies28.K28Q057.datum198.root
  root2 := Elkies28.K28Q057.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40414, by decide⟩ ⟨40415, by decide⟩ ⟨40416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140410) = [(40414, 2), (40415, 2), (40416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum197 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum198 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum199 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum197 (mem202 Elkies28.K28Q057.datum197 hm0) ⟨40414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum198 (mem202 Elkies28.K28Q057.datum198 hm1) ⟨40415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum199 (mem202 Elkies28.K28Q057.datum199 hm2) ⟨40416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140410

namespace Row140411
local instance : Fact (Nat.Prime 486307) := ⟨Elkies28.K28Q057.datum203.prime⟩
noncomputable def split : SplitData 486307 where
  t0 := Elkies28.K28Q057.datum203.translatedRoot
  t1 := Elkies28.K28Q057.datum204.translatedRoot
  t2 := Elkies28.K28Q057.datum205.translatedRoot
  exponent := Elkies28.K28Q057.datum203.exponent
  root0 := Elkies28.K28Q057.datum203.root
  root1 := Elkies28.K28Q057.datum204.root
  root2 := Elkies28.K28Q057.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40420, by decide⟩ ⟨40421, by decide⟩ ⟨40422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140411) = [(40420, 2), (40421, 2), (40422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum203 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum204 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum205 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum203 (mem202 Elkies28.K28Q057.datum203 hm0) ⟨40420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum204 (mem202 Elkies28.K28Q057.datum204 hm1) ⟨40421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum205 (mem202 Elkies28.K28Q057.datum205 hm2) ⟨40422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140411

namespace Row140412
local instance : Fact (Nat.Prime 486389) := ⟨Elkies28.K28Q057.datum209.prime⟩
noncomputable def split : SplitData 486389 where
  t0 := Elkies28.K28Q057.datum209.translatedRoot
  t1 := Elkies28.K28Q057.datum210.translatedRoot
  t2 := Elkies28.K28Q057.datum211.translatedRoot
  exponent := Elkies28.K28Q057.datum209.exponent
  root0 := Elkies28.K28Q057.datum209.root
  root1 := Elkies28.K28Q057.datum210.root
  root2 := Elkies28.K28Q057.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40426, by decide⟩ ⟨40427, by decide⟩ ⟨40428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140412) = [(40426, 2), (40427, 2), (40428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum209 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum210 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum211 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum209 (mem202 Elkies28.K28Q057.datum209 hm0) ⟨40426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum210 (mem202 Elkies28.K28Q057.datum210 hm1) ⟨40427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum211 (mem202 Elkies28.K28Q057.datum211 hm2) ⟨40428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140412

namespace Row140413
local instance : Fact (Nat.Prime 486433) := ⟨Elkies28.K28Q057.datum213.prime⟩
noncomputable def split : SplitData 486433 where
  t0 := Elkies28.K28Q057.datum213.translatedRoot
  t1 := Elkies28.K28Q057.datum214.translatedRoot
  t2 := Elkies28.K28Q057.datum215.translatedRoot
  exponent := Elkies28.K28Q057.datum213.exponent
  root0 := Elkies28.K28Q057.datum213.root
  root1 := Elkies28.K28Q057.datum214.root
  root2 := Elkies28.K28Q057.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40430, by decide⟩ ⟨40431, by decide⟩ ⟨40432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140413) = [(40430, 2), (40431, 2), (40432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum213 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum214 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum215 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum213 (mem202 Elkies28.K28Q057.datum213 hm0) ⟨40430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum214 (mem202 Elkies28.K28Q057.datum214 hm1) ⟨40431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum215 (mem202 Elkies28.K28Q057.datum215 hm2) ⟨40432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140413

namespace Row140414
local instance : Fact (Nat.Prime 486833) := ⟨Elkies28.K28Q057.datum233.prime⟩
noncomputable def split : SplitData 486833 where
  t0 := Elkies28.K28Q057.datum233.translatedRoot
  t1 := Elkies28.K28Q057.datum234.translatedRoot
  t2 := Elkies28.K28Q057.datum235.translatedRoot
  exponent := Elkies28.K28Q057.datum233.exponent
  root0 := Elkies28.K28Q057.datum233.root
  root1 := Elkies28.K28Q057.datum234.root
  root2 := Elkies28.K28Q057.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40450, by decide⟩ ⟨40451, by decide⟩ ⟨40452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140414) = [(40450, 2), (40451, 2), (40452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum233 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum234 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum235 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum233 (mem202 Elkies28.K28Q057.datum233 hm0) ⟨40450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum234 (mem202 Elkies28.K28Q057.datum234 hm1) ⟨40451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum235 (mem202 Elkies28.K28Q057.datum235 hm2) ⟨40452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140414

namespace Row140415
local instance : Fact (Nat.Prime 487051) := ⟨Elkies28.K28Q057.datum245.prime⟩
noncomputable def split : SplitData 487051 where
  t0 := Elkies28.K28Q057.datum245.translatedRoot
  t1 := Elkies28.K28Q057.datum246.translatedRoot
  t2 := Elkies28.K28Q057.datum247.translatedRoot
  exponent := Elkies28.K28Q057.datum245.exponent
  root0 := Elkies28.K28Q057.datum245.root
  root1 := Elkies28.K28Q057.datum246.root
  root2 := Elkies28.K28Q057.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40462, by decide⟩ ⟨40463, by decide⟩ ⟨40464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140415) = [(40462, 2), (40463, 2), (40464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum245 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum246 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum247 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum245 (mem202 Elkies28.K28Q057.datum245 hm0) ⟨40462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum246 (mem202 Elkies28.K28Q057.datum246 hm1) ⟨40463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum247 (mem202 Elkies28.K28Q057.datum247 hm2) ⟨40464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140415

namespace Row140416
local instance : Fact (Nat.Prime 487093) := ⟨Elkies28.K28Q057.datum250.prime⟩
noncomputable def split : SplitData 487093 where
  t0 := Elkies28.K28Q057.datum250.translatedRoot
  t1 := Elkies28.K28Q057.datum251.translatedRoot
  t2 := Elkies28.K28Q057.datum252.translatedRoot
  exponent := Elkies28.K28Q057.datum250.exponent
  root0 := Elkies28.K28Q057.datum250.root
  root1 := Elkies28.K28Q057.datum251.root
  root2 := Elkies28.K28Q057.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40467, by decide⟩ ⟨40468, by decide⟩ ⟨40469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140416) = [(40467, 2), (40468, 2), (40469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum250 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum251 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum252 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum250 (mem202 Elkies28.K28Q057.datum250 hm0) ⟨40467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum251 (mem202 Elkies28.K28Q057.datum251 hm1) ⟨40468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum252 (mem202 Elkies28.K28Q057.datum252 hm2) ⟨40469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140416

namespace Row140417
local instance : Fact (Nat.Prime 487219) := ⟨Elkies28.K28Q057.datum258.prime⟩
noncomputable def split : SplitData 487219 where
  t0 := Elkies28.K28Q057.datum258.translatedRoot
  t1 := Elkies28.K28Q057.datum259.translatedRoot
  t2 := Elkies28.K28Q057.datum260.translatedRoot
  exponent := Elkies28.K28Q057.datum258.exponent
  root0 := Elkies28.K28Q057.datum258.root
  root1 := Elkies28.K28Q057.datum259.root
  root2 := Elkies28.K28Q057.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40475, by decide⟩ ⟨40476, by decide⟩ ⟨40477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140417) = [(40475, 2), (40476, 2), (40477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum258 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum259 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum260 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum258 (mem202 Elkies28.K28Q057.datum258 hm0) ⟨40475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum259 (mem202 Elkies28.K28Q057.datum259 hm1) ⟨40476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum260 (mem202 Elkies28.K28Q057.datum260 hm2) ⟨40477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140417

namespace Row140418
local instance : Fact (Nat.Prime 487423) := ⟨Elkies28.K28Q057.datum269.prime⟩
noncomputable def split : SplitData 487423 where
  t0 := Elkies28.K28Q057.datum269.translatedRoot
  t1 := Elkies28.K28Q057.datum270.translatedRoot
  t2 := Elkies28.K28Q057.datum271.translatedRoot
  exponent := Elkies28.K28Q057.datum269.exponent
  root0 := Elkies28.K28Q057.datum269.root
  root1 := Elkies28.K28Q057.datum270.root
  root2 := Elkies28.K28Q057.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40486, by decide⟩ ⟨40487, by decide⟩ ⟨40488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140418) = [(40486, 2), (40487, 2), (40488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum269 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum270 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum271 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum269 (mem202 Elkies28.K28Q057.datum269 hm0) ⟨40486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum270 (mem202 Elkies28.K28Q057.datum270 hm1) ⟨40487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum271 (mem202 Elkies28.K28Q057.datum271 hm2) ⟨40488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140418

namespace Row140419
local instance : Fact (Nat.Prime 487457) := ⟨Elkies28.K28Q057.datum275.prime⟩
noncomputable def split : SplitData 487457 where
  t0 := Elkies28.K28Q057.datum275.translatedRoot
  t1 := Elkies28.K28Q057.datum276.translatedRoot
  t2 := Elkies28.K28Q057.datum277.translatedRoot
  exponent := Elkies28.K28Q057.datum275.exponent
  root0 := Elkies28.K28Q057.datum275.root
  root1 := Elkies28.K28Q057.datum276.root
  root2 := Elkies28.K28Q057.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40492, by decide⟩ ⟨40493, by decide⟩ ⟨40494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140419) = [(40492, 2), (40493, 2), (40494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum275 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum276 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum277 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum275 (mem202 Elkies28.K28Q057.datum275 hm0) ⟨40492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum276 (mem202 Elkies28.K28Q057.datum276 hm1) ⟨40493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum277 (mem202 Elkies28.K28Q057.datum277 hm2) ⟨40494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140419

namespace Row140420
local instance : Fact (Nat.Prime 487741) := ⟨Elkies28.K28Q057.datum291.prime⟩
noncomputable def split : SplitData 487741 where
  t0 := Elkies28.K28Q057.datum291.translatedRoot
  t1 := Elkies28.K28Q057.datum292.translatedRoot
  t2 := Elkies28.K28Q057.datum293.translatedRoot
  exponent := Elkies28.K28Q057.datum291.exponent
  root0 := Elkies28.K28Q057.datum291.root
  root1 := Elkies28.K28Q057.datum292.root
  root2 := Elkies28.K28Q057.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40508, by decide⟩ ⟨40509, by decide⟩ ⟨40510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140420) = [(40508, 2), (40509, 2), (40510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum291 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum292 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum293 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum291 (mem202 Elkies28.K28Q057.datum291 hm0) ⟨40508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum292 (mem202 Elkies28.K28Q057.datum292 hm1) ⟨40509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum293 (mem202 Elkies28.K28Q057.datum293 hm2) ⟨40510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140420

namespace Row140421
local instance : Fact (Nat.Prime 487973) := ⟨Elkies28.K28Q057.datum303.prime⟩
noncomputable def split : SplitData 487973 where
  t0 := Elkies28.K28Q057.datum303.translatedRoot
  t1 := Elkies28.K28Q057.datum304.translatedRoot
  t2 := Elkies28.K28Q057.datum305.translatedRoot
  exponent := Elkies28.K28Q057.datum303.exponent
  root0 := Elkies28.K28Q057.datum303.root
  root1 := Elkies28.K28Q057.datum304.root
  root2 := Elkies28.K28Q057.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40520, by decide⟩ ⟨40521, by decide⟩ ⟨40522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140421) = [(40520, 2), (40521, 2), (40522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum303 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum304 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum305 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum303 (mem202 Elkies28.K28Q057.datum303 hm0) ⟨40520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum304 (mem202 Elkies28.K28Q057.datum304 hm1) ⟨40521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum305 (mem202 Elkies28.K28Q057.datum305 hm2) ⟨40522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140421

namespace Row140422
local instance : Fact (Nat.Prime 488021) := ⟨Elkies28.K28Q057.datum309.prime⟩
noncomputable def split : SplitData 488021 where
  t0 := Elkies28.K28Q057.datum309.translatedRoot
  t1 := Elkies28.K28Q057.datum310.translatedRoot
  t2 := Elkies28.K28Q057.datum311.translatedRoot
  exponent := Elkies28.K28Q057.datum309.exponent
  root0 := Elkies28.K28Q057.datum309.root
  root1 := Elkies28.K28Q057.datum310.root
  root2 := Elkies28.K28Q057.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40526, by decide⟩ ⟨40527, by decide⟩ ⟨40528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140422) = [(40526, 2), (40527, 2), (40528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum309 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum310 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum311 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum309 (mem202 Elkies28.K28Q057.datum309 hm0) ⟨40526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum310 (mem202 Elkies28.K28Q057.datum310 hm1) ⟨40527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum311 (mem202 Elkies28.K28Q057.datum311 hm2) ⟨40528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140422

namespace Row140423
local instance : Fact (Nat.Prime 488149) := ⟨Elkies28.K28Q057.datum313.prime⟩
noncomputable def split : SplitData 488149 where
  t0 := Elkies28.K28Q057.datum313.translatedRoot
  t1 := Elkies28.K28Q057.datum314.translatedRoot
  t2 := Elkies28.K28Q057.datum315.translatedRoot
  exponent := Elkies28.K28Q057.datum313.exponent
  root0 := Elkies28.K28Q057.datum313.root
  root1 := Elkies28.K28Q057.datum314.root
  root2 := Elkies28.K28Q057.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40530, by decide⟩ ⟨40531, by decide⟩ ⟨40532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140423) = [(40530, 2), (40531, 2), (40532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum313 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum314 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum315 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum313 (mem202 Elkies28.K28Q057.datum313 hm0) ⟨40530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum314 (mem202 Elkies28.K28Q057.datum314 hm1) ⟨40531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum315 (mem202 Elkies28.K28Q057.datum315 hm2) ⟨40532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140423

namespace Row140424
local instance : Fact (Nat.Prime 488161) := ⟨Elkies28.K28Q057.datum316.prime⟩
noncomputable def split : SplitData 488161 where
  t0 := Elkies28.K28Q057.datum316.translatedRoot
  t1 := Elkies28.K28Q057.datum317.translatedRoot
  t2 := Elkies28.K28Q057.datum318.translatedRoot
  exponent := Elkies28.K28Q057.datum316.exponent
  root0 := Elkies28.K28Q057.datum316.root
  root1 := Elkies28.K28Q057.datum317.root
  root2 := Elkies28.K28Q057.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40533, by decide⟩ ⟨40534, by decide⟩ ⟨40535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140424) = [(40533, 2), (40534, 2), (40535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum316 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum317 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum318 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum316 (mem202 Elkies28.K28Q057.datum316 hm0) ⟨40533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum317 (mem202 Elkies28.K28Q057.datum317 hm1) ⟨40534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum318 (mem202 Elkies28.K28Q057.datum318 hm2) ⟨40535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140424

namespace Row140425
local instance : Fact (Nat.Prime 488197) := ⟨Elkies28.K28Q057.datum319.prime⟩
noncomputable def split : SplitData 488197 where
  t0 := Elkies28.K28Q057.datum319.translatedRoot
  t1 := Elkies28.K28Q057.datum320.translatedRoot
  t2 := Elkies28.K28Q057.datum321.translatedRoot
  exponent := Elkies28.K28Q057.datum319.exponent
  root0 := Elkies28.K28Q057.datum319.root
  root1 := Elkies28.K28Q057.datum320.root
  root2 := Elkies28.K28Q057.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40536, by decide⟩ ⟨40537, by decide⟩ ⟨40538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140425) = [(40536, 2), (40537, 2), (40538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum319 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum320 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum321 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum319 (mem202 Elkies28.K28Q057.datum319 hm0) ⟨40536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum320 (mem202 Elkies28.K28Q057.datum320 hm1) ⟨40537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum321 (mem202 Elkies28.K28Q057.datum321 hm2) ⟨40538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140425

namespace Row140426
local instance : Fact (Nat.Prime 488287) := ⟨Elkies28.K28Q057.datum329.prime⟩
noncomputable def split : SplitData 488287 where
  t0 := Elkies28.K28Q057.datum329.translatedRoot
  t1 := Elkies28.K28Q057.datum330.translatedRoot
  t2 := Elkies28.K28Q057.datum331.translatedRoot
  exponent := Elkies28.K28Q057.datum329.exponent
  root0 := Elkies28.K28Q057.datum329.root
  root1 := Elkies28.K28Q057.datum330.root
  root2 := Elkies28.K28Q057.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40546, by decide⟩ ⟨40547, by decide⟩ ⟨40548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140426) = [(40546, 2), (40547, 2), (40548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum329 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum330 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum331 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum329 (mem202 Elkies28.K28Q057.datum329 hm0) ⟨40546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum330 (mem202 Elkies28.K28Q057.datum330 hm1) ⟨40547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum331 (mem202 Elkies28.K28Q057.datum331 hm2) ⟨40548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140426

namespace Row140427
local instance : Fact (Nat.Prime 488333) := ⟨Elkies28.K28Q057.datum334.prime⟩
noncomputable def split : SplitData 488333 where
  t0 := Elkies28.K28Q057.datum334.translatedRoot
  t1 := Elkies28.K28Q057.datum335.translatedRoot
  t2 := Elkies28.K28Q057.datum336.translatedRoot
  exponent := Elkies28.K28Q057.datum334.exponent
  root0 := Elkies28.K28Q057.datum334.root
  root1 := Elkies28.K28Q057.datum335.root
  root2 := Elkies28.K28Q057.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40551, by decide⟩ ⟨40552, by decide⟩ ⟨40553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140427) = [(40551, 2), (40552, 2), (40553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum334 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum335 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum336 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum334 (mem202 Elkies28.K28Q057.datum334 hm0) ⟨40551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum335 (mem202 Elkies28.K28Q057.datum335 hm1) ⟨40552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum336 (mem202 Elkies28.K28Q057.datum336 hm2) ⟨40553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140427

namespace Row140428
local instance : Fact (Nat.Prime 488381) := ⟨Elkies28.K28Q057.datum339.prime⟩
noncomputable def split : SplitData 488381 where
  t0 := Elkies28.K28Q057.datum339.translatedRoot
  t1 := Elkies28.K28Q057.datum340.translatedRoot
  t2 := Elkies28.K28Q057.datum341.translatedRoot
  exponent := Elkies28.K28Q057.datum339.exponent
  root0 := Elkies28.K28Q057.datum339.root
  root1 := Elkies28.K28Q057.datum340.root
  root2 := Elkies28.K28Q057.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40556, by decide⟩ ⟨40557, by decide⟩ ⟨40558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140428) = [(40556, 2), (40557, 2), (40558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum339 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum340 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum341 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum339 (mem202 Elkies28.K28Q057.datum339 hm0) ⟨40556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum340 (mem202 Elkies28.K28Q057.datum340 hm1) ⟨40557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum341 (mem202 Elkies28.K28Q057.datum341 hm2) ⟨40558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140428

namespace Row140429
local instance : Fact (Nat.Prime 488399) := ⟨Elkies28.K28Q057.datum342.prime⟩
noncomputable def split : SplitData 488399 where
  t0 := Elkies28.K28Q057.datum342.translatedRoot
  t1 := Elkies28.K28Q057.datum343.translatedRoot
  t2 := Elkies28.K28Q057.datum344.translatedRoot
  exponent := Elkies28.K28Q057.datum342.exponent
  root0 := Elkies28.K28Q057.datum342.root
  root1 := Elkies28.K28Q057.datum343.root
  root2 := Elkies28.K28Q057.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40559, by decide⟩ ⟨40560, by decide⟩ ⟨40561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140429) = [(40559, 2), (40560, 2), (40561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum342 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum343 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum344 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum342 (mem202 Elkies28.K28Q057.datum342 hm0) ⟨40559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum343 (mem202 Elkies28.K28Q057.datum343 hm1) ⟨40560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum344 (mem202 Elkies28.K28Q057.datum344 hm2) ⟨40561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140429

namespace Row140430
local instance : Fact (Nat.Prime 488417) := ⟨Elkies28.K28Q057.datum347.prime⟩
noncomputable def split : SplitData 488417 where
  t0 := Elkies28.K28Q057.datum347.translatedRoot
  t1 := Elkies28.K28Q057.datum348.translatedRoot
  t2 := Elkies28.K28Q057.datum349.translatedRoot
  exponent := Elkies28.K28Q057.datum347.exponent
  root0 := Elkies28.K28Q057.datum347.root
  root1 := Elkies28.K28Q057.datum348.root
  root2 := Elkies28.K28Q057.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40564, by decide⟩ ⟨40565, by decide⟩ ⟨40566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140430) = [(40564, 2), (40565, 2), (40566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum347 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum348 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum349 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum347 (mem202 Elkies28.K28Q057.datum347 hm0) ⟨40564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum348 (mem202 Elkies28.K28Q057.datum348 hm1) ⟨40565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum349 (mem202 Elkies28.K28Q057.datum349 hm2) ⟨40566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140430

namespace Row140431
local instance : Fact (Nat.Prime 488473) := ⟨Elkies28.K28Q057.datum353.prime⟩
noncomputable def split : SplitData 488473 where
  t0 := Elkies28.K28Q057.datum353.translatedRoot
  t1 := Elkies28.K28Q057.datum354.translatedRoot
  t2 := Elkies28.K28Q057.datum355.translatedRoot
  exponent := Elkies28.K28Q057.datum353.exponent
  root0 := Elkies28.K28Q057.datum353.root
  root1 := Elkies28.K28Q057.datum354.root
  root2 := Elkies28.K28Q057.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40570, by decide⟩ ⟨40571, by decide⟩ ⟨40572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140431) = [(40570, 2), (40571, 2), (40572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum353 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum354 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum355 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum353 (mem202 Elkies28.K28Q057.datum353 hm0) ⟨40570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum354 (mem202 Elkies28.K28Q057.datum354 hm1) ⟨40571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum355 (mem202 Elkies28.K28Q057.datum355 hm2) ⟨40572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140431

namespace Row140432
local instance : Fact (Nat.Prime 488633) := ⟨Elkies28.K28Q057.datum361.prime⟩
noncomputable def split : SplitData 488633 where
  t0 := Elkies28.K28Q057.datum361.translatedRoot
  t1 := Elkies28.K28Q057.datum362.translatedRoot
  t2 := Elkies28.K28Q057.datum363.translatedRoot
  exponent := Elkies28.K28Q057.datum361.exponent
  root0 := Elkies28.K28Q057.datum361.root
  root1 := Elkies28.K28Q057.datum362.root
  root2 := Elkies28.K28Q057.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40578, by decide⟩ ⟨40579, by decide⟩ ⟨40580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140432) = [(40578, 2), (40579, 2), (40580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum361 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum362 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum363 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum361 (mem202 Elkies28.K28Q057.datum361 hm0) ⟨40578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum362 (mem202 Elkies28.K28Q057.datum362 hm1) ⟨40579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum363 (mem202 Elkies28.K28Q057.datum363 hm2) ⟨40580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140432

namespace Row140433
local instance : Fact (Nat.Prime 488641) := ⟨Elkies28.K28Q057.datum364.prime⟩
noncomputable def split : SplitData 488641 where
  t0 := Elkies28.K28Q057.datum364.translatedRoot
  t1 := Elkies28.K28Q057.datum365.translatedRoot
  t2 := Elkies28.K28Q057.datum366.translatedRoot
  exponent := Elkies28.K28Q057.datum364.exponent
  root0 := Elkies28.K28Q057.datum364.root
  root1 := Elkies28.K28Q057.datum365.root
  root2 := Elkies28.K28Q057.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40581, by decide⟩ ⟨40582, by decide⟩ ⟨40583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140433) = [(40581, 2), (40582, 2), (40583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum364 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum365 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum366 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum364 (mem202 Elkies28.K28Q057.datum364 hm0) ⟨40581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum365 (mem202 Elkies28.K28Q057.datum365 hm1) ⟨40582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum366 (mem202 Elkies28.K28Q057.datum366 hm2) ⟨40583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140433

namespace Row140434
local instance : Fact (Nat.Prime 488723) := ⟨Elkies28.K28Q057.datum371.prime⟩
noncomputable def split : SplitData 488723 where
  t0 := Elkies28.K28Q057.datum371.translatedRoot
  t1 := Elkies28.K28Q057.datum372.translatedRoot
  t2 := Elkies28.K28Q057.datum373.translatedRoot
  exponent := Elkies28.K28Q057.datum371.exponent
  root0 := Elkies28.K28Q057.datum371.root
  root1 := Elkies28.K28Q057.datum372.root
  root2 := Elkies28.K28Q057.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40588, by decide⟩ ⟨40589, by decide⟩ ⟨40590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140434) = [(40588, 2), (40589, 2), (40590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum371 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum372 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum373 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum371 (mem202 Elkies28.K28Q057.datum371 hm0) ⟨40588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum372 (mem202 Elkies28.K28Q057.datum372 hm1) ⟨40589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum373 (mem202 Elkies28.K28Q057.datum373 hm2) ⟨40590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140434

namespace Row140435
local instance : Fact (Nat.Prime 488743) := ⟨Elkies28.K28Q057.datum374.prime⟩
noncomputable def split : SplitData 488743 where
  t0 := Elkies28.K28Q057.datum374.translatedRoot
  t1 := Elkies28.K28Q057.datum375.translatedRoot
  t2 := Elkies28.K28Q057.datum376.translatedRoot
  exponent := Elkies28.K28Q057.datum374.exponent
  root0 := Elkies28.K28Q057.datum374.root
  root1 := Elkies28.K28Q057.datum375.root
  root2 := Elkies28.K28Q057.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40591, by decide⟩ ⟨40592, by decide⟩ ⟨40593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140435) = [(40591, 2), (40592, 2), (40593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum374 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum375 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum376 ∈ Elkies28.K28C202.rawData := by simp [Elkies28.K28C202.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum374 (mem202 Elkies28.K28Q057.datum374 hm0) ⟨40591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum375 (mem202 Elkies28.K28Q057.datum375 hm1) ⟨40592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum376 (mem202 Elkies28.K28Q057.datum376 hm2) ⟨40593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140435

namespace Row140436
local instance : Fact (Nat.Prime 488879) := ⟨Elkies28.K28Q057.datum383.prime⟩
noncomputable def split : SplitData 488879 where
  t0 := Elkies28.K28Q057.datum383.translatedRoot
  t1 := Elkies28.K28Q057.datum384.translatedRoot
  t2 := Elkies28.K28Q057.datum385.translatedRoot
  exponent := Elkies28.K28Q057.datum383.exponent
  root0 := Elkies28.K28Q057.datum383.root
  root1 := Elkies28.K28Q057.datum384.root
  root2 := Elkies28.K28Q057.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40600, by decide⟩ ⟨40601, by decide⟩ ⟨40602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140436) = [(40600, 2), (40601, 2), (40602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum383 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum384 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum385 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum383 (mem203 Elkies28.K28Q057.datum383 hm0) ⟨40600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum384 (mem203 Elkies28.K28Q057.datum384 hm1) ⟨40601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum385 (mem203 Elkies28.K28Q057.datum385 hm2) ⟨40602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140436

namespace Row140437
local instance : Fact (Nat.Prime 489113) := ⟨Elkies28.K28Q057.datum397.prime⟩
noncomputable def split : SplitData 489113 where
  t0 := Elkies28.K28Q057.datum397.translatedRoot
  t1 := Elkies28.K28Q057.datum398.translatedRoot
  t2 := Elkies28.K28Q057.datum399.translatedRoot
  exponent := Elkies28.K28Q057.datum397.exponent
  root0 := Elkies28.K28Q057.datum397.root
  root1 := Elkies28.K28Q057.datum398.root
  root2 := Elkies28.K28Q057.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40614, by decide⟩ ⟨40615, by decide⟩ ⟨40616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140437) = [(40614, 2), (40615, 2), (40616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum397 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum398 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q057.datum399 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q057.datum397 (mem203 Elkies28.K28Q057.datum397 hm0) ⟨40614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum398 (mem203 Elkies28.K28Q057.datum398 hm1) ⟨40615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q057.datum399 (mem203 Elkies28.K28Q057.datum399 hm2) ⟨40616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140437

namespace Row140438
local instance : Fact (Nat.Prime 489157) := ⟨Elkies28.K28Q058.datum000.prime⟩
noncomputable def split : SplitData 489157 where
  t0 := Elkies28.K28Q058.datum000.translatedRoot
  t1 := Elkies28.K28Q058.datum001.translatedRoot
  t2 := Elkies28.K28Q058.datum002.translatedRoot
  exponent := Elkies28.K28Q058.datum000.exponent
  root0 := Elkies28.K28Q058.datum000.root
  root1 := Elkies28.K28Q058.datum001.root
  root2 := Elkies28.K28Q058.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40617, by decide⟩ ⟨40618, by decide⟩ ⟨40619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140438) = [(40617, 2), (40618, 2), (40619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum000 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum001 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum002 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum000 (mem203 Elkies28.K28Q058.datum000 hm0) ⟨40617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum001 (mem203 Elkies28.K28Q058.datum001 hm1) ⟨40618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum002 (mem203 Elkies28.K28Q058.datum002 hm2) ⟨40619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140438

namespace Row140439
local instance : Fact (Nat.Prime 489179) := ⟨Elkies28.K28Q058.datum004.prime⟩
noncomputable def split : SplitData 489179 where
  t0 := Elkies28.K28Q058.datum004.translatedRoot
  t1 := Elkies28.K28Q058.datum005.translatedRoot
  t2 := Elkies28.K28Q058.datum006.translatedRoot
  exponent := Elkies28.K28Q058.datum004.exponent
  root0 := Elkies28.K28Q058.datum004.root
  root1 := Elkies28.K28Q058.datum005.root
  root2 := Elkies28.K28Q058.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40621, by decide⟩ ⟨40622, by decide⟩ ⟨40623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140439) = [(40621, 2), (40622, 2), (40623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum004 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum005 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum006 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum004 (mem203 Elkies28.K28Q058.datum004 hm0) ⟨40621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum005 (mem203 Elkies28.K28Q058.datum005 hm1) ⟨40622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum006 (mem203 Elkies28.K28Q058.datum006 hm2) ⟨40623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140439

namespace Row140440
local instance : Fact (Nat.Prime 489283) := ⟨Elkies28.K28Q058.datum013.prime⟩
noncomputable def split : SplitData 489283 where
  t0 := Elkies28.K28Q058.datum013.translatedRoot
  t1 := Elkies28.K28Q058.datum014.translatedRoot
  t2 := Elkies28.K28Q058.datum015.translatedRoot
  exponent := Elkies28.K28Q058.datum013.exponent
  root0 := Elkies28.K28Q058.datum013.root
  root1 := Elkies28.K28Q058.datum014.root
  root2 := Elkies28.K28Q058.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40630, by decide⟩ ⟨40631, by decide⟩ ⟨40632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140440) = [(40630, 2), (40631, 2), (40632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum013 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum014 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum015 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum013 (mem203 Elkies28.K28Q058.datum013 hm0) ⟨40630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum014 (mem203 Elkies28.K28Q058.datum014 hm1) ⟨40631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum015 (mem203 Elkies28.K28Q058.datum015 hm2) ⟨40632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140440

namespace Row140441
local instance : Fact (Nat.Prime 489539) := ⟨Elkies28.K28Q058.datum026.prime⟩
noncomputable def split : SplitData 489539 where
  t0 := Elkies28.K28Q058.datum026.translatedRoot
  t1 := Elkies28.K28Q058.datum027.translatedRoot
  t2 := Elkies28.K28Q058.datum028.translatedRoot
  exponent := Elkies28.K28Q058.datum026.exponent
  root0 := Elkies28.K28Q058.datum026.root
  root1 := Elkies28.K28Q058.datum027.root
  root2 := Elkies28.K28Q058.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40643, by decide⟩ ⟨40644, by decide⟩ ⟨40645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140441) = [(40643, 2), (40644, 2), (40645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum026 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum027 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum028 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum026 (mem203 Elkies28.K28Q058.datum026 hm0) ⟨40643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum027 (mem203 Elkies28.K28Q058.datum027 hm1) ⟨40644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum028 (mem203 Elkies28.K28Q058.datum028 hm2) ⟨40645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140441

namespace Row140442
local instance : Fact (Nat.Prime 489571) := ⟨Elkies28.K28Q058.datum029.prime⟩
noncomputable def split : SplitData 489571 where
  t0 := Elkies28.K28Q058.datum029.translatedRoot
  t1 := Elkies28.K28Q058.datum030.translatedRoot
  t2 := Elkies28.K28Q058.datum031.translatedRoot
  exponent := Elkies28.K28Q058.datum029.exponent
  root0 := Elkies28.K28Q058.datum029.root
  root1 := Elkies28.K28Q058.datum030.root
  root2 := Elkies28.K28Q058.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40646, by decide⟩ ⟨40647, by decide⟩ ⟨40648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140442) = [(40646, 2), (40647, 2), (40648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum029 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum030 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum031 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum029 (mem203 Elkies28.K28Q058.datum029 hm0) ⟨40646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum030 (mem203 Elkies28.K28Q058.datum030 hm1) ⟨40647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum031 (mem203 Elkies28.K28Q058.datum031 hm2) ⟨40648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140442

namespace Row140443
local instance : Fact (Nat.Prime 489653) := ⟨Elkies28.K28Q058.datum034.prime⟩
noncomputable def split : SplitData 489653 where
  t0 := Elkies28.K28Q058.datum034.translatedRoot
  t1 := Elkies28.K28Q058.datum035.translatedRoot
  t2 := Elkies28.K28Q058.datum036.translatedRoot
  exponent := Elkies28.K28Q058.datum034.exponent
  root0 := Elkies28.K28Q058.datum034.root
  root1 := Elkies28.K28Q058.datum035.root
  root2 := Elkies28.K28Q058.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40651, by decide⟩ ⟨40652, by decide⟩ ⟨40653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140443) = [(40651, 2), (40652, 2), (40653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum034 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum035 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum036 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum034 (mem203 Elkies28.K28Q058.datum034 hm0) ⟨40651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum035 (mem203 Elkies28.K28Q058.datum035 hm1) ⟨40652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum036 (mem203 Elkies28.K28Q058.datum036 hm2) ⟨40653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140443

namespace Row140444
local instance : Fact (Nat.Prime 489803) := ⟨Elkies28.K28Q058.datum042.prime⟩
noncomputable def split : SplitData 489803 where
  t0 := Elkies28.K28Q058.datum042.translatedRoot
  t1 := Elkies28.K28Q058.datum043.translatedRoot
  t2 := Elkies28.K28Q058.datum044.translatedRoot
  exponent := Elkies28.K28Q058.datum042.exponent
  root0 := Elkies28.K28Q058.datum042.root
  root1 := Elkies28.K28Q058.datum043.root
  root2 := Elkies28.K28Q058.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40659, by decide⟩ ⟨40660, by decide⟩ ⟨40661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140444) = [(40659, 2), (40660, 2), (40661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum042 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum043 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum044 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum042 (mem203 Elkies28.K28Q058.datum042 hm0) ⟨40659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum043 (mem203 Elkies28.K28Q058.datum043 hm1) ⟨40660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum044 (mem203 Elkies28.K28Q058.datum044 hm2) ⟨40661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140444

namespace Row140445
local instance : Fact (Nat.Prime 489817) := ⟨Elkies28.K28Q058.datum045.prime⟩
noncomputable def split : SplitData 489817 where
  t0 := Elkies28.K28Q058.datum045.translatedRoot
  t1 := Elkies28.K28Q058.datum046.translatedRoot
  t2 := Elkies28.K28Q058.datum047.translatedRoot
  exponent := Elkies28.K28Q058.datum045.exponent
  root0 := Elkies28.K28Q058.datum045.root
  root1 := Elkies28.K28Q058.datum046.root
  root2 := Elkies28.K28Q058.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40662, by decide⟩ ⟨40663, by decide⟩ ⟨40664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140445) = [(40662, 2), (40663, 2), (40664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum045 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum046 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum047 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum045 (mem203 Elkies28.K28Q058.datum045 hm0) ⟨40662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum046 (mem203 Elkies28.K28Q058.datum046 hm1) ⟨40663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum047 (mem203 Elkies28.K28Q058.datum047 hm2) ⟨40664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140445

namespace Row140446
local instance : Fact (Nat.Prime 489869) := ⟨Elkies28.K28Q058.datum052.prime⟩
noncomputable def split : SplitData 489869 where
  t0 := Elkies28.K28Q058.datum052.translatedRoot
  t1 := Elkies28.K28Q058.datum053.translatedRoot
  t2 := Elkies28.K28Q058.datum054.translatedRoot
  exponent := Elkies28.K28Q058.datum052.exponent
  root0 := Elkies28.K28Q058.datum052.root
  root1 := Elkies28.K28Q058.datum053.root
  root2 := Elkies28.K28Q058.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40669, by decide⟩ ⟨40670, by decide⟩ ⟨40671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140446) = [(40669, 2), (40670, 2), (40671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum052 (mem203 Elkies28.K28Q058.datum052 hm0) ⟨40669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum053 (mem203 Elkies28.K28Q058.datum053 hm1) ⟨40670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum054 (mem203 Elkies28.K28Q058.datum054 hm2) ⟨40671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140446

namespace Row140447
local instance : Fact (Nat.Prime 489887) := ⟨Elkies28.K28Q058.datum056.prime⟩
noncomputable def split : SplitData 489887 where
  t0 := Elkies28.K28Q058.datum056.translatedRoot
  t1 := Elkies28.K28Q058.datum057.translatedRoot
  t2 := Elkies28.K28Q058.datum058.translatedRoot
  exponent := Elkies28.K28Q058.datum056.exponent
  root0 := Elkies28.K28Q058.datum056.root
  root1 := Elkies28.K28Q058.datum057.root
  root2 := Elkies28.K28Q058.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40673, by decide⟩ ⟨40674, by decide⟩ ⟨40675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140447) = [(40673, 2), (40674, 2), (40675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum056 (mem203 Elkies28.K28Q058.datum056 hm0) ⟨40673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum057 (mem203 Elkies28.K28Q058.datum057 hm1) ⟨40674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum058 (mem203 Elkies28.K28Q058.datum058 hm2) ⟨40675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140447

def part000 : List (Fin 149155) := [rowFin 140348, rowFin 140349, rowFin 140350, rowFin 140351, rowFin 140352, rowFin 140353, rowFin 140354, rowFin 140355, rowFin 140356, rowFin 140357]

def part001 : List (Fin 149155) := [rowFin 140358, rowFin 140359, rowFin 140360, rowFin 140361, rowFin 140362, rowFin 140363, rowFin 140364, rowFin 140365, rowFin 140366, rowFin 140367]

def part002 : List (Fin 149155) := [rowFin 140368, rowFin 140369, rowFin 140370, rowFin 140371, rowFin 140372, rowFin 140373, rowFin 140374, rowFin 140375, rowFin 140376, rowFin 140377]

def part003 : List (Fin 149155) := [rowFin 140378, rowFin 140379, rowFin 140380, rowFin 140381, rowFin 140382, rowFin 140383, rowFin 140384, rowFin 140385, rowFin 140386, rowFin 140387]

def part004 : List (Fin 149155) := [rowFin 140388, rowFin 140389, rowFin 140390, rowFin 140391, rowFin 140392, rowFin 140393, rowFin 140394, rowFin 140395, rowFin 140396, rowFin 140397]

def part005 : List (Fin 149155) := [rowFin 140398, rowFin 140399, rowFin 140400, rowFin 140401, rowFin 140402, rowFin 140403, rowFin 140404, rowFin 140405, rowFin 140406, rowFin 140407]

def part006 : List (Fin 149155) := [rowFin 140408, rowFin 140409, rowFin 140410, rowFin 140411, rowFin 140412, rowFin 140413, rowFin 140414, rowFin 140415, rowFin 140416, rowFin 140417]

def part007 : List (Fin 149155) := [rowFin 140418, rowFin 140419, rowFin 140420, rowFin 140421, rowFin 140422, rowFin 140423, rowFin 140424, rowFin 140425, rowFin 140426, rowFin 140427]

def part008 : List (Fin 149155) := [rowFin 140428, rowFin 140429, rowFin 140430, rowFin 140431, rowFin 140432, rowFin 140433, rowFin 140434, rowFin 140435, rowFin 140436, rowFin 140437]

def part009 : List (Fin 149155) := [rowFin 140438, rowFin 140439, rowFin 140440, rowFin 140441, rowFin 140442, rowFin 140443, rowFin 140444, rowFin 140445, rowFin 140446, rowFin 140447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140348.done (And.intro Row140349.done (And.intro Row140350.done (And.intro Row140351.done (And.intro Row140352.done (And.intro Row140353.done (And.intro Row140354.done (And.intro Row140355.done (And.intro Row140356.done (Row140357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140358.done (And.intro Row140359.done (And.intro Row140360.done (And.intro Row140361.done (And.intro Row140362.done (And.intro Row140363.done (And.intro Row140364.done (And.intro Row140365.done (And.intro Row140366.done (Row140367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140368.done (And.intro Row140369.done (And.intro Row140370.done (And.intro Row140371.done (And.intro Row140372.done (And.intro Row140373.done (And.intro Row140374.done (And.intro Row140375.done (And.intro Row140376.done (Row140377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140378.done (And.intro Row140379.done (And.intro Row140380.done (And.intro Row140381.done (And.intro Row140382.done (And.intro Row140383.done (And.intro Row140384.done (And.intro Row140385.done (And.intro Row140386.done (Row140387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140388.done (And.intro Row140389.done (And.intro Row140390.done (And.intro Row140391.done (And.intro Row140392.done (And.intro Row140393.done (And.intro Row140394.done (And.intro Row140395.done (And.intro Row140396.done (Row140397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140398.done (And.intro Row140399.done (And.intro Row140400.done (And.intro Row140401.done (And.intro Row140402.done (And.intro Row140403.done (And.intro Row140404.done (And.intro Row140405.done (And.intro Row140406.done (Row140407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140408.done (And.intro Row140409.done (And.intro Row140410.done (And.intro Row140411.done (And.intro Row140412.done (And.intro Row140413.done (And.intro Row140414.done (And.intro Row140415.done (And.intro Row140416.done (Row140417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140418.done (And.intro Row140419.done (And.intro Row140420.done (And.intro Row140421.done (And.intro Row140422.done (And.intro Row140423.done (And.intro Row140424.done (And.intro Row140425.done (And.intro Row140426.done (Row140427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140428.done (And.intro Row140429.done (And.intro Row140430.done (And.intro Row140431.done (And.intro Row140432.done (And.intro Row140433.done (And.intro Row140434.done (And.intro Row140435.done (And.intro Row140436.done (Row140437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140438.done (And.intro Row140439.done (And.intro Row140440.done (And.intro Row140441.done (And.intro Row140442.done (And.intro Row140443.done (And.intro Row140444.done (And.intro Row140445.done (And.intro Row140446.done (Row140447.done)))))))))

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
end Elkies28.ScalarShards.G068
