import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q062
import roots.K28Q063
import roots.K28Q064

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G072
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem212 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C212.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem213 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C213.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem214 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C214.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem215 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C215.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

namespace Row140748
local instance : Fact (Nat.Prime 514243) := ⟨Elkies28.K28Q062.datum257.prime⟩
noncomputable def split : SplitData 514243 where
  t0 := Elkies28.K28Q062.datum257.translatedRoot
  t1 := Elkies28.K28Q062.datum258.translatedRoot
  t2 := Elkies28.K28Q062.datum259.translatedRoot
  exponent := Elkies28.K28Q062.datum257.exponent
  root0 := Elkies28.K28Q062.datum257.root
  root1 := Elkies28.K28Q062.datum258.root
  root2 := Elkies28.K28Q062.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42474, by decide⟩ ⟨42475, by decide⟩ ⟨42476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140748) = [(42474, 2), (42475, 2), (42476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum257 (mem212 Elkies28.K28Q062.datum257 hm0) ⟨42474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum258 (mem212 Elkies28.K28Q062.datum258 hm1) ⟨42475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum259 (mem212 Elkies28.K28Q062.datum259 hm2) ⟨42476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140748

namespace Row140749
local instance : Fact (Nat.Prime 514249) := ⟨Elkies28.K28Q062.datum261.prime⟩
noncomputable def split : SplitData 514249 where
  t0 := Elkies28.K28Q062.datum261.translatedRoot
  t1 := Elkies28.K28Q062.datum262.translatedRoot
  t2 := Elkies28.K28Q062.datum263.translatedRoot
  exponent := Elkies28.K28Q062.datum261.exponent
  root0 := Elkies28.K28Q062.datum261.root
  root1 := Elkies28.K28Q062.datum262.root
  root2 := Elkies28.K28Q062.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42478, by decide⟩ ⟨42479, by decide⟩ ⟨42480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140749) = [(42478, 2), (42479, 2), (42480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum261 (mem212 Elkies28.K28Q062.datum261 hm0) ⟨42478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum262 (mem212 Elkies28.K28Q062.datum262 hm1) ⟨42479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum263 (mem212 Elkies28.K28Q062.datum263 hm2) ⟨42480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140749

namespace Row140750
local instance : Fact (Nat.Prime 514309) := ⟨Elkies28.K28Q062.datum266.prime⟩
noncomputable def split : SplitData 514309 where
  t0 := Elkies28.K28Q062.datum266.translatedRoot
  t1 := Elkies28.K28Q062.datum267.translatedRoot
  t2 := Elkies28.K28Q062.datum268.translatedRoot
  exponent := Elkies28.K28Q062.datum266.exponent
  root0 := Elkies28.K28Q062.datum266.root
  root1 := Elkies28.K28Q062.datum267.root
  root2 := Elkies28.K28Q062.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42483, by decide⟩ ⟨42484, by decide⟩ ⟨42485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140750) = [(42483, 2), (42484, 2), (42485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum266 (mem212 Elkies28.K28Q062.datum266 hm0) ⟨42483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum267 (mem212 Elkies28.K28Q062.datum267 hm1) ⟨42484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum268 (mem212 Elkies28.K28Q062.datum268 hm2) ⟨42485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140750

namespace Row140751
local instance : Fact (Nat.Prime 514357) := ⟨Elkies28.K28Q062.datum272.prime⟩
noncomputable def split : SplitData 514357 where
  t0 := Elkies28.K28Q062.datum272.translatedRoot
  t1 := Elkies28.K28Q062.datum273.translatedRoot
  t2 := Elkies28.K28Q062.datum274.translatedRoot
  exponent := Elkies28.K28Q062.datum272.exponent
  root0 := Elkies28.K28Q062.datum272.root
  root1 := Elkies28.K28Q062.datum273.root
  root2 := Elkies28.K28Q062.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42489, by decide⟩ ⟨42490, by decide⟩ ⟨42491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140751) = [(42489, 2), (42490, 2), (42491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum272 (mem212 Elkies28.K28Q062.datum272 hm0) ⟨42489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum273 (mem212 Elkies28.K28Q062.datum273 hm1) ⟨42490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum274 (mem212 Elkies28.K28Q062.datum274 hm2) ⟨42491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140751

namespace Row140752
local instance : Fact (Nat.Prime 514361) := ⟨Elkies28.K28Q062.datum275.prime⟩
noncomputable def split : SplitData 514361 where
  t0 := Elkies28.K28Q062.datum275.translatedRoot
  t1 := Elkies28.K28Q062.datum276.translatedRoot
  t2 := Elkies28.K28Q062.datum277.translatedRoot
  exponent := Elkies28.K28Q062.datum275.exponent
  root0 := Elkies28.K28Q062.datum275.root
  root1 := Elkies28.K28Q062.datum276.root
  root2 := Elkies28.K28Q062.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42492, by decide⟩ ⟨42493, by decide⟩ ⟨42494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140752) = [(42492, 2), (42493, 2), (42494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum275 (mem212 Elkies28.K28Q062.datum275 hm0) ⟨42492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum276 (mem212 Elkies28.K28Q062.datum276 hm1) ⟨42493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum277 (mem212 Elkies28.K28Q062.datum277 hm2) ⟨42494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140752

namespace Row140753
local instance : Fact (Nat.Prime 514379) := ⟨Elkies28.K28Q062.datum278.prime⟩
noncomputable def split : SplitData 514379 where
  t0 := Elkies28.K28Q062.datum278.translatedRoot
  t1 := Elkies28.K28Q062.datum279.translatedRoot
  t2 := Elkies28.K28Q062.datum280.translatedRoot
  exponent := Elkies28.K28Q062.datum278.exponent
  root0 := Elkies28.K28Q062.datum278.root
  root1 := Elkies28.K28Q062.datum279.root
  root2 := Elkies28.K28Q062.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42495, by decide⟩ ⟨42496, by decide⟩ ⟨42497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140753) = [(42495, 2), (42496, 2), (42497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum278 (mem212 Elkies28.K28Q062.datum278 hm0) ⟨42495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum279 (mem212 Elkies28.K28Q062.datum279 hm1) ⟨42496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum280 (mem212 Elkies28.K28Q062.datum280 hm2) ⟨42497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140753

namespace Row140754
local instance : Fact (Nat.Prime 514529) := ⟨Elkies28.K28Q062.datum287.prime⟩
noncomputable def split : SplitData 514529 where
  t0 := Elkies28.K28Q062.datum287.translatedRoot
  t1 := Elkies28.K28Q062.datum288.translatedRoot
  t2 := Elkies28.K28Q062.datum289.translatedRoot
  exponent := Elkies28.K28Q062.datum287.exponent
  root0 := Elkies28.K28Q062.datum287.root
  root1 := Elkies28.K28Q062.datum288.root
  root2 := Elkies28.K28Q062.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42504, by decide⟩ ⟨42505, by decide⟩ ⟨42506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140754) = [(42504, 2), (42505, 2), (42506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum287 (mem212 Elkies28.K28Q062.datum287 hm0) ⟨42504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum288 (mem212 Elkies28.K28Q062.datum288 hm1) ⟨42505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum289 (mem212 Elkies28.K28Q062.datum289 hm2) ⟨42506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140754

namespace Row140755
local instance : Fact (Nat.Prime 514571) := ⟨Elkies28.K28Q062.datum291.prime⟩
noncomputable def split : SplitData 514571 where
  t0 := Elkies28.K28Q062.datum291.translatedRoot
  t1 := Elkies28.K28Q062.datum292.translatedRoot
  t2 := Elkies28.K28Q062.datum293.translatedRoot
  exponent := Elkies28.K28Q062.datum291.exponent
  root0 := Elkies28.K28Q062.datum291.root
  root1 := Elkies28.K28Q062.datum292.root
  root2 := Elkies28.K28Q062.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42508, by decide⟩ ⟨42509, by decide⟩ ⟨42510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140755) = [(42508, 2), (42509, 2), (42510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum291 (mem212 Elkies28.K28Q062.datum291 hm0) ⟨42508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum292 (mem212 Elkies28.K28Q062.datum292 hm1) ⟨42509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum293 (mem212 Elkies28.K28Q062.datum293 hm2) ⟨42510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140755

namespace Row140756
local instance : Fact (Nat.Prime 514621) := ⟨Elkies28.K28Q062.datum294.prime⟩
noncomputable def split : SplitData 514621 where
  t0 := Elkies28.K28Q062.datum294.translatedRoot
  t1 := Elkies28.K28Q062.datum295.translatedRoot
  t2 := Elkies28.K28Q062.datum296.translatedRoot
  exponent := Elkies28.K28Q062.datum294.exponent
  root0 := Elkies28.K28Q062.datum294.root
  root1 := Elkies28.K28Q062.datum295.root
  root2 := Elkies28.K28Q062.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42511, by decide⟩ ⟨42512, by decide⟩ ⟨42513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140756) = [(42511, 2), (42512, 2), (42513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum294 (mem212 Elkies28.K28Q062.datum294 hm0) ⟨42511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum295 (mem212 Elkies28.K28Q062.datum295 hm1) ⟨42512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum296 (mem212 Elkies28.K28Q062.datum296 hm2) ⟨42513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140756

namespace Row140757
local instance : Fact (Nat.Prime 514637) := ⟨Elkies28.K28Q062.datum297.prime⟩
noncomputable def split : SplitData 514637 where
  t0 := Elkies28.K28Q062.datum297.translatedRoot
  t1 := Elkies28.K28Q062.datum298.translatedRoot
  t2 := Elkies28.K28Q062.datum299.translatedRoot
  exponent := Elkies28.K28Q062.datum297.exponent
  root0 := Elkies28.K28Q062.datum297.root
  root1 := Elkies28.K28Q062.datum298.root
  root2 := Elkies28.K28Q062.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42514, by decide⟩ ⟨42515, by decide⟩ ⟨42516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140757) = [(42514, 2), (42515, 2), (42516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum297 (mem212 Elkies28.K28Q062.datum297 hm0) ⟨42514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum298 (mem212 Elkies28.K28Q062.datum298 hm1) ⟨42515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum299 (mem212 Elkies28.K28Q062.datum299 hm2) ⟨42516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140757

namespace Row140758
local instance : Fact (Nat.Prime 514747) := ⟨Elkies28.K28Q062.datum307.prime⟩
noncomputable def split : SplitData 514747 where
  t0 := Elkies28.K28Q062.datum307.translatedRoot
  t1 := Elkies28.K28Q062.datum308.translatedRoot
  t2 := Elkies28.K28Q062.datum309.translatedRoot
  exponent := Elkies28.K28Q062.datum307.exponent
  root0 := Elkies28.K28Q062.datum307.root
  root1 := Elkies28.K28Q062.datum308.root
  root2 := Elkies28.K28Q062.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42524, by decide⟩ ⟨42525, by decide⟩ ⟨42526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140758) = [(42524, 2), (42525, 2), (42526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum307 (mem212 Elkies28.K28Q062.datum307 hm0) ⟨42524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum308 (mem212 Elkies28.K28Q062.datum308 hm1) ⟨42525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum309 (mem212 Elkies28.K28Q062.datum309 hm2) ⟨42526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140758

namespace Row140759
local instance : Fact (Nat.Prime 514933) := ⟨Elkies28.K28Q062.datum318.prime⟩
noncomputable def split : SplitData 514933 where
  t0 := Elkies28.K28Q062.datum318.translatedRoot
  t1 := Elkies28.K28Q062.datum319.translatedRoot
  t2 := Elkies28.K28Q062.datum320.translatedRoot
  exponent := Elkies28.K28Q062.datum318.exponent
  root0 := Elkies28.K28Q062.datum318.root
  root1 := Elkies28.K28Q062.datum319.root
  root2 := Elkies28.K28Q062.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42535, by decide⟩ ⟨42536, by decide⟩ ⟨42537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140759) = [(42535, 2), (42536, 2), (42537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum318 (mem212 Elkies28.K28Q062.datum318 hm0) ⟨42535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum319 (mem212 Elkies28.K28Q062.datum319 hm1) ⟨42536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum320 (mem212 Elkies28.K28Q062.datum320 hm2) ⟨42537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140759

namespace Row140760
local instance : Fact (Nat.Prime 514939) := ⟨Elkies28.K28Q062.datum321.prime⟩
noncomputable def split : SplitData 514939 where
  t0 := Elkies28.K28Q062.datum321.translatedRoot
  t1 := Elkies28.K28Q062.datum322.translatedRoot
  t2 := Elkies28.K28Q062.datum323.translatedRoot
  exponent := Elkies28.K28Q062.datum321.exponent
  root0 := Elkies28.K28Q062.datum321.root
  root1 := Elkies28.K28Q062.datum322.root
  root2 := Elkies28.K28Q062.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42538, by decide⟩ ⟨42539, by decide⟩ ⟨42540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140760) = [(42538, 2), (42539, 2), (42540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum321 (mem212 Elkies28.K28Q062.datum321 hm0) ⟨42538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum322 (mem212 Elkies28.K28Q062.datum322 hm1) ⟨42539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum323 (mem212 Elkies28.K28Q062.datum323 hm2) ⟨42540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140760

namespace Row140761
local instance : Fact (Nat.Prime 514967) := ⟨Elkies28.K28Q062.datum325.prime⟩
noncomputable def split : SplitData 514967 where
  t0 := Elkies28.K28Q062.datum325.translatedRoot
  t1 := Elkies28.K28Q062.datum326.translatedRoot
  t2 := Elkies28.K28Q062.datum327.translatedRoot
  exponent := Elkies28.K28Q062.datum325.exponent
  root0 := Elkies28.K28Q062.datum325.root
  root1 := Elkies28.K28Q062.datum326.root
  root2 := Elkies28.K28Q062.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42542, by decide⟩ ⟨42543, by decide⟩ ⟨42544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140761) = [(42542, 2), (42543, 2), (42544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum325 (mem212 Elkies28.K28Q062.datum325 hm0) ⟨42542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum326 (mem212 Elkies28.K28Q062.datum326 hm1) ⟨42543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum327 (mem212 Elkies28.K28Q062.datum327 hm2) ⟨42544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140761

namespace Row140762
local instance : Fact (Nat.Prime 515153) := ⟨Elkies28.K28Q062.datum331.prime⟩
noncomputable def split : SplitData 515153 where
  t0 := Elkies28.K28Q062.datum331.translatedRoot
  t1 := Elkies28.K28Q062.datum332.translatedRoot
  t2 := Elkies28.K28Q062.datum333.translatedRoot
  exponent := Elkies28.K28Q062.datum331.exponent
  root0 := Elkies28.K28Q062.datum331.root
  root1 := Elkies28.K28Q062.datum332.root
  root2 := Elkies28.K28Q062.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42548, by decide⟩ ⟨42549, by decide⟩ ⟨42550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140762) = [(42548, 2), (42549, 2), (42550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum331 (mem212 Elkies28.K28Q062.datum331 hm0) ⟨42548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum332 (mem212 Elkies28.K28Q062.datum332 hm1) ⟨42549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum333 (mem212 Elkies28.K28Q062.datum333 hm2) ⟨42550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140762

namespace Row140763
local instance : Fact (Nat.Prime 515233) := ⟨Elkies28.K28Q062.datum336.prime⟩
noncomputable def split : SplitData 515233 where
  t0 := Elkies28.K28Q062.datum336.translatedRoot
  t1 := Elkies28.K28Q062.datum337.translatedRoot
  t2 := Elkies28.K28Q062.datum338.translatedRoot
  exponent := Elkies28.K28Q062.datum336.exponent
  root0 := Elkies28.K28Q062.datum336.root
  root1 := Elkies28.K28Q062.datum337.root
  root2 := Elkies28.K28Q062.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42553, by decide⟩ ⟨42554, by decide⟩ ⟨42555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140763) = [(42553, 2), (42554, 2), (42555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum336 (mem212 Elkies28.K28Q062.datum336 hm0) ⟨42553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum337 (mem212 Elkies28.K28Q062.datum337 hm1) ⟨42554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum338 (mem212 Elkies28.K28Q062.datum338 hm2) ⟨42555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140763

namespace Row140764
local instance : Fact (Nat.Prime 515663) := ⟨Elkies28.K28Q062.datum356.prime⟩
noncomputable def split : SplitData 515663 where
  t0 := Elkies28.K28Q062.datum356.translatedRoot
  t1 := Elkies28.K28Q062.datum357.translatedRoot
  t2 := Elkies28.K28Q062.datum358.translatedRoot
  exponent := Elkies28.K28Q062.datum356.exponent
  root0 := Elkies28.K28Q062.datum356.root
  root1 := Elkies28.K28Q062.datum357.root
  root2 := Elkies28.K28Q062.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42573, by decide⟩ ⟨42574, by decide⟩ ⟨42575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140764) = [(42573, 2), (42574, 2), (42575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum356 (mem212 Elkies28.K28Q062.datum356 hm0) ⟨42573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum357 (mem212 Elkies28.K28Q062.datum357 hm1) ⟨42574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum358 (mem212 Elkies28.K28Q062.datum358 hm2) ⟨42575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140764

namespace Row140765
local instance : Fact (Nat.Prime 515773) := ⟨Elkies28.K28Q062.datum364.prime⟩
noncomputable def split : SplitData 515773 where
  t0 := Elkies28.K28Q062.datum364.translatedRoot
  t1 := Elkies28.K28Q062.datum365.translatedRoot
  t2 := Elkies28.K28Q062.datum366.translatedRoot
  exponent := Elkies28.K28Q062.datum364.exponent
  root0 := Elkies28.K28Q062.datum364.root
  root1 := Elkies28.K28Q062.datum365.root
  root2 := Elkies28.K28Q062.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42581, by decide⟩ ⟨42582, by decide⟩ ⟨42583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140765) = [(42581, 2), (42582, 2), (42583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum364 (mem212 Elkies28.K28Q062.datum364 hm0) ⟨42581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum365 (mem212 Elkies28.K28Q062.datum365 hm1) ⟨42582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum366 (mem212 Elkies28.K28Q062.datum366 hm2) ⟨42583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140765

namespace Row140766
local instance : Fact (Nat.Prime 515951) := ⟨Elkies28.K28Q062.datum377.prime⟩
noncomputable def split : SplitData 515951 where
  t0 := Elkies28.K28Q062.datum377.translatedRoot
  t1 := Elkies28.K28Q062.datum378.translatedRoot
  t2 := Elkies28.K28Q062.datum379.translatedRoot
  exponent := Elkies28.K28Q062.datum377.exponent
  root0 := Elkies28.K28Q062.datum377.root
  root1 := Elkies28.K28Q062.datum378.root
  root2 := Elkies28.K28Q062.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42594, by decide⟩ ⟨42595, by decide⟩ ⟨42596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140766) = [(42594, 2), (42595, 2), (42596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum377 (mem212 Elkies28.K28Q062.datum377 hm0) ⟨42594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum378 (mem212 Elkies28.K28Q062.datum378 hm1) ⟨42595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum379 (mem212 Elkies28.K28Q062.datum379 hm2) ⟨42596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140766

namespace Row140767
local instance : Fact (Nat.Prime 516017) := ⟨Elkies28.K28Q062.datum382.prime⟩
noncomputable def split : SplitData 516017 where
  t0 := Elkies28.K28Q062.datum382.translatedRoot
  t1 := Elkies28.K28Q062.datum383.translatedRoot
  t2 := Elkies28.K28Q062.datum384.translatedRoot
  exponent := Elkies28.K28Q062.datum382.exponent
  root0 := Elkies28.K28Q062.datum382.root
  root1 := Elkies28.K28Q062.datum383.root
  root2 := Elkies28.K28Q062.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42599, by decide⟩ ⟨42600, by decide⟩ ⟨42601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140767) = [(42599, 2), (42600, 2), (42601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ Elkies28.K28C212.rawData := by simp [Elkies28.K28C212.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum382 (mem212 Elkies28.K28Q062.datum382 hm0) ⟨42599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum383 (mem213 Elkies28.K28Q062.datum383 hm1) ⟨42600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum384 (mem213 Elkies28.K28Q062.datum384 hm2) ⟨42601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140767

namespace Row140768
local instance : Fact (Nat.Prime 516163) := ⟨Elkies28.K28Q062.datum390.prime⟩
noncomputable def split : SplitData 516163 where
  t0 := Elkies28.K28Q062.datum390.translatedRoot
  t1 := Elkies28.K28Q062.datum391.translatedRoot
  t2 := Elkies28.K28Q062.datum392.translatedRoot
  exponent := Elkies28.K28Q062.datum390.exponent
  root0 := Elkies28.K28Q062.datum390.root
  root1 := Elkies28.K28Q062.datum391.root
  root2 := Elkies28.K28Q062.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42607, by decide⟩ ⟨42608, by decide⟩ ⟨42609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140768) = [(42607, 2), (42608, 2), (42609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum390 (mem213 Elkies28.K28Q062.datum390 hm0) ⟨42607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum391 (mem213 Elkies28.K28Q062.datum391 hm1) ⟨42608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum392 (mem213 Elkies28.K28Q062.datum392 hm2) ⟨42609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140768

namespace Row140769
local instance : Fact (Nat.Prime 516227) := ⟨Elkies28.K28Q062.datum398.prime⟩
noncomputable def split : SplitData 516227 where
  t0 := Elkies28.K28Q062.datum398.translatedRoot
  t1 := Elkies28.K28Q062.datum399.translatedRoot
  t2 := Elkies28.K28Q063.datum000.translatedRoot
  exponent := Elkies28.K28Q062.datum398.exponent
  root0 := Elkies28.K28Q062.datum398.root
  root1 := Elkies28.K28Q062.datum399.root
  root2 := Elkies28.K28Q063.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42615, by decide⟩ ⟨42616, by decide⟩ ⟨42617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140769) = [(42615, 2), (42616, 2), (42617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q062.datum398 (mem213 Elkies28.K28Q062.datum398 hm0) ⟨42615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q062.datum399 (mem213 Elkies28.K28Q062.datum399 hm1) ⟨42616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum000 (mem213 Elkies28.K28Q063.datum000 hm2) ⟨42617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140769

namespace Row140770
local instance : Fact (Nat.Prime 516293) := ⟨Elkies28.K28Q063.datum005.prime⟩
noncomputable def split : SplitData 516293 where
  t0 := Elkies28.K28Q063.datum005.translatedRoot
  t1 := Elkies28.K28Q063.datum006.translatedRoot
  t2 := Elkies28.K28Q063.datum007.translatedRoot
  exponent := Elkies28.K28Q063.datum005.exponent
  root0 := Elkies28.K28Q063.datum005.root
  root1 := Elkies28.K28Q063.datum006.root
  root2 := Elkies28.K28Q063.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42622, by decide⟩ ⟨42623, by decide⟩ ⟨42624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140770) = [(42622, 2), (42623, 2), (42624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum005 (mem213 Elkies28.K28Q063.datum005 hm0) ⟨42622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum006 (mem213 Elkies28.K28Q063.datum006 hm1) ⟨42623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum007 (mem213 Elkies28.K28Q063.datum007 hm2) ⟨42624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140770

namespace Row140771
local instance : Fact (Nat.Prime 516319) := ⟨Elkies28.K28Q063.datum008.prime⟩
noncomputable def split : SplitData 516319 where
  t0 := Elkies28.K28Q063.datum008.translatedRoot
  t1 := Elkies28.K28Q063.datum009.translatedRoot
  t2 := Elkies28.K28Q063.datum010.translatedRoot
  exponent := Elkies28.K28Q063.datum008.exponent
  root0 := Elkies28.K28Q063.datum008.root
  root1 := Elkies28.K28Q063.datum009.root
  root2 := Elkies28.K28Q063.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42625, by decide⟩ ⟨42626, by decide⟩ ⟨42627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140771) = [(42625, 2), (42626, 2), (42627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum008 (mem213 Elkies28.K28Q063.datum008 hm0) ⟨42625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum009 (mem213 Elkies28.K28Q063.datum009 hm1) ⟨42626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum010 (mem213 Elkies28.K28Q063.datum010 hm2) ⟨42627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140771

namespace Row140772
local instance : Fact (Nat.Prime 516361) := ⟨Elkies28.K28Q063.datum013.prime⟩
noncomputable def split : SplitData 516361 where
  t0 := Elkies28.K28Q063.datum013.translatedRoot
  t1 := Elkies28.K28Q063.datum014.translatedRoot
  t2 := Elkies28.K28Q063.datum015.translatedRoot
  exponent := Elkies28.K28Q063.datum013.exponent
  root0 := Elkies28.K28Q063.datum013.root
  root1 := Elkies28.K28Q063.datum014.root
  root2 := Elkies28.K28Q063.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42630, by decide⟩ ⟨42631, by decide⟩ ⟨42632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140772) = [(42630, 2), (42631, 2), (42632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum013 (mem213 Elkies28.K28Q063.datum013 hm0) ⟨42630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum014 (mem213 Elkies28.K28Q063.datum014 hm1) ⟨42631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum015 (mem213 Elkies28.K28Q063.datum015 hm2) ⟨42632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140772

namespace Row140773
local instance : Fact (Nat.Prime 516407) := ⟨Elkies28.K28Q063.datum019.prime⟩
noncomputable def split : SplitData 516407 where
  t0 := Elkies28.K28Q063.datum019.translatedRoot
  t1 := Elkies28.K28Q063.datum020.translatedRoot
  t2 := Elkies28.K28Q063.datum021.translatedRoot
  exponent := Elkies28.K28Q063.datum019.exponent
  root0 := Elkies28.K28Q063.datum019.root
  root1 := Elkies28.K28Q063.datum020.root
  root2 := Elkies28.K28Q063.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42636, by decide⟩ ⟨42637, by decide⟩ ⟨42638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140773) = [(42636, 2), (42637, 2), (42638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum019 (mem213 Elkies28.K28Q063.datum019 hm0) ⟨42636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum020 (mem213 Elkies28.K28Q063.datum020 hm1) ⟨42637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum021 (mem213 Elkies28.K28Q063.datum021 hm2) ⟨42638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140773

namespace Row140774
local instance : Fact (Nat.Prime 516431) := ⟨Elkies28.K28Q063.datum022.prime⟩
noncomputable def split : SplitData 516431 where
  t0 := Elkies28.K28Q063.datum022.translatedRoot
  t1 := Elkies28.K28Q063.datum023.translatedRoot
  t2 := Elkies28.K28Q063.datum024.translatedRoot
  exponent := Elkies28.K28Q063.datum022.exponent
  root0 := Elkies28.K28Q063.datum022.root
  root1 := Elkies28.K28Q063.datum023.root
  root2 := Elkies28.K28Q063.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42639, by decide⟩ ⟨42640, by decide⟩ ⟨42641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140774) = [(42639, 2), (42640, 2), (42641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum022 (mem213 Elkies28.K28Q063.datum022 hm0) ⟨42639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum023 (mem213 Elkies28.K28Q063.datum023 hm1) ⟨42640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum024 (mem213 Elkies28.K28Q063.datum024 hm2) ⟨42641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140774

namespace Row140775
local instance : Fact (Nat.Prime 516469) := ⟨Elkies28.K28Q063.datum029.prime⟩
noncomputable def split : SplitData 516469 where
  t0 := Elkies28.K28Q063.datum029.translatedRoot
  t1 := Elkies28.K28Q063.datum030.translatedRoot
  t2 := Elkies28.K28Q063.datum031.translatedRoot
  exponent := Elkies28.K28Q063.datum029.exponent
  root0 := Elkies28.K28Q063.datum029.root
  root1 := Elkies28.K28Q063.datum030.root
  root2 := Elkies28.K28Q063.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42646, by decide⟩ ⟨42647, by decide⟩ ⟨42648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140775) = [(42646, 2), (42647, 2), (42648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum029 (mem213 Elkies28.K28Q063.datum029 hm0) ⟨42646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum030 (mem213 Elkies28.K28Q063.datum030 hm1) ⟨42647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum031 (mem213 Elkies28.K28Q063.datum031 hm2) ⟨42648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140775

namespace Row140776
local instance : Fact (Nat.Prime 516493) := ⟨Elkies28.K28Q063.datum032.prime⟩
noncomputable def split : SplitData 516493 where
  t0 := Elkies28.K28Q063.datum032.translatedRoot
  t1 := Elkies28.K28Q063.datum033.translatedRoot
  t2 := Elkies28.K28Q063.datum034.translatedRoot
  exponent := Elkies28.K28Q063.datum032.exponent
  root0 := Elkies28.K28Q063.datum032.root
  root1 := Elkies28.K28Q063.datum033.root
  root2 := Elkies28.K28Q063.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42649, by decide⟩ ⟨42650, by decide⟩ ⟨42651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140776) = [(42649, 2), (42650, 2), (42651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum032 (mem213 Elkies28.K28Q063.datum032 hm0) ⟨42649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum033 (mem213 Elkies28.K28Q063.datum033 hm1) ⟨42650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum034 (mem213 Elkies28.K28Q063.datum034 hm2) ⟨42651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140776

namespace Row140777
local instance : Fact (Nat.Prime 516587) := ⟨Elkies28.K28Q063.datum039.prime⟩
noncomputable def split : SplitData 516587 where
  t0 := Elkies28.K28Q063.datum039.translatedRoot
  t1 := Elkies28.K28Q063.datum040.translatedRoot
  t2 := Elkies28.K28Q063.datum041.translatedRoot
  exponent := Elkies28.K28Q063.datum039.exponent
  root0 := Elkies28.K28Q063.datum039.root
  root1 := Elkies28.K28Q063.datum040.root
  root2 := Elkies28.K28Q063.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42656, by decide⟩ ⟨42657, by decide⟩ ⟨42658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140777) = [(42656, 2), (42657, 2), (42658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum039 (mem213 Elkies28.K28Q063.datum039 hm0) ⟨42656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum040 (mem213 Elkies28.K28Q063.datum040 hm1) ⟨42657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum041 (mem213 Elkies28.K28Q063.datum041 hm2) ⟨42658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140777

namespace Row140778
local instance : Fact (Nat.Prime 516623) := ⟨Elkies28.K28Q063.datum047.prime⟩
noncomputable def split : SplitData 516623 where
  t0 := Elkies28.K28Q063.datum047.translatedRoot
  t1 := Elkies28.K28Q063.datum048.translatedRoot
  t2 := Elkies28.K28Q063.datum049.translatedRoot
  exponent := Elkies28.K28Q063.datum047.exponent
  root0 := Elkies28.K28Q063.datum047.root
  root1 := Elkies28.K28Q063.datum048.root
  root2 := Elkies28.K28Q063.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42664, by decide⟩ ⟨42665, by decide⟩ ⟨42666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140778) = [(42664, 2), (42665, 2), (42666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum047 (mem213 Elkies28.K28Q063.datum047 hm0) ⟨42664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum048 (mem213 Elkies28.K28Q063.datum048 hm1) ⟨42665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum049 (mem213 Elkies28.K28Q063.datum049 hm2) ⟨42666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140778

namespace Row140779
local instance : Fact (Nat.Prime 516643) := ⟨Elkies28.K28Q063.datum050.prime⟩
noncomputable def split : SplitData 516643 where
  t0 := Elkies28.K28Q063.datum050.translatedRoot
  t1 := Elkies28.K28Q063.datum051.translatedRoot
  t2 := Elkies28.K28Q063.datum052.translatedRoot
  exponent := Elkies28.K28Q063.datum050.exponent
  root0 := Elkies28.K28Q063.datum050.root
  root1 := Elkies28.K28Q063.datum051.root
  root2 := Elkies28.K28Q063.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42667, by decide⟩ ⟨42668, by decide⟩ ⟨42669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140779) = [(42667, 2), (42668, 2), (42669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum050 (mem213 Elkies28.K28Q063.datum050 hm0) ⟨42667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum051 (mem213 Elkies28.K28Q063.datum051 hm1) ⟨42668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum052 (mem213 Elkies28.K28Q063.datum052 hm2) ⟨42669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140779

namespace Row140780
local instance : Fact (Nat.Prime 516689) := ⟨Elkies28.K28Q063.datum053.prime⟩
noncomputable def split : SplitData 516689 where
  t0 := Elkies28.K28Q063.datum053.translatedRoot
  t1 := Elkies28.K28Q063.datum054.translatedRoot
  t2 := Elkies28.K28Q063.datum055.translatedRoot
  exponent := Elkies28.K28Q063.datum053.exponent
  root0 := Elkies28.K28Q063.datum053.root
  root1 := Elkies28.K28Q063.datum054.root
  root2 := Elkies28.K28Q063.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42670, by decide⟩ ⟨42671, by decide⟩ ⟨42672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140780) = [(42670, 2), (42671, 2), (42672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum053 (mem213 Elkies28.K28Q063.datum053 hm0) ⟨42670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum054 (mem213 Elkies28.K28Q063.datum054 hm1) ⟨42671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum055 (mem213 Elkies28.K28Q063.datum055 hm2) ⟨42672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140780

namespace Row140781
local instance : Fact (Nat.Prime 516839) := ⟨Elkies28.K28Q063.datum060.prime⟩
noncomputable def split : SplitData 516839 where
  t0 := Elkies28.K28Q063.datum060.translatedRoot
  t1 := Elkies28.K28Q063.datum061.translatedRoot
  t2 := Elkies28.K28Q063.datum062.translatedRoot
  exponent := Elkies28.K28Q063.datum060.exponent
  root0 := Elkies28.K28Q063.datum060.root
  root1 := Elkies28.K28Q063.datum061.root
  root2 := Elkies28.K28Q063.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42677, by decide⟩ ⟨42678, by decide⟩ ⟨42679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140781) = [(42677, 2), (42678, 2), (42679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum060 (mem213 Elkies28.K28Q063.datum060 hm0) ⟨42677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum061 (mem213 Elkies28.K28Q063.datum061 hm1) ⟨42678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum062 (mem213 Elkies28.K28Q063.datum062 hm2) ⟨42679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140781

namespace Row140782
local instance : Fact (Nat.Prime 516877) := ⟨Elkies28.K28Q063.datum063.prime⟩
noncomputable def split : SplitData 516877 where
  t0 := Elkies28.K28Q063.datum063.translatedRoot
  t1 := Elkies28.K28Q063.datum064.translatedRoot
  t2 := Elkies28.K28Q063.datum065.translatedRoot
  exponent := Elkies28.K28Q063.datum063.exponent
  root0 := Elkies28.K28Q063.datum063.root
  root1 := Elkies28.K28Q063.datum064.root
  root2 := Elkies28.K28Q063.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42680, by decide⟩ ⟨42681, by decide⟩ ⟨42682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140782) = [(42680, 2), (42681, 2), (42682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum063 (mem213 Elkies28.K28Q063.datum063 hm0) ⟨42680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum064 (mem213 Elkies28.K28Q063.datum064 hm1) ⟨42681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum065 (mem213 Elkies28.K28Q063.datum065 hm2) ⟨42682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140782

namespace Row140783
local instance : Fact (Nat.Prime 516949) := ⟨Elkies28.K28Q063.datum067.prime⟩
noncomputable def split : SplitData 516949 where
  t0 := Elkies28.K28Q063.datum067.translatedRoot
  t1 := Elkies28.K28Q063.datum068.translatedRoot
  t2 := Elkies28.K28Q063.datum069.translatedRoot
  exponent := Elkies28.K28Q063.datum067.exponent
  root0 := Elkies28.K28Q063.datum067.root
  root1 := Elkies28.K28Q063.datum068.root
  root2 := Elkies28.K28Q063.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42684, by decide⟩ ⟨42685, by decide⟩ ⟨42686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140783) = [(42684, 2), (42685, 2), (42686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum067 (mem213 Elkies28.K28Q063.datum067 hm0) ⟨42684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum068 (mem213 Elkies28.K28Q063.datum068 hm1) ⟨42685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum069 (mem213 Elkies28.K28Q063.datum069 hm2) ⟨42686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140783

namespace Row140784
local instance : Fact (Nat.Prime 516959) := ⟨Elkies28.K28Q063.datum070.prime⟩
noncomputable def split : SplitData 516959 where
  t0 := Elkies28.K28Q063.datum070.translatedRoot
  t1 := Elkies28.K28Q063.datum071.translatedRoot
  t2 := Elkies28.K28Q063.datum072.translatedRoot
  exponent := Elkies28.K28Q063.datum070.exponent
  root0 := Elkies28.K28Q063.datum070.root
  root1 := Elkies28.K28Q063.datum071.root
  root2 := Elkies28.K28Q063.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42687, by decide⟩ ⟨42688, by decide⟩ ⟨42689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140784) = [(42687, 2), (42688, 2), (42689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum070 (mem213 Elkies28.K28Q063.datum070 hm0) ⟨42687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum071 (mem213 Elkies28.K28Q063.datum071 hm1) ⟨42688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum072 (mem213 Elkies28.K28Q063.datum072 hm2) ⟨42689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140784

namespace Row140785
local instance : Fact (Nat.Prime 516973) := ⟨Elkies28.K28Q063.datum073.prime⟩
noncomputable def split : SplitData 516973 where
  t0 := Elkies28.K28Q063.datum073.translatedRoot
  t1 := Elkies28.K28Q063.datum074.translatedRoot
  t2 := Elkies28.K28Q063.datum075.translatedRoot
  exponent := Elkies28.K28Q063.datum073.exponent
  root0 := Elkies28.K28Q063.datum073.root
  root1 := Elkies28.K28Q063.datum074.root
  root2 := Elkies28.K28Q063.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42690, by decide⟩ ⟨42691, by decide⟩ ⟨42692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140785) = [(42690, 2), (42691, 2), (42692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum073 (mem213 Elkies28.K28Q063.datum073 hm0) ⟨42690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum074 (mem213 Elkies28.K28Q063.datum074 hm1) ⟨42691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum075 (mem213 Elkies28.K28Q063.datum075 hm2) ⟨42692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140785

namespace Row140786
local instance : Fact (Nat.Prime 517067) := ⟨Elkies28.K28Q063.datum080.prime⟩
noncomputable def split : SplitData 517067 where
  t0 := Elkies28.K28Q063.datum080.translatedRoot
  t1 := Elkies28.K28Q063.datum081.translatedRoot
  t2 := Elkies28.K28Q063.datum082.translatedRoot
  exponent := Elkies28.K28Q063.datum080.exponent
  root0 := Elkies28.K28Q063.datum080.root
  root1 := Elkies28.K28Q063.datum081.root
  root2 := Elkies28.K28Q063.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42697, by decide⟩ ⟨42698, by decide⟩ ⟨42699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140786) = [(42697, 2), (42698, 2), (42699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum080 (mem213 Elkies28.K28Q063.datum080 hm0) ⟨42697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum081 (mem213 Elkies28.K28Q063.datum081 hm1) ⟨42698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum082 (mem213 Elkies28.K28Q063.datum082 hm2) ⟨42699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140786

namespace Row140787
local instance : Fact (Nat.Prime 517079) := ⟨Elkies28.K28Q063.datum083.prime⟩
noncomputable def split : SplitData 517079 where
  t0 := Elkies28.K28Q063.datum083.translatedRoot
  t1 := Elkies28.K28Q063.datum084.translatedRoot
  t2 := Elkies28.K28Q063.datum085.translatedRoot
  exponent := Elkies28.K28Q063.datum083.exponent
  root0 := Elkies28.K28Q063.datum083.root
  root1 := Elkies28.K28Q063.datum084.root
  root2 := Elkies28.K28Q063.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42700, by decide⟩ ⟨42701, by decide⟩ ⟨42702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140787) = [(42700, 2), (42701, 2), (42702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum083 (mem213 Elkies28.K28Q063.datum083 hm0) ⟨42700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum084 (mem213 Elkies28.K28Q063.datum084 hm1) ⟨42701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum085 (mem213 Elkies28.K28Q063.datum085 hm2) ⟨42702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140787

namespace Row140788
local instance : Fact (Nat.Prime 517091) := ⟨Elkies28.K28Q063.datum087.prime⟩
noncomputable def split : SplitData 517091 where
  t0 := Elkies28.K28Q063.datum087.translatedRoot
  t1 := Elkies28.K28Q063.datum088.translatedRoot
  t2 := Elkies28.K28Q063.datum089.translatedRoot
  exponent := Elkies28.K28Q063.datum087.exponent
  root0 := Elkies28.K28Q063.datum087.root
  root1 := Elkies28.K28Q063.datum088.root
  root2 := Elkies28.K28Q063.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42704, by decide⟩ ⟨42705, by decide⟩ ⟨42706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140788) = [(42704, 2), (42705, 2), (42706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum087 (mem213 Elkies28.K28Q063.datum087 hm0) ⟨42704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum088 (mem213 Elkies28.K28Q063.datum088 hm1) ⟨42705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum089 (mem213 Elkies28.K28Q063.datum089 hm2) ⟨42706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140788

namespace Row140789
local instance : Fact (Nat.Prime 517241) := ⟨Elkies28.K28Q063.datum096.prime⟩
noncomputable def split : SplitData 517241 where
  t0 := Elkies28.K28Q063.datum096.translatedRoot
  t1 := Elkies28.K28Q063.datum097.translatedRoot
  t2 := Elkies28.K28Q063.datum098.translatedRoot
  exponent := Elkies28.K28Q063.datum096.exponent
  root0 := Elkies28.K28Q063.datum096.root
  root1 := Elkies28.K28Q063.datum097.root
  root2 := Elkies28.K28Q063.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42713, by decide⟩ ⟨42714, by decide⟩ ⟨42715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140789) = [(42713, 2), (42714, 2), (42715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum096 (mem213 Elkies28.K28Q063.datum096 hm0) ⟨42713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum097 (mem213 Elkies28.K28Q063.datum097 hm1) ⟨42714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum098 (mem213 Elkies28.K28Q063.datum098 hm2) ⟨42715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140789

namespace Row140790
local instance : Fact (Nat.Prime 517243) := ⟨Elkies28.K28Q063.datum099.prime⟩
noncomputable def split : SplitData 517243 where
  t0 := Elkies28.K28Q063.datum099.translatedRoot
  t1 := Elkies28.K28Q063.datum100.translatedRoot
  t2 := Elkies28.K28Q063.datum101.translatedRoot
  exponent := Elkies28.K28Q063.datum099.exponent
  root0 := Elkies28.K28Q063.datum099.root
  root1 := Elkies28.K28Q063.datum100.root
  root2 := Elkies28.K28Q063.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42716, by decide⟩ ⟨42717, by decide⟩ ⟨42718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140790) = [(42716, 2), (42717, 2), (42718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum099 (mem213 Elkies28.K28Q063.datum099 hm0) ⟨42716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum100 (mem213 Elkies28.K28Q063.datum100 hm1) ⟨42717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum101 (mem213 Elkies28.K28Q063.datum101 hm2) ⟨42718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140790

namespace Row140791
local instance : Fact (Nat.Prime 517249) := ⟨Elkies28.K28Q063.datum102.prime⟩
noncomputable def split : SplitData 517249 where
  t0 := Elkies28.K28Q063.datum102.translatedRoot
  t1 := Elkies28.K28Q063.datum103.translatedRoot
  t2 := Elkies28.K28Q063.datum104.translatedRoot
  exponent := Elkies28.K28Q063.datum102.exponent
  root0 := Elkies28.K28Q063.datum102.root
  root1 := Elkies28.K28Q063.datum103.root
  root2 := Elkies28.K28Q063.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42719, by decide⟩ ⟨42720, by decide⟩ ⟨42721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140791) = [(42719, 2), (42720, 2), (42721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum102 (mem213 Elkies28.K28Q063.datum102 hm0) ⟨42719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum103 (mem213 Elkies28.K28Q063.datum103 hm1) ⟨42720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum104 (mem213 Elkies28.K28Q063.datum104 hm2) ⟨42721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140791

namespace Row140792
local instance : Fact (Nat.Prime 517289) := ⟨Elkies28.K28Q063.datum105.prime⟩
noncomputable def split : SplitData 517289 where
  t0 := Elkies28.K28Q063.datum105.translatedRoot
  t1 := Elkies28.K28Q063.datum106.translatedRoot
  t2 := Elkies28.K28Q063.datum107.translatedRoot
  exponent := Elkies28.K28Q063.datum105.exponent
  root0 := Elkies28.K28Q063.datum105.root
  root1 := Elkies28.K28Q063.datum106.root
  root2 := Elkies28.K28Q063.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42722, by decide⟩ ⟨42723, by decide⟩ ⟨42724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140792) = [(42722, 2), (42723, 2), (42724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum105 (mem213 Elkies28.K28Q063.datum105 hm0) ⟨42722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum106 (mem213 Elkies28.K28Q063.datum106 hm1) ⟨42723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum107 (mem213 Elkies28.K28Q063.datum107 hm2) ⟨42724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140792

namespace Row140793
local instance : Fact (Nat.Prime 517303) := ⟨Elkies28.K28Q063.datum108.prime⟩
noncomputable def split : SplitData 517303 where
  t0 := Elkies28.K28Q063.datum108.translatedRoot
  t1 := Elkies28.K28Q063.datum109.translatedRoot
  t2 := Elkies28.K28Q063.datum110.translatedRoot
  exponent := Elkies28.K28Q063.datum108.exponent
  root0 := Elkies28.K28Q063.datum108.root
  root1 := Elkies28.K28Q063.datum109.root
  root2 := Elkies28.K28Q063.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42725, by decide⟩ ⟨42726, by decide⟩ ⟨42727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140793) = [(42725, 2), (42726, 2), (42727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum108 (mem213 Elkies28.K28Q063.datum108 hm0) ⟨42725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum109 (mem213 Elkies28.K28Q063.datum109 hm1) ⟨42726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum110 (mem213 Elkies28.K28Q063.datum110 hm2) ⟨42727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140793

namespace Row140794
local instance : Fact (Nat.Prime 517457) := ⟨Elkies28.K28Q063.datum119.prime⟩
noncomputable def split : SplitData 517457 where
  t0 := Elkies28.K28Q063.datum119.translatedRoot
  t1 := Elkies28.K28Q063.datum120.translatedRoot
  t2 := Elkies28.K28Q063.datum121.translatedRoot
  exponent := Elkies28.K28Q063.datum119.exponent
  root0 := Elkies28.K28Q063.datum119.root
  root1 := Elkies28.K28Q063.datum120.root
  root2 := Elkies28.K28Q063.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42736, by decide⟩ ⟨42737, by decide⟩ ⟨42738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140794) = [(42736, 2), (42737, 2), (42738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum119 (mem213 Elkies28.K28Q063.datum119 hm0) ⟨42736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum120 (mem213 Elkies28.K28Q063.datum120 hm1) ⟨42737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum121 (mem213 Elkies28.K28Q063.datum121 hm2) ⟨42738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140794

namespace Row140795
local instance : Fact (Nat.Prime 517471) := ⟨Elkies28.K28Q063.datum124.prime⟩
noncomputable def split : SplitData 517471 where
  t0 := Elkies28.K28Q063.datum124.translatedRoot
  t1 := Elkies28.K28Q063.datum125.translatedRoot
  t2 := Elkies28.K28Q063.datum126.translatedRoot
  exponent := Elkies28.K28Q063.datum124.exponent
  root0 := Elkies28.K28Q063.datum124.root
  root1 := Elkies28.K28Q063.datum125.root
  root2 := Elkies28.K28Q063.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42741, by decide⟩ ⟨42742, by decide⟩ ⟨42743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140795) = [(42741, 2), (42742, 2), (42743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum124 (mem213 Elkies28.K28Q063.datum124 hm0) ⟨42741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum125 (mem213 Elkies28.K28Q063.datum125 hm1) ⟨42742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum126 (mem213 Elkies28.K28Q063.datum126 hm2) ⟨42743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140795

namespace Row140796
local instance : Fact (Nat.Prime 517481) := ⟨Elkies28.K28Q063.datum127.prime⟩
noncomputable def split : SplitData 517481 where
  t0 := Elkies28.K28Q063.datum127.translatedRoot
  t1 := Elkies28.K28Q063.datum128.translatedRoot
  t2 := Elkies28.K28Q063.datum129.translatedRoot
  exponent := Elkies28.K28Q063.datum127.exponent
  root0 := Elkies28.K28Q063.datum127.root
  root1 := Elkies28.K28Q063.datum128.root
  root2 := Elkies28.K28Q063.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42744, by decide⟩ ⟨42745, by decide⟩ ⟨42746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140796) = [(42744, 2), (42745, 2), (42746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum127 (mem213 Elkies28.K28Q063.datum127 hm0) ⟨42744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum128 (mem213 Elkies28.K28Q063.datum128 hm1) ⟨42745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum129 (mem213 Elkies28.K28Q063.datum129 hm2) ⟨42746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140796

namespace Row140797
local instance : Fact (Nat.Prime 517507) := ⟨Elkies28.K28Q063.datum130.prime⟩
noncomputable def split : SplitData 517507 where
  t0 := Elkies28.K28Q063.datum130.translatedRoot
  t1 := Elkies28.K28Q063.datum131.translatedRoot
  t2 := Elkies28.K28Q063.datum132.translatedRoot
  exponent := Elkies28.K28Q063.datum130.exponent
  root0 := Elkies28.K28Q063.datum130.root
  root1 := Elkies28.K28Q063.datum131.root
  root2 := Elkies28.K28Q063.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42747, by decide⟩ ⟨42748, by decide⟩ ⟨42749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140797) = [(42747, 2), (42748, 2), (42749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum130 (mem213 Elkies28.K28Q063.datum130 hm0) ⟨42747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum131 (mem213 Elkies28.K28Q063.datum131 hm1) ⟨42748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum132 (mem213 Elkies28.K28Q063.datum132 hm2) ⟨42749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140797

namespace Row140798
local instance : Fact (Nat.Prime 517547) := ⟨Elkies28.K28Q063.datum135.prime⟩
noncomputable def split : SplitData 517547 where
  t0 := Elkies28.K28Q063.datum135.translatedRoot
  t1 := Elkies28.K28Q063.datum136.translatedRoot
  t2 := Elkies28.K28Q063.datum137.translatedRoot
  exponent := Elkies28.K28Q063.datum135.exponent
  root0 := Elkies28.K28Q063.datum135.root
  root1 := Elkies28.K28Q063.datum136.root
  root2 := Elkies28.K28Q063.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42752, by decide⟩ ⟨42753, by decide⟩ ⟨42754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140798) = [(42752, 2), (42753, 2), (42754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum135 (mem213 Elkies28.K28Q063.datum135 hm0) ⟨42752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum136 (mem213 Elkies28.K28Q063.datum136 hm1) ⟨42753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum137 (mem213 Elkies28.K28Q063.datum137 hm2) ⟨42754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140798

namespace Row140799
local instance : Fact (Nat.Prime 517613) := ⟨Elkies28.K28Q063.datum143.prime⟩
noncomputable def split : SplitData 517613 where
  t0 := Elkies28.K28Q063.datum143.translatedRoot
  t1 := Elkies28.K28Q063.datum144.translatedRoot
  t2 := Elkies28.K28Q063.datum145.translatedRoot
  exponent := Elkies28.K28Q063.datum143.exponent
  root0 := Elkies28.K28Q063.datum143.root
  root1 := Elkies28.K28Q063.datum144.root
  root2 := Elkies28.K28Q063.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42760, by decide⟩ ⟨42761, by decide⟩ ⟨42762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140799) = [(42760, 2), (42761, 2), (42762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum143 (mem213 Elkies28.K28Q063.datum143 hm0) ⟨42760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum144 (mem213 Elkies28.K28Q063.datum144 hm1) ⟨42761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum145 (mem213 Elkies28.K28Q063.datum145 hm2) ⟨42762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140799

namespace Row140800
local instance : Fact (Nat.Prime 517619) := ⟨Elkies28.K28Q063.datum146.prime⟩
noncomputable def split : SplitData 517619 where
  t0 := Elkies28.K28Q063.datum146.translatedRoot
  t1 := Elkies28.K28Q063.datum147.translatedRoot
  t2 := Elkies28.K28Q063.datum148.translatedRoot
  exponent := Elkies28.K28Q063.datum146.exponent
  root0 := Elkies28.K28Q063.datum146.root
  root1 := Elkies28.K28Q063.datum147.root
  root2 := Elkies28.K28Q063.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42763, by decide⟩ ⟨42764, by decide⟩ ⟨42765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140800) = [(42763, 2), (42764, 2), (42765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum146 (mem213 Elkies28.K28Q063.datum146 hm0) ⟨42763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum147 (mem213 Elkies28.K28Q063.datum147 hm1) ⟨42764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum148 (mem213 Elkies28.K28Q063.datum148 hm2) ⟨42765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140800

namespace Row140801
local instance : Fact (Nat.Prime 517729) := ⟨Elkies28.K28Q063.datum153.prime⟩
noncomputable def split : SplitData 517729 where
  t0 := Elkies28.K28Q063.datum153.translatedRoot
  t1 := Elkies28.K28Q063.datum154.translatedRoot
  t2 := Elkies28.K28Q063.datum155.translatedRoot
  exponent := Elkies28.K28Q063.datum153.exponent
  root0 := Elkies28.K28Q063.datum153.root
  root1 := Elkies28.K28Q063.datum154.root
  root2 := Elkies28.K28Q063.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42770, by decide⟩ ⟨42771, by decide⟩ ⟨42772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140801) = [(42770, 2), (42771, 2), (42772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum153 (mem213 Elkies28.K28Q063.datum153 hm0) ⟨42770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum154 (mem213 Elkies28.K28Q063.datum154 hm1) ⟨42771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum155 (mem213 Elkies28.K28Q063.datum155 hm2) ⟨42772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140801

namespace Row140802
local instance : Fact (Nat.Prime 517949) := ⟨Elkies28.K28Q063.datum163.prime⟩
noncomputable def split : SplitData 517949 where
  t0 := Elkies28.K28Q063.datum163.translatedRoot
  t1 := Elkies28.K28Q063.datum164.translatedRoot
  t2 := Elkies28.K28Q063.datum165.translatedRoot
  exponent := Elkies28.K28Q063.datum163.exponent
  root0 := Elkies28.K28Q063.datum163.root
  root1 := Elkies28.K28Q063.datum164.root
  root2 := Elkies28.K28Q063.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42780, by decide⟩ ⟨42781, by decide⟩ ⟨42782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140802) = [(42780, 2), (42781, 2), (42782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum163 (mem213 Elkies28.K28Q063.datum163 hm0) ⟨42780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum164 (mem213 Elkies28.K28Q063.datum164 hm1) ⟨42781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum165 (mem213 Elkies28.K28Q063.datum165 hm2) ⟨42782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140802

namespace Row140803
local instance : Fact (Nat.Prime 517999) := ⟨Elkies28.K28Q063.datum168.prime⟩
noncomputable def split : SplitData 517999 where
  t0 := Elkies28.K28Q063.datum168.translatedRoot
  t1 := Elkies28.K28Q063.datum169.translatedRoot
  t2 := Elkies28.K28Q063.datum170.translatedRoot
  exponent := Elkies28.K28Q063.datum168.exponent
  root0 := Elkies28.K28Q063.datum168.root
  root1 := Elkies28.K28Q063.datum169.root
  root2 := Elkies28.K28Q063.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42785, by decide⟩ ⟨42786, by decide⟩ ⟨42787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140803) = [(42785, 2), (42786, 2), (42787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum168 (mem213 Elkies28.K28Q063.datum168 hm0) ⟨42785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum169 (mem213 Elkies28.K28Q063.datum169 hm1) ⟨42786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum170 (mem213 Elkies28.K28Q063.datum170 hm2) ⟨42787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140803

namespace Row140804
local instance : Fact (Nat.Prime 518047) := ⟨Elkies28.K28Q063.datum171.prime⟩
noncomputable def split : SplitData 518047 where
  t0 := Elkies28.K28Q063.datum171.translatedRoot
  t1 := Elkies28.K28Q063.datum172.translatedRoot
  t2 := Elkies28.K28Q063.datum173.translatedRoot
  exponent := Elkies28.K28Q063.datum171.exponent
  root0 := Elkies28.K28Q063.datum171.root
  root1 := Elkies28.K28Q063.datum172.root
  root2 := Elkies28.K28Q063.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42788, by decide⟩ ⟨42789, by decide⟩ ⟨42790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140804) = [(42788, 2), (42789, 2), (42790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum171 (mem213 Elkies28.K28Q063.datum171 hm0) ⟨42788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum172 (mem213 Elkies28.K28Q063.datum172 hm1) ⟨42789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum173 (mem213 Elkies28.K28Q063.datum173 hm2) ⟨42790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140804

namespace Row140805
local instance : Fact (Nat.Prime 518057) := ⟨Elkies28.K28Q063.datum174.prime⟩
noncomputable def split : SplitData 518057 where
  t0 := Elkies28.K28Q063.datum174.translatedRoot
  t1 := Elkies28.K28Q063.datum175.translatedRoot
  t2 := Elkies28.K28Q063.datum176.translatedRoot
  exponent := Elkies28.K28Q063.datum174.exponent
  root0 := Elkies28.K28Q063.datum174.root
  root1 := Elkies28.K28Q063.datum175.root
  root2 := Elkies28.K28Q063.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42791, by decide⟩ ⟨42792, by decide⟩ ⟨42793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140805) = [(42791, 2), (42792, 2), (42793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum174 (mem213 Elkies28.K28Q063.datum174 hm0) ⟨42791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum175 (mem213 Elkies28.K28Q063.datum175 hm1) ⟨42792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum176 (mem213 Elkies28.K28Q063.datum176 hm2) ⟨42793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140805

namespace Row140806
local instance : Fact (Nat.Prime 518113) := ⟨Elkies28.K28Q063.datum180.prime⟩
noncomputable def split : SplitData 518113 where
  t0 := Elkies28.K28Q063.datum180.translatedRoot
  t1 := Elkies28.K28Q063.datum181.translatedRoot
  t2 := Elkies28.K28Q063.datum182.translatedRoot
  exponent := Elkies28.K28Q063.datum180.exponent
  root0 := Elkies28.K28Q063.datum180.root
  root1 := Elkies28.K28Q063.datum181.root
  root2 := Elkies28.K28Q063.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42797, by decide⟩ ⟨42798, by decide⟩ ⟨42799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140806) = [(42797, 2), (42798, 2), (42799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ Elkies28.K28C213.rawData := by simp [Elkies28.K28C213.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum180 (mem213 Elkies28.K28Q063.datum180 hm0) ⟨42797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum181 (mem213 Elkies28.K28Q063.datum181 hm1) ⟨42798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum182 (mem213 Elkies28.K28Q063.datum182 hm2) ⟨42799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140806

namespace Row140807
local instance : Fact (Nat.Prime 518129) := ⟨Elkies28.K28Q063.datum184.prime⟩
noncomputable def split : SplitData 518129 where
  t0 := Elkies28.K28Q063.datum184.translatedRoot
  t1 := Elkies28.K28Q063.datum185.translatedRoot
  t2 := Elkies28.K28Q063.datum186.translatedRoot
  exponent := Elkies28.K28Q063.datum184.exponent
  root0 := Elkies28.K28Q063.datum184.root
  root1 := Elkies28.K28Q063.datum185.root
  root2 := Elkies28.K28Q063.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42801, by decide⟩ ⟨42802, by decide⟩ ⟨42803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140807) = [(42801, 2), (42802, 2), (42803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum184 (mem214 Elkies28.K28Q063.datum184 hm0) ⟨42801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum185 (mem214 Elkies28.K28Q063.datum185 hm1) ⟨42802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum186 (mem214 Elkies28.K28Q063.datum186 hm2) ⟨42803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140807

namespace Row140808
local instance : Fact (Nat.Prime 518131) := ⟨Elkies28.K28Q063.datum187.prime⟩
noncomputable def split : SplitData 518131 where
  t0 := Elkies28.K28Q063.datum187.translatedRoot
  t1 := Elkies28.K28Q063.datum188.translatedRoot
  t2 := Elkies28.K28Q063.datum189.translatedRoot
  exponent := Elkies28.K28Q063.datum187.exponent
  root0 := Elkies28.K28Q063.datum187.root
  root1 := Elkies28.K28Q063.datum188.root
  root2 := Elkies28.K28Q063.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42804, by decide⟩ ⟨42805, by decide⟩ ⟨42806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140808) = [(42804, 2), (42805, 2), (42806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum187 (mem214 Elkies28.K28Q063.datum187 hm0) ⟨42804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum188 (mem214 Elkies28.K28Q063.datum188 hm1) ⟨42805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum189 (mem214 Elkies28.K28Q063.datum189 hm2) ⟨42806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140808

namespace Row140809
local instance : Fact (Nat.Prime 518153) := ⟨Elkies28.K28Q063.datum190.prime⟩
noncomputable def split : SplitData 518153 where
  t0 := Elkies28.K28Q063.datum190.translatedRoot
  t1 := Elkies28.K28Q063.datum191.translatedRoot
  t2 := Elkies28.K28Q063.datum192.translatedRoot
  exponent := Elkies28.K28Q063.datum190.exponent
  root0 := Elkies28.K28Q063.datum190.root
  root1 := Elkies28.K28Q063.datum191.root
  root2 := Elkies28.K28Q063.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42807, by decide⟩ ⟨42808, by decide⟩ ⟨42809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140809) = [(42807, 2), (42808, 2), (42809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum190 (mem214 Elkies28.K28Q063.datum190 hm0) ⟨42807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum191 (mem214 Elkies28.K28Q063.datum191 hm1) ⟨42808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum192 (mem214 Elkies28.K28Q063.datum192 hm2) ⟨42809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140809

namespace Row140810
local instance : Fact (Nat.Prime 518191) := ⟨Elkies28.K28Q063.datum194.prime⟩
noncomputable def split : SplitData 518191 where
  t0 := Elkies28.K28Q063.datum194.translatedRoot
  t1 := Elkies28.K28Q063.datum195.translatedRoot
  t2 := Elkies28.K28Q063.datum196.translatedRoot
  exponent := Elkies28.K28Q063.datum194.exponent
  root0 := Elkies28.K28Q063.datum194.root
  root1 := Elkies28.K28Q063.datum195.root
  root2 := Elkies28.K28Q063.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42811, by decide⟩ ⟨42812, by decide⟩ ⟨42813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140810) = [(42811, 2), (42812, 2), (42813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum194 (mem214 Elkies28.K28Q063.datum194 hm0) ⟨42811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum195 (mem214 Elkies28.K28Q063.datum195 hm1) ⟨42812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum196 (mem214 Elkies28.K28Q063.datum196 hm2) ⟨42813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140810

namespace Row140811
local instance : Fact (Nat.Prime 518249) := ⟨Elkies28.K28Q063.datum200.prime⟩
noncomputable def split : SplitData 518249 where
  t0 := Elkies28.K28Q063.datum200.translatedRoot
  t1 := Elkies28.K28Q063.datum201.translatedRoot
  t2 := Elkies28.K28Q063.datum202.translatedRoot
  exponent := Elkies28.K28Q063.datum200.exponent
  root0 := Elkies28.K28Q063.datum200.root
  root1 := Elkies28.K28Q063.datum201.root
  root2 := Elkies28.K28Q063.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42817, by decide⟩ ⟨42818, by decide⟩ ⟨42819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140811) = [(42817, 2), (42818, 2), (42819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum200 (mem214 Elkies28.K28Q063.datum200 hm0) ⟨42817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum201 (mem214 Elkies28.K28Q063.datum201 hm1) ⟨42818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum202 (mem214 Elkies28.K28Q063.datum202 hm2) ⟨42819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140811

namespace Row140812
local instance : Fact (Nat.Prime 518291) := ⟨Elkies28.K28Q063.datum203.prime⟩
noncomputable def split : SplitData 518291 where
  t0 := Elkies28.K28Q063.datum203.translatedRoot
  t1 := Elkies28.K28Q063.datum204.translatedRoot
  t2 := Elkies28.K28Q063.datum205.translatedRoot
  exponent := Elkies28.K28Q063.datum203.exponent
  root0 := Elkies28.K28Q063.datum203.root
  root1 := Elkies28.K28Q063.datum204.root
  root2 := Elkies28.K28Q063.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42820, by decide⟩ ⟨42821, by decide⟩ ⟨42822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140812) = [(42820, 2), (42821, 2), (42822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum203 (mem214 Elkies28.K28Q063.datum203 hm0) ⟨42820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum204 (mem214 Elkies28.K28Q063.datum204 hm1) ⟨42821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum205 (mem214 Elkies28.K28Q063.datum205 hm2) ⟨42822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140812

namespace Row140813
local instance : Fact (Nat.Prime 518389) := ⟨Elkies28.K28Q063.datum211.prime⟩
noncomputable def split : SplitData 518389 where
  t0 := Elkies28.K28Q063.datum211.translatedRoot
  t1 := Elkies28.K28Q063.datum212.translatedRoot
  t2 := Elkies28.K28Q063.datum213.translatedRoot
  exponent := Elkies28.K28Q063.datum211.exponent
  root0 := Elkies28.K28Q063.datum211.root
  root1 := Elkies28.K28Q063.datum212.root
  root2 := Elkies28.K28Q063.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42828, by decide⟩ ⟨42829, by decide⟩ ⟨42830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140813) = [(42828, 2), (42829, 2), (42830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum211 (mem214 Elkies28.K28Q063.datum211 hm0) ⟨42828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum212 (mem214 Elkies28.K28Q063.datum212 hm1) ⟨42829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum213 (mem214 Elkies28.K28Q063.datum213 hm2) ⟨42830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140813

namespace Row140814
local instance : Fact (Nat.Prime 518521) := ⟨Elkies28.K28Q063.datum220.prime⟩
noncomputable def split : SplitData 518521 where
  t0 := Elkies28.K28Q063.datum220.translatedRoot
  t1 := Elkies28.K28Q063.datum221.translatedRoot
  t2 := Elkies28.K28Q063.datum222.translatedRoot
  exponent := Elkies28.K28Q063.datum220.exponent
  root0 := Elkies28.K28Q063.datum220.root
  root1 := Elkies28.K28Q063.datum221.root
  root2 := Elkies28.K28Q063.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42837, by decide⟩ ⟨42838, by decide⟩ ⟨42839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140814) = [(42837, 2), (42838, 2), (42839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum220 (mem214 Elkies28.K28Q063.datum220 hm0) ⟨42837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum221 (mem214 Elkies28.K28Q063.datum221 hm1) ⟨42838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum222 (mem214 Elkies28.K28Q063.datum222 hm2) ⟨42839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140814

namespace Row140815
local instance : Fact (Nat.Prime 518543) := ⟨Elkies28.K28Q063.datum224.prime⟩
noncomputable def split : SplitData 518543 where
  t0 := Elkies28.K28Q063.datum224.translatedRoot
  t1 := Elkies28.K28Q063.datum225.translatedRoot
  t2 := Elkies28.K28Q063.datum226.translatedRoot
  exponent := Elkies28.K28Q063.datum224.exponent
  root0 := Elkies28.K28Q063.datum224.root
  root1 := Elkies28.K28Q063.datum225.root
  root2 := Elkies28.K28Q063.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42841, by decide⟩ ⟨42842, by decide⟩ ⟨42843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140815) = [(42841, 2), (42842, 2), (42843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum224 (mem214 Elkies28.K28Q063.datum224 hm0) ⟨42841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum225 (mem214 Elkies28.K28Q063.datum225 hm1) ⟨42842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum226 (mem214 Elkies28.K28Q063.datum226 hm2) ⟨42843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140815

namespace Row140816
local instance : Fact (Nat.Prime 518597) := ⟨Elkies28.K28Q063.datum228.prime⟩
noncomputable def split : SplitData 518597 where
  t0 := Elkies28.K28Q063.datum228.translatedRoot
  t1 := Elkies28.K28Q063.datum229.translatedRoot
  t2 := Elkies28.K28Q063.datum230.translatedRoot
  exponent := Elkies28.K28Q063.datum228.exponent
  root0 := Elkies28.K28Q063.datum228.root
  root1 := Elkies28.K28Q063.datum229.root
  root2 := Elkies28.K28Q063.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42845, by decide⟩ ⟨42846, by decide⟩ ⟨42847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140816) = [(42845, 2), (42846, 2), (42847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum228 (mem214 Elkies28.K28Q063.datum228 hm0) ⟨42845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum229 (mem214 Elkies28.K28Q063.datum229 hm1) ⟨42846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum230 (mem214 Elkies28.K28Q063.datum230 hm2) ⟨42847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140816

namespace Row140817
local instance : Fact (Nat.Prime 518761) := ⟨Elkies28.K28Q063.datum236.prime⟩
noncomputable def split : SplitData 518761 where
  t0 := Elkies28.K28Q063.datum236.translatedRoot
  t1 := Elkies28.K28Q063.datum237.translatedRoot
  t2 := Elkies28.K28Q063.datum238.translatedRoot
  exponent := Elkies28.K28Q063.datum236.exponent
  root0 := Elkies28.K28Q063.datum236.root
  root1 := Elkies28.K28Q063.datum237.root
  root2 := Elkies28.K28Q063.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42853, by decide⟩ ⟨42854, by decide⟩ ⟨42855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140817) = [(42853, 2), (42854, 2), (42855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum236 (mem214 Elkies28.K28Q063.datum236 hm0) ⟨42853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum237 (mem214 Elkies28.K28Q063.datum237 hm1) ⟨42854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum238 (mem214 Elkies28.K28Q063.datum238 hm2) ⟨42855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140817

namespace Row140818
local instance : Fact (Nat.Prime 518779) := ⟨Elkies28.K28Q063.datum240.prime⟩
noncomputable def split : SplitData 518779 where
  t0 := Elkies28.K28Q063.datum240.translatedRoot
  t1 := Elkies28.K28Q063.datum241.translatedRoot
  t2 := Elkies28.K28Q063.datum242.translatedRoot
  exponent := Elkies28.K28Q063.datum240.exponent
  root0 := Elkies28.K28Q063.datum240.root
  root1 := Elkies28.K28Q063.datum241.root
  root2 := Elkies28.K28Q063.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42857, by decide⟩ ⟨42858, by decide⟩ ⟨42859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140818) = [(42857, 2), (42858, 2), (42859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum240 (mem214 Elkies28.K28Q063.datum240 hm0) ⟨42857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum241 (mem214 Elkies28.K28Q063.datum241 hm1) ⟨42858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum242 (mem214 Elkies28.K28Q063.datum242 hm2) ⟨42859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140818

namespace Row140819
local instance : Fact (Nat.Prime 519097) := ⟨Elkies28.K28Q063.datum258.prime⟩
noncomputable def split : SplitData 519097 where
  t0 := Elkies28.K28Q063.datum258.translatedRoot
  t1 := Elkies28.K28Q063.datum259.translatedRoot
  t2 := Elkies28.K28Q063.datum260.translatedRoot
  exponent := Elkies28.K28Q063.datum258.exponent
  root0 := Elkies28.K28Q063.datum258.root
  root1 := Elkies28.K28Q063.datum259.root
  root2 := Elkies28.K28Q063.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42875, by decide⟩ ⟨42876, by decide⟩ ⟨42877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140819) = [(42875, 2), (42876, 2), (42877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum258 (mem214 Elkies28.K28Q063.datum258 hm0) ⟨42875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum259 (mem214 Elkies28.K28Q063.datum259 hm1) ⟨42876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum260 (mem214 Elkies28.K28Q063.datum260 hm2) ⟨42877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140819

namespace Row140820
local instance : Fact (Nat.Prime 519119) := ⟨Elkies28.K28Q063.datum262.prime⟩
noncomputable def split : SplitData 519119 where
  t0 := Elkies28.K28Q063.datum262.translatedRoot
  t1 := Elkies28.K28Q063.datum263.translatedRoot
  t2 := Elkies28.K28Q063.datum264.translatedRoot
  exponent := Elkies28.K28Q063.datum262.exponent
  root0 := Elkies28.K28Q063.datum262.root
  root1 := Elkies28.K28Q063.datum263.root
  root2 := Elkies28.K28Q063.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42879, by decide⟩ ⟨42880, by decide⟩ ⟨42881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140820) = [(42879, 2), (42880, 2), (42881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum262 (mem214 Elkies28.K28Q063.datum262 hm0) ⟨42879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum263 (mem214 Elkies28.K28Q063.datum263 hm1) ⟨42880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum264 (mem214 Elkies28.K28Q063.datum264 hm2) ⟨42881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140820

namespace Row140821
local instance : Fact (Nat.Prime 519227) := ⟨Elkies28.K28Q063.datum268.prime⟩
noncomputable def split : SplitData 519227 where
  t0 := Elkies28.K28Q063.datum268.translatedRoot
  t1 := Elkies28.K28Q063.datum269.translatedRoot
  t2 := Elkies28.K28Q063.datum270.translatedRoot
  exponent := Elkies28.K28Q063.datum268.exponent
  root0 := Elkies28.K28Q063.datum268.root
  root1 := Elkies28.K28Q063.datum269.root
  root2 := Elkies28.K28Q063.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42885, by decide⟩ ⟨42886, by decide⟩ ⟨42887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140821) = [(42885, 2), (42886, 2), (42887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum268 (mem214 Elkies28.K28Q063.datum268 hm0) ⟨42885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum269 (mem214 Elkies28.K28Q063.datum269 hm1) ⟨42886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum270 (mem214 Elkies28.K28Q063.datum270 hm2) ⟨42887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140821

namespace Row140822
local instance : Fact (Nat.Prime 519907) := ⟨Elkies28.K28Q063.datum299.prime⟩
noncomputable def split : SplitData 519907 where
  t0 := Elkies28.K28Q063.datum299.translatedRoot
  t1 := Elkies28.K28Q063.datum300.translatedRoot
  t2 := Elkies28.K28Q063.datum301.translatedRoot
  exponent := Elkies28.K28Q063.datum299.exponent
  root0 := Elkies28.K28Q063.datum299.root
  root1 := Elkies28.K28Q063.datum300.root
  root2 := Elkies28.K28Q063.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42916, by decide⟩ ⟨42917, by decide⟩ ⟨42918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140822) = [(42916, 2), (42917, 2), (42918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum299 (mem214 Elkies28.K28Q063.datum299 hm0) ⟨42916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum300 (mem214 Elkies28.K28Q063.datum300 hm1) ⟨42917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum301 (mem214 Elkies28.K28Q063.datum301 hm2) ⟨42918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140822

namespace Row140823
local instance : Fact (Nat.Prime 519989) := ⟨Elkies28.K28Q063.datum306.prime⟩
noncomputable def split : SplitData 519989 where
  t0 := Elkies28.K28Q063.datum306.translatedRoot
  t1 := Elkies28.K28Q063.datum307.translatedRoot
  t2 := Elkies28.K28Q063.datum308.translatedRoot
  exponent := Elkies28.K28Q063.datum306.exponent
  root0 := Elkies28.K28Q063.datum306.root
  root1 := Elkies28.K28Q063.datum307.root
  root2 := Elkies28.K28Q063.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42923, by decide⟩ ⟨42924, by decide⟩ ⟨42925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140823) = [(42923, 2), (42924, 2), (42925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum306 (mem214 Elkies28.K28Q063.datum306 hm0) ⟨42923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum307 (mem214 Elkies28.K28Q063.datum307 hm1) ⟨42924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum308 (mem214 Elkies28.K28Q063.datum308 hm2) ⟨42925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140823

namespace Row140824
local instance : Fact (Nat.Prime 520067) := ⟨Elkies28.K28Q063.datum311.prime⟩
noncomputable def split : SplitData 520067 where
  t0 := Elkies28.K28Q063.datum311.translatedRoot
  t1 := Elkies28.K28Q063.datum312.translatedRoot
  t2 := Elkies28.K28Q063.datum313.translatedRoot
  exponent := Elkies28.K28Q063.datum311.exponent
  root0 := Elkies28.K28Q063.datum311.root
  root1 := Elkies28.K28Q063.datum312.root
  root2 := Elkies28.K28Q063.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42928, by decide⟩ ⟨42929, by decide⟩ ⟨42930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140824) = [(42928, 2), (42929, 2), (42930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum311 (mem214 Elkies28.K28Q063.datum311 hm0) ⟨42928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum312 (mem214 Elkies28.K28Q063.datum312 hm1) ⟨42929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum313 (mem214 Elkies28.K28Q063.datum313 hm2) ⟨42930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140824

namespace Row140825
local instance : Fact (Nat.Prime 520103) := ⟨Elkies28.K28Q063.datum314.prime⟩
noncomputable def split : SplitData 520103 where
  t0 := Elkies28.K28Q063.datum314.translatedRoot
  t1 := Elkies28.K28Q063.datum315.translatedRoot
  t2 := Elkies28.K28Q063.datum316.translatedRoot
  exponent := Elkies28.K28Q063.datum314.exponent
  root0 := Elkies28.K28Q063.datum314.root
  root1 := Elkies28.K28Q063.datum315.root
  root2 := Elkies28.K28Q063.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42931, by decide⟩ ⟨42932, by decide⟩ ⟨42933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140825) = [(42931, 2), (42932, 2), (42933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum314 (mem214 Elkies28.K28Q063.datum314 hm0) ⟨42931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum315 (mem214 Elkies28.K28Q063.datum315 hm1) ⟨42932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum316 (mem214 Elkies28.K28Q063.datum316 hm2) ⟨42933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140825

namespace Row140826
local instance : Fact (Nat.Prime 520123) := ⟨Elkies28.K28Q063.datum318.prime⟩
noncomputable def split : SplitData 520123 where
  t0 := Elkies28.K28Q063.datum318.translatedRoot
  t1 := Elkies28.K28Q063.datum319.translatedRoot
  t2 := Elkies28.K28Q063.datum320.translatedRoot
  exponent := Elkies28.K28Q063.datum318.exponent
  root0 := Elkies28.K28Q063.datum318.root
  root1 := Elkies28.K28Q063.datum319.root
  root2 := Elkies28.K28Q063.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42935, by decide⟩ ⟨42936, by decide⟩ ⟨42937, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140826) = [(42935, 2), (42936, 2), (42937, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum318 (mem214 Elkies28.K28Q063.datum318 hm0) ⟨42935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum319 (mem214 Elkies28.K28Q063.datum319 hm1) ⟨42936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum320 (mem214 Elkies28.K28Q063.datum320 hm2) ⟨42937, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140826

namespace Row140827
local instance : Fact (Nat.Prime 520151) := ⟨Elkies28.K28Q063.datum321.prime⟩
noncomputable def split : SplitData 520151 where
  t0 := Elkies28.K28Q063.datum321.translatedRoot
  t1 := Elkies28.K28Q063.datum322.translatedRoot
  t2 := Elkies28.K28Q063.datum323.translatedRoot
  exponent := Elkies28.K28Q063.datum321.exponent
  root0 := Elkies28.K28Q063.datum321.root
  root1 := Elkies28.K28Q063.datum322.root
  root2 := Elkies28.K28Q063.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42938, by decide⟩ ⟨42939, by decide⟩ ⟨42940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140827) = [(42938, 2), (42939, 2), (42940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum321 (mem214 Elkies28.K28Q063.datum321 hm0) ⟨42938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum322 (mem214 Elkies28.K28Q063.datum322 hm1) ⟨42939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum323 (mem214 Elkies28.K28Q063.datum323 hm2) ⟨42940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140827

namespace Row140828
local instance : Fact (Nat.Prime 520193) := ⟨Elkies28.K28Q063.datum324.prime⟩
noncomputable def split : SplitData 520193 where
  t0 := Elkies28.K28Q063.datum324.translatedRoot
  t1 := Elkies28.K28Q063.datum325.translatedRoot
  t2 := Elkies28.K28Q063.datum326.translatedRoot
  exponent := Elkies28.K28Q063.datum324.exponent
  root0 := Elkies28.K28Q063.datum324.root
  root1 := Elkies28.K28Q063.datum325.root
  root2 := Elkies28.K28Q063.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42941, by decide⟩ ⟨42942, by decide⟩ ⟨42943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140828) = [(42941, 2), (42942, 2), (42943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum324 (mem214 Elkies28.K28Q063.datum324 hm0) ⟨42941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum325 (mem214 Elkies28.K28Q063.datum325 hm1) ⟨42942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum326 (mem214 Elkies28.K28Q063.datum326 hm2) ⟨42943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140828

namespace Row140829
local instance : Fact (Nat.Prime 520309) := ⟨Elkies28.K28Q063.datum330.prime⟩
noncomputable def split : SplitData 520309 where
  t0 := Elkies28.K28Q063.datum330.translatedRoot
  t1 := Elkies28.K28Q063.datum331.translatedRoot
  t2 := Elkies28.K28Q063.datum332.translatedRoot
  exponent := Elkies28.K28Q063.datum330.exponent
  root0 := Elkies28.K28Q063.datum330.root
  root1 := Elkies28.K28Q063.datum331.root
  root2 := Elkies28.K28Q063.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42947, by decide⟩ ⟨42948, by decide⟩ ⟨42949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140829) = [(42947, 2), (42948, 2), (42949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum330 (mem214 Elkies28.K28Q063.datum330 hm0) ⟨42947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum331 (mem214 Elkies28.K28Q063.datum331 hm1) ⟨42948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum332 (mem214 Elkies28.K28Q063.datum332 hm2) ⟨42949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140829

namespace Row140830
local instance : Fact (Nat.Prime 520393) := ⟨Elkies28.K28Q063.datum341.prime⟩
noncomputable def split : SplitData 520393 where
  t0 := Elkies28.K28Q063.datum341.translatedRoot
  t1 := Elkies28.K28Q063.datum342.translatedRoot
  t2 := Elkies28.K28Q063.datum343.translatedRoot
  exponent := Elkies28.K28Q063.datum341.exponent
  root0 := Elkies28.K28Q063.datum341.root
  root1 := Elkies28.K28Q063.datum342.root
  root2 := Elkies28.K28Q063.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42958, by decide⟩ ⟨42959, by decide⟩ ⟨42960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140830) = [(42958, 2), (42959, 2), (42960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum341 (mem214 Elkies28.K28Q063.datum341 hm0) ⟨42958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum342 (mem214 Elkies28.K28Q063.datum342 hm1) ⟨42959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum343 (mem214 Elkies28.K28Q063.datum343 hm2) ⟨42960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140830

namespace Row140831
local instance : Fact (Nat.Prime 520447) := ⟨Elkies28.K28Q063.datum348.prime⟩
noncomputable def split : SplitData 520447 where
  t0 := Elkies28.K28Q063.datum348.translatedRoot
  t1 := Elkies28.K28Q063.datum349.translatedRoot
  t2 := Elkies28.K28Q063.datum350.translatedRoot
  exponent := Elkies28.K28Q063.datum348.exponent
  root0 := Elkies28.K28Q063.datum348.root
  root1 := Elkies28.K28Q063.datum349.root
  root2 := Elkies28.K28Q063.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42965, by decide⟩ ⟨42966, by decide⟩ ⟨42967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140831) = [(42965, 2), (42966, 2), (42967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum348 (mem214 Elkies28.K28Q063.datum348 hm0) ⟨42965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum349 (mem214 Elkies28.K28Q063.datum349 hm1) ⟨42966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum350 (mem214 Elkies28.K28Q063.datum350 hm2) ⟨42967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140831

namespace Row140832
local instance : Fact (Nat.Prime 520451) := ⟨Elkies28.K28Q063.datum351.prime⟩
noncomputable def split : SplitData 520451 where
  t0 := Elkies28.K28Q063.datum351.translatedRoot
  t1 := Elkies28.K28Q063.datum352.translatedRoot
  t2 := Elkies28.K28Q063.datum353.translatedRoot
  exponent := Elkies28.K28Q063.datum351.exponent
  root0 := Elkies28.K28Q063.datum351.root
  root1 := Elkies28.K28Q063.datum352.root
  root2 := Elkies28.K28Q063.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42968, by decide⟩ ⟨42969, by decide⟩ ⟨42970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140832) = [(42968, 2), (42969, 2), (42970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum351 (mem214 Elkies28.K28Q063.datum351 hm0) ⟨42968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum352 (mem214 Elkies28.K28Q063.datum352 hm1) ⟨42969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum353 (mem214 Elkies28.K28Q063.datum353 hm2) ⟨42970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140832

namespace Row140833
local instance : Fact (Nat.Prime 520609) := ⟨Elkies28.K28Q063.datum359.prime⟩
noncomputable def split : SplitData 520609 where
  t0 := Elkies28.K28Q063.datum359.translatedRoot
  t1 := Elkies28.K28Q063.datum360.translatedRoot
  t2 := Elkies28.K28Q063.datum361.translatedRoot
  exponent := Elkies28.K28Q063.datum359.exponent
  root0 := Elkies28.K28Q063.datum359.root
  root1 := Elkies28.K28Q063.datum360.root
  root2 := Elkies28.K28Q063.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42976, by decide⟩ ⟨42977, by decide⟩ ⟨42978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140833) = [(42976, 2), (42977, 2), (42978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum359 (mem214 Elkies28.K28Q063.datum359 hm0) ⟨42976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum360 (mem214 Elkies28.K28Q063.datum360 hm1) ⟨42977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum361 (mem214 Elkies28.K28Q063.datum361 hm2) ⟨42978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140833

namespace Row140834
local instance : Fact (Nat.Prime 520747) := ⟨Elkies28.K28Q063.datum368.prime⟩
noncomputable def split : SplitData 520747 where
  t0 := Elkies28.K28Q063.datum368.translatedRoot
  t1 := Elkies28.K28Q063.datum369.translatedRoot
  t2 := Elkies28.K28Q063.datum370.translatedRoot
  exponent := Elkies28.K28Q063.datum368.exponent
  root0 := Elkies28.K28Q063.datum368.root
  root1 := Elkies28.K28Q063.datum369.root
  root2 := Elkies28.K28Q063.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42985, by decide⟩ ⟨42986, by decide⟩ ⟨42987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140834) = [(42985, 2), (42986, 2), (42987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum368 (mem214 Elkies28.K28Q063.datum368 hm0) ⟨42985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum369 (mem214 Elkies28.K28Q063.datum369 hm1) ⟨42986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum370 (mem214 Elkies28.K28Q063.datum370 hm2) ⟨42987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140834

namespace Row140835
local instance : Fact (Nat.Prime 520841) := ⟨Elkies28.K28Q063.datum375.prime⟩
noncomputable def split : SplitData 520841 where
  t0 := Elkies28.K28Q063.datum375.translatedRoot
  t1 := Elkies28.K28Q063.datum376.translatedRoot
  t2 := Elkies28.K28Q063.datum377.translatedRoot
  exponent := Elkies28.K28Q063.datum375.exponent
  root0 := Elkies28.K28Q063.datum375.root
  root1 := Elkies28.K28Q063.datum376.root
  root2 := Elkies28.K28Q063.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨42992, by decide⟩ ⟨42993, by decide⟩ ⟨42994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140835) = [(42992, 2), (42993, 2), (42994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ Elkies28.K28C214.rawData := by simp [Elkies28.K28C214.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum375 (mem214 Elkies28.K28Q063.datum375 hm0) ⟨42992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum376 (mem214 Elkies28.K28Q063.datum376 hm1) ⟨42993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum377 (mem214 Elkies28.K28Q063.datum377 hm2) ⟨42994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140835

namespace Row140836
local instance : Fact (Nat.Prime 521009) := ⟨Elkies28.K28Q063.datum385.prime⟩
noncomputable def split : SplitData 521009 where
  t0 := Elkies28.K28Q063.datum385.translatedRoot
  t1 := Elkies28.K28Q063.datum386.translatedRoot
  t2 := Elkies28.K28Q063.datum387.translatedRoot
  exponent := Elkies28.K28Q063.datum385.exponent
  root0 := Elkies28.K28Q063.datum385.root
  root1 := Elkies28.K28Q063.datum386.root
  root2 := Elkies28.K28Q063.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43002, by decide⟩ ⟨43003, by decide⟩ ⟨43004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140836) = [(43002, 2), (43003, 2), (43004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q063.datum385 (mem215 Elkies28.K28Q063.datum385 hm0) ⟨43002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum386 (mem215 Elkies28.K28Q063.datum386 hm1) ⟨43003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q063.datum387 (mem215 Elkies28.K28Q063.datum387 hm2) ⟨43004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140836

namespace Row140837
local instance : Fact (Nat.Prime 521399) := ⟨Elkies28.K28Q064.datum011.prime⟩
noncomputable def split : SplitData 521399 where
  t0 := Elkies28.K28Q064.datum011.translatedRoot
  t1 := Elkies28.K28Q064.datum012.translatedRoot
  t2 := Elkies28.K28Q064.datum013.translatedRoot
  exponent := Elkies28.K28Q064.datum011.exponent
  root0 := Elkies28.K28Q064.datum011.root
  root1 := Elkies28.K28Q064.datum012.root
  root2 := Elkies28.K28Q064.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43028, by decide⟩ ⟨43029, by decide⟩ ⟨43030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140837) = [(43028, 2), (43029, 2), (43030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum011 (mem215 Elkies28.K28Q064.datum011 hm0) ⟨43028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum012 (mem215 Elkies28.K28Q064.datum012 hm1) ⟨43029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum013 (mem215 Elkies28.K28Q064.datum013 hm2) ⟨43030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140837

namespace Row140838
local instance : Fact (Nat.Prime 521471) := ⟨Elkies28.K28Q064.datum015.prime⟩
noncomputable def split : SplitData 521471 where
  t0 := Elkies28.K28Q064.datum015.translatedRoot
  t1 := Elkies28.K28Q064.datum016.translatedRoot
  t2 := Elkies28.K28Q064.datum017.translatedRoot
  exponent := Elkies28.K28Q064.datum015.exponent
  root0 := Elkies28.K28Q064.datum015.root
  root1 := Elkies28.K28Q064.datum016.root
  root2 := Elkies28.K28Q064.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43032, by decide⟩ ⟨43033, by decide⟩ ⟨43034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140838) = [(43032, 2), (43033, 2), (43034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum015 (mem215 Elkies28.K28Q064.datum015 hm0) ⟨43032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum016 (mem215 Elkies28.K28Q064.datum016 hm1) ⟨43033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum017 (mem215 Elkies28.K28Q064.datum017 hm2) ⟨43034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140838

namespace Row140839
local instance : Fact (Nat.Prime 521491) := ⟨Elkies28.K28Q064.datum018.prime⟩
noncomputable def split : SplitData 521491 where
  t0 := Elkies28.K28Q064.datum018.translatedRoot
  t1 := Elkies28.K28Q064.datum019.translatedRoot
  t2 := Elkies28.K28Q064.datum020.translatedRoot
  exponent := Elkies28.K28Q064.datum018.exponent
  root0 := Elkies28.K28Q064.datum018.root
  root1 := Elkies28.K28Q064.datum019.root
  root2 := Elkies28.K28Q064.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43035, by decide⟩ ⟨43036, by decide⟩ ⟨43037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140839) = [(43035, 2), (43036, 2), (43037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum018 (mem215 Elkies28.K28Q064.datum018 hm0) ⟨43035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum019 (mem215 Elkies28.K28Q064.datum019 hm1) ⟨43036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum020 (mem215 Elkies28.K28Q064.datum020 hm2) ⟨43037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140839

namespace Row140840
local instance : Fact (Nat.Prime 521557) := ⟨Elkies28.K28Q064.datum025.prime⟩
noncomputable def split : SplitData 521557 where
  t0 := Elkies28.K28Q064.datum025.translatedRoot
  t1 := Elkies28.K28Q064.datum026.translatedRoot
  t2 := Elkies28.K28Q064.datum027.translatedRoot
  exponent := Elkies28.K28Q064.datum025.exponent
  root0 := Elkies28.K28Q064.datum025.root
  root1 := Elkies28.K28Q064.datum026.root
  root2 := Elkies28.K28Q064.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43042, by decide⟩ ⟨43043, by decide⟩ ⟨43044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140840) = [(43042, 2), (43043, 2), (43044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum025 (mem215 Elkies28.K28Q064.datum025 hm0) ⟨43042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum026 (mem215 Elkies28.K28Q064.datum026 hm1) ⟨43043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum027 (mem215 Elkies28.K28Q064.datum027 hm2) ⟨43044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140840

namespace Row140841
local instance : Fact (Nat.Prime 521567) := ⟨Elkies28.K28Q064.datum028.prime⟩
noncomputable def split : SplitData 521567 where
  t0 := Elkies28.K28Q064.datum028.translatedRoot
  t1 := Elkies28.K28Q064.datum029.translatedRoot
  t2 := Elkies28.K28Q064.datum030.translatedRoot
  exponent := Elkies28.K28Q064.datum028.exponent
  root0 := Elkies28.K28Q064.datum028.root
  root1 := Elkies28.K28Q064.datum029.root
  root2 := Elkies28.K28Q064.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43045, by decide⟩ ⟨43046, by decide⟩ ⟨43047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140841) = [(43045, 2), (43046, 2), (43047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum028 (mem215 Elkies28.K28Q064.datum028 hm0) ⟨43045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum029 (mem215 Elkies28.K28Q064.datum029 hm1) ⟨43046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum030 (mem215 Elkies28.K28Q064.datum030 hm2) ⟨43047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140841

namespace Row140842
local instance : Fact (Nat.Prime 521671) := ⟨Elkies28.K28Q064.datum036.prime⟩
noncomputable def split : SplitData 521671 where
  t0 := Elkies28.K28Q064.datum036.translatedRoot
  t1 := Elkies28.K28Q064.datum037.translatedRoot
  t2 := Elkies28.K28Q064.datum038.translatedRoot
  exponent := Elkies28.K28Q064.datum036.exponent
  root0 := Elkies28.K28Q064.datum036.root
  root1 := Elkies28.K28Q064.datum037.root
  root2 := Elkies28.K28Q064.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43053, by decide⟩ ⟨43054, by decide⟩ ⟨43055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140842) = [(43053, 2), (43054, 2), (43055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum036 (mem215 Elkies28.K28Q064.datum036 hm0) ⟨43053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum037 (mem215 Elkies28.K28Q064.datum037 hm1) ⟨43054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum038 (mem215 Elkies28.K28Q064.datum038 hm2) ⟨43055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140842

namespace Row140843
local instance : Fact (Nat.Prime 521707) := ⟨Elkies28.K28Q064.datum040.prime⟩
noncomputable def split : SplitData 521707 where
  t0 := Elkies28.K28Q064.datum040.translatedRoot
  t1 := Elkies28.K28Q064.datum041.translatedRoot
  t2 := Elkies28.K28Q064.datum042.translatedRoot
  exponent := Elkies28.K28Q064.datum040.exponent
  root0 := Elkies28.K28Q064.datum040.root
  root1 := Elkies28.K28Q064.datum041.root
  root2 := Elkies28.K28Q064.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43057, by decide⟩ ⟨43058, by decide⟩ ⟨43059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140843) = [(43057, 2), (43058, 2), (43059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum040 (mem215 Elkies28.K28Q064.datum040 hm0) ⟨43057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum041 (mem215 Elkies28.K28Q064.datum041 hm1) ⟨43058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum042 (mem215 Elkies28.K28Q064.datum042 hm2) ⟨43059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140843

namespace Row140844
local instance : Fact (Nat.Prime 521789) := ⟨Elkies28.K28Q064.datum047.prime⟩
noncomputable def split : SplitData 521789 where
  t0 := Elkies28.K28Q064.datum047.translatedRoot
  t1 := Elkies28.K28Q064.datum048.translatedRoot
  t2 := Elkies28.K28Q064.datum049.translatedRoot
  exponent := Elkies28.K28Q064.datum047.exponent
  root0 := Elkies28.K28Q064.datum047.root
  root1 := Elkies28.K28Q064.datum048.root
  root2 := Elkies28.K28Q064.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43064, by decide⟩ ⟨43065, by decide⟩ ⟨43066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140844) = [(43064, 2), (43065, 2), (43066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum047 (mem215 Elkies28.K28Q064.datum047 hm0) ⟨43064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum048 (mem215 Elkies28.K28Q064.datum048 hm1) ⟨43065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum049 (mem215 Elkies28.K28Q064.datum049 hm2) ⟨43066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140844

namespace Row140845
local instance : Fact (Nat.Prime 521809) := ⟨Elkies28.K28Q064.datum051.prime⟩
noncomputable def split : SplitData 521809 where
  t0 := Elkies28.K28Q064.datum051.translatedRoot
  t1 := Elkies28.K28Q064.datum052.translatedRoot
  t2 := Elkies28.K28Q064.datum053.translatedRoot
  exponent := Elkies28.K28Q064.datum051.exponent
  root0 := Elkies28.K28Q064.datum051.root
  root1 := Elkies28.K28Q064.datum052.root
  root2 := Elkies28.K28Q064.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43068, by decide⟩ ⟨43069, by decide⟩ ⟨43070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140845) = [(43068, 2), (43069, 2), (43070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum051 (mem215 Elkies28.K28Q064.datum051 hm0) ⟨43068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum052 (mem215 Elkies28.K28Q064.datum052 hm1) ⟨43069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum053 (mem215 Elkies28.K28Q064.datum053 hm2) ⟨43070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140845

namespace Row140846
local instance : Fact (Nat.Prime 522047) := ⟨Elkies28.K28Q064.datum064.prime⟩
noncomputable def split : SplitData 522047 where
  t0 := Elkies28.K28Q064.datum064.translatedRoot
  t1 := Elkies28.K28Q064.datum065.translatedRoot
  t2 := Elkies28.K28Q064.datum066.translatedRoot
  exponent := Elkies28.K28Q064.datum064.exponent
  root0 := Elkies28.K28Q064.datum064.root
  root1 := Elkies28.K28Q064.datum065.root
  root2 := Elkies28.K28Q064.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43081, by decide⟩ ⟨43082, by decide⟩ ⟨43083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140846) = [(43081, 2), (43082, 2), (43083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum064 (mem215 Elkies28.K28Q064.datum064 hm0) ⟨43081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum065 (mem215 Elkies28.K28Q064.datum065 hm1) ⟨43082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum066 (mem215 Elkies28.K28Q064.datum066 hm2) ⟨43083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140846

namespace Row140847
local instance : Fact (Nat.Prime 522061) := ⟨Elkies28.K28Q064.datum067.prime⟩
noncomputable def split : SplitData 522061 where
  t0 := Elkies28.K28Q064.datum067.translatedRoot
  t1 := Elkies28.K28Q064.datum068.translatedRoot
  t2 := Elkies28.K28Q064.datum069.translatedRoot
  exponent := Elkies28.K28Q064.datum067.exponent
  root0 := Elkies28.K28Q064.datum067.root
  root1 := Elkies28.K28Q064.datum068.root
  root2 := Elkies28.K28Q064.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43084, by decide⟩ ⟨43085, by decide⟩ ⟨43086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140847) = [(43084, 2), (43085, 2), (43086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum067 (mem215 Elkies28.K28Q064.datum067 hm0) ⟨43084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum068 (mem215 Elkies28.K28Q064.datum068 hm1) ⟨43085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum069 (mem215 Elkies28.K28Q064.datum069 hm2) ⟨43086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140847

def part000 : List (Fin 149155) := [rowFin 140748, rowFin 140749, rowFin 140750, rowFin 140751, rowFin 140752, rowFin 140753, rowFin 140754, rowFin 140755, rowFin 140756, rowFin 140757]

def part001 : List (Fin 149155) := [rowFin 140758, rowFin 140759, rowFin 140760, rowFin 140761, rowFin 140762, rowFin 140763, rowFin 140764, rowFin 140765, rowFin 140766, rowFin 140767]

def part002 : List (Fin 149155) := [rowFin 140768, rowFin 140769, rowFin 140770, rowFin 140771, rowFin 140772, rowFin 140773, rowFin 140774, rowFin 140775, rowFin 140776, rowFin 140777]

def part003 : List (Fin 149155) := [rowFin 140778, rowFin 140779, rowFin 140780, rowFin 140781, rowFin 140782, rowFin 140783, rowFin 140784, rowFin 140785, rowFin 140786, rowFin 140787]

def part004 : List (Fin 149155) := [rowFin 140788, rowFin 140789, rowFin 140790, rowFin 140791, rowFin 140792, rowFin 140793, rowFin 140794, rowFin 140795, rowFin 140796, rowFin 140797]

def part005 : List (Fin 149155) := [rowFin 140798, rowFin 140799, rowFin 140800, rowFin 140801, rowFin 140802, rowFin 140803, rowFin 140804, rowFin 140805, rowFin 140806, rowFin 140807]

def part006 : List (Fin 149155) := [rowFin 140808, rowFin 140809, rowFin 140810, rowFin 140811, rowFin 140812, rowFin 140813, rowFin 140814, rowFin 140815, rowFin 140816, rowFin 140817]

def part007 : List (Fin 149155) := [rowFin 140818, rowFin 140819, rowFin 140820, rowFin 140821, rowFin 140822, rowFin 140823, rowFin 140824, rowFin 140825, rowFin 140826, rowFin 140827]

def part008 : List (Fin 149155) := [rowFin 140828, rowFin 140829, rowFin 140830, rowFin 140831, rowFin 140832, rowFin 140833, rowFin 140834, rowFin 140835, rowFin 140836, rowFin 140837]

def part009 : List (Fin 149155) := [rowFin 140838, rowFin 140839, rowFin 140840, rowFin 140841, rowFin 140842, rowFin 140843, rowFin 140844, rowFin 140845, rowFin 140846, rowFin 140847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140748.done (And.intro Row140749.done (And.intro Row140750.done (And.intro Row140751.done (And.intro Row140752.done (And.intro Row140753.done (And.intro Row140754.done (And.intro Row140755.done (And.intro Row140756.done (Row140757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140758.done (And.intro Row140759.done (And.intro Row140760.done (And.intro Row140761.done (And.intro Row140762.done (And.intro Row140763.done (And.intro Row140764.done (And.intro Row140765.done (And.intro Row140766.done (Row140767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140768.done (And.intro Row140769.done (And.intro Row140770.done (And.intro Row140771.done (And.intro Row140772.done (And.intro Row140773.done (And.intro Row140774.done (And.intro Row140775.done (And.intro Row140776.done (Row140777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140778.done (And.intro Row140779.done (And.intro Row140780.done (And.intro Row140781.done (And.intro Row140782.done (And.intro Row140783.done (And.intro Row140784.done (And.intro Row140785.done (And.intro Row140786.done (Row140787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140788.done (And.intro Row140789.done (And.intro Row140790.done (And.intro Row140791.done (And.intro Row140792.done (And.intro Row140793.done (And.intro Row140794.done (And.intro Row140795.done (And.intro Row140796.done (Row140797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140798.done (And.intro Row140799.done (And.intro Row140800.done (And.intro Row140801.done (And.intro Row140802.done (And.intro Row140803.done (And.intro Row140804.done (And.intro Row140805.done (And.intro Row140806.done (Row140807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140808.done (And.intro Row140809.done (And.intro Row140810.done (And.intro Row140811.done (And.intro Row140812.done (And.intro Row140813.done (And.intro Row140814.done (And.intro Row140815.done (And.intro Row140816.done (Row140817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140818.done (And.intro Row140819.done (And.intro Row140820.done (And.intro Row140821.done (And.intro Row140822.done (And.intro Row140823.done (And.intro Row140824.done (And.intro Row140825.done (And.intro Row140826.done (Row140827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140828.done (And.intro Row140829.done (And.intro Row140830.done (And.intro Row140831.done (And.intro Row140832.done (And.intro Row140833.done (And.intro Row140834.done (And.intro Row140835.done (And.intro Row140836.done (Row140837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140838.done (And.intro Row140839.done (And.intro Row140840.done (And.intro Row140841.done (And.intro Row140842.done (And.intro Row140843.done (And.intro Row140844.done (And.intro Row140845.done (And.intro Row140846.done (Row140847.done)))))))))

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
end Elkies28.ScalarShards.G072
