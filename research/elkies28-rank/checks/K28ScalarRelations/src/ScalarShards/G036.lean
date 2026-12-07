import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q008
import roots.K28Q009
import roots.K28Q010

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G036
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem104 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C104.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem105 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C105.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem106 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C106.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem107 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C107.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row137148
local instance : Fact (Nat.Prime 236293) := ⟨Elkies28.K28Q008.datum316.prime⟩
noncomputable def split : SplitData 236293 where
  t0 := Elkies28.K28Q008.datum316.translatedRoot
  t1 := Elkies28.K28Q008.datum317.translatedRoot
  t2 := Elkies28.K28Q008.datum318.translatedRoot
  exponent := Elkies28.K28Q008.datum316.exponent
  root0 := Elkies28.K28Q008.datum316.root
  root1 := Elkies28.K28Q008.datum317.root
  root2 := Elkies28.K28Q008.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20933, by decide⟩ ⟨20934, by decide⟩ ⟨20935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137148) = [(20933, 2), (20934, 2), (20935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum316 (mem104 Elkies28.K28Q008.datum316 hm0) ⟨20933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum317 (mem104 Elkies28.K28Q008.datum317 hm1) ⟨20934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum318 (mem104 Elkies28.K28Q008.datum318 hm2) ⟨20935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137148

namespace Row137149
local instance : Fact (Nat.Prime 236377) := ⟨Elkies28.K28Q008.datum320.prime⟩
noncomputable def split : SplitData 236377 where
  t0 := Elkies28.K28Q008.datum320.translatedRoot
  t1 := Elkies28.K28Q008.datum321.translatedRoot
  t2 := Elkies28.K28Q008.datum322.translatedRoot
  exponent := Elkies28.K28Q008.datum320.exponent
  root0 := Elkies28.K28Q008.datum320.root
  root1 := Elkies28.K28Q008.datum321.root
  root2 := Elkies28.K28Q008.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20937, by decide⟩ ⟨20938, by decide⟩ ⟨20939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137149) = [(20937, 2), (20938, 2), (20939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum320 (mem104 Elkies28.K28Q008.datum320 hm0) ⟨20937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum321 (mem104 Elkies28.K28Q008.datum321 hm1) ⟨20938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum322 (mem104 Elkies28.K28Q008.datum322 hm2) ⟨20939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137149

namespace Row137150
local instance : Fact (Nat.Prime 236519) := ⟨Elkies28.K28Q008.datum329.prime⟩
noncomputable def split : SplitData 236519 where
  t0 := Elkies28.K28Q008.datum329.translatedRoot
  t1 := Elkies28.K28Q008.datum330.translatedRoot
  t2 := Elkies28.K28Q008.datum331.translatedRoot
  exponent := Elkies28.K28Q008.datum329.exponent
  root0 := Elkies28.K28Q008.datum329.root
  root1 := Elkies28.K28Q008.datum330.root
  root2 := Elkies28.K28Q008.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20946, by decide⟩ ⟨20947, by decide⟩ ⟨20948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137150) = [(20946, 2), (20947, 2), (20948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum329 (mem104 Elkies28.K28Q008.datum329 hm0) ⟨20946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum330 (mem104 Elkies28.K28Q008.datum330 hm1) ⟨20947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum331 (mem104 Elkies28.K28Q008.datum331 hm2) ⟨20948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137150

namespace Row137151
local instance : Fact (Nat.Prime 236641) := ⟨Elkies28.K28Q008.datum335.prime⟩
noncomputable def split : SplitData 236641 where
  t0 := Elkies28.K28Q008.datum335.translatedRoot
  t1 := Elkies28.K28Q008.datum336.translatedRoot
  t2 := Elkies28.K28Q008.datum337.translatedRoot
  exponent := Elkies28.K28Q008.datum335.exponent
  root0 := Elkies28.K28Q008.datum335.root
  root1 := Elkies28.K28Q008.datum336.root
  root2 := Elkies28.K28Q008.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20952, by decide⟩ ⟨20953, by decide⟩ ⟨20954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137151) = [(20952, 2), (20953, 2), (20954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum335 (mem104 Elkies28.K28Q008.datum335 hm0) ⟨20952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum336 (mem104 Elkies28.K28Q008.datum336 hm1) ⟨20953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum337 (mem104 Elkies28.K28Q008.datum337 hm2) ⟨20954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137151

namespace Row137152
local instance : Fact (Nat.Prime 236659) := ⟨Elkies28.K28Q008.datum339.prime⟩
noncomputable def split : SplitData 236659 where
  t0 := Elkies28.K28Q008.datum339.translatedRoot
  t1 := Elkies28.K28Q008.datum340.translatedRoot
  t2 := Elkies28.K28Q008.datum341.translatedRoot
  exponent := Elkies28.K28Q008.datum339.exponent
  root0 := Elkies28.K28Q008.datum339.root
  root1 := Elkies28.K28Q008.datum340.root
  root2 := Elkies28.K28Q008.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20956, by decide⟩ ⟨20957, by decide⟩ ⟨20958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137152) = [(20956, 2), (20957, 2), (20958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum339 (mem104 Elkies28.K28Q008.datum339 hm0) ⟨20956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum340 (mem104 Elkies28.K28Q008.datum340 hm1) ⟨20957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum341 (mem104 Elkies28.K28Q008.datum341 hm2) ⟨20958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137152

namespace Row137153
local instance : Fact (Nat.Prime 236699) := ⟨Elkies28.K28Q008.datum342.prime⟩
noncomputable def split : SplitData 236699 where
  t0 := Elkies28.K28Q008.datum342.translatedRoot
  t1 := Elkies28.K28Q008.datum343.translatedRoot
  t2 := Elkies28.K28Q008.datum344.translatedRoot
  exponent := Elkies28.K28Q008.datum342.exponent
  root0 := Elkies28.K28Q008.datum342.root
  root1 := Elkies28.K28Q008.datum343.root
  root2 := Elkies28.K28Q008.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20959, by decide⟩ ⟨20960, by decide⟩ ⟨20961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137153) = [(20959, 2), (20960, 2), (20961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum342 (mem104 Elkies28.K28Q008.datum342 hm0) ⟨20959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum343 (mem104 Elkies28.K28Q008.datum343 hm1) ⟨20960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum344 (mem104 Elkies28.K28Q008.datum344 hm2) ⟨20961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137153

namespace Row137154
local instance : Fact (Nat.Prime 236723) := ⟨Elkies28.K28Q008.datum348.prime⟩
noncomputable def split : SplitData 236723 where
  t0 := Elkies28.K28Q008.datum348.translatedRoot
  t1 := Elkies28.K28Q008.datum349.translatedRoot
  t2 := Elkies28.K28Q008.datum350.translatedRoot
  exponent := Elkies28.K28Q008.datum348.exponent
  root0 := Elkies28.K28Q008.datum348.root
  root1 := Elkies28.K28Q008.datum349.root
  root2 := Elkies28.K28Q008.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20965, by decide⟩ ⟨20966, by decide⟩ ⟨20967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137154) = [(20965, 2), (20966, 2), (20967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum348 (mem104 Elkies28.K28Q008.datum348 hm0) ⟨20965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum349 (mem104 Elkies28.K28Q008.datum349 hm1) ⟨20966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum350 (mem104 Elkies28.K28Q008.datum350 hm2) ⟨20967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137154

namespace Row137155
local instance : Fact (Nat.Prime 236771) := ⟨Elkies28.K28Q008.datum353.prime⟩
noncomputable def split : SplitData 236771 where
  t0 := Elkies28.K28Q008.datum353.translatedRoot
  t1 := Elkies28.K28Q008.datum354.translatedRoot
  t2 := Elkies28.K28Q008.datum355.translatedRoot
  exponent := Elkies28.K28Q008.datum353.exponent
  root0 := Elkies28.K28Q008.datum353.root
  root1 := Elkies28.K28Q008.datum354.root
  root2 := Elkies28.K28Q008.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20970, by decide⟩ ⟨20971, by decide⟩ ⟨20972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137155) = [(20970, 2), (20971, 2), (20972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum353 (mem104 Elkies28.K28Q008.datum353 hm0) ⟨20970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum354 (mem104 Elkies28.K28Q008.datum354 hm1) ⟨20971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum355 (mem104 Elkies28.K28Q008.datum355 hm2) ⟨20972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137155

namespace Row137156
local instance : Fact (Nat.Prime 236869) := ⟨Elkies28.K28Q008.datum358.prime⟩
noncomputable def split : SplitData 236869 where
  t0 := Elkies28.K28Q008.datum358.translatedRoot
  t1 := Elkies28.K28Q008.datum359.translatedRoot
  t2 := Elkies28.K28Q008.datum360.translatedRoot
  exponent := Elkies28.K28Q008.datum358.exponent
  root0 := Elkies28.K28Q008.datum358.root
  root1 := Elkies28.K28Q008.datum359.root
  root2 := Elkies28.K28Q008.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20975, by decide⟩ ⟨20976, by decide⟩ ⟨20977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137156) = [(20975, 2), (20976, 2), (20977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum358 (mem104 Elkies28.K28Q008.datum358 hm0) ⟨20975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum359 (mem104 Elkies28.K28Q008.datum359 hm1) ⟨20976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum360 (mem104 Elkies28.K28Q008.datum360 hm2) ⟨20977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137156

namespace Row137157
local instance : Fact (Nat.Prime 236909) := ⟨Elkies28.K28Q008.datum364.prime⟩
noncomputable def split : SplitData 236909 where
  t0 := Elkies28.K28Q008.datum364.translatedRoot
  t1 := Elkies28.K28Q008.datum365.translatedRoot
  t2 := Elkies28.K28Q008.datum366.translatedRoot
  exponent := Elkies28.K28Q008.datum364.exponent
  root0 := Elkies28.K28Q008.datum364.root
  root1 := Elkies28.K28Q008.datum365.root
  root2 := Elkies28.K28Q008.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20981, by decide⟩ ⟨20982, by decide⟩ ⟨20983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137157) = [(20981, 2), (20982, 2), (20983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum364 (mem104 Elkies28.K28Q008.datum364 hm0) ⟨20981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum365 (mem104 Elkies28.K28Q008.datum365 hm1) ⟨20982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum366 (mem104 Elkies28.K28Q008.datum366 hm2) ⟨20983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137157

namespace Row137158
local instance : Fact (Nat.Prime 237143) := ⟨Elkies28.K28Q008.datum376.prime⟩
noncomputable def split : SplitData 237143 where
  t0 := Elkies28.K28Q008.datum376.translatedRoot
  t1 := Elkies28.K28Q008.datum377.translatedRoot
  t2 := Elkies28.K28Q008.datum378.translatedRoot
  exponent := Elkies28.K28Q008.datum376.exponent
  root0 := Elkies28.K28Q008.datum376.root
  root1 := Elkies28.K28Q008.datum377.root
  root2 := Elkies28.K28Q008.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20993, by decide⟩ ⟨20994, by decide⟩ ⟨20995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137158) = [(20993, 2), (20994, 2), (20995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum376 (mem104 Elkies28.K28Q008.datum376 hm0) ⟨20993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum377 (mem104 Elkies28.K28Q008.datum377 hm1) ⟨20994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum378 (mem104 Elkies28.K28Q008.datum378 hm2) ⟨20995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137158

namespace Row137159
local instance : Fact (Nat.Prime 237163) := ⟨Elkies28.K28Q008.datum381.prime⟩
noncomputable def split : SplitData 237163 where
  t0 := Elkies28.K28Q008.datum381.translatedRoot
  t1 := Elkies28.K28Q008.datum382.translatedRoot
  t2 := Elkies28.K28Q008.datum383.translatedRoot
  exponent := Elkies28.K28Q008.datum381.exponent
  root0 := Elkies28.K28Q008.datum381.root
  root1 := Elkies28.K28Q008.datum382.root
  root2 := Elkies28.K28Q008.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20998, by decide⟩ ⟨20999, by decide⟩ ⟨21000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137159) = [(20998, 2), (20999, 2), (21000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum381 (mem104 Elkies28.K28Q008.datum381 hm0) ⟨20998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum382 (mem104 Elkies28.K28Q008.datum382 hm1) ⟨20999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum383 (mem105 Elkies28.K28Q008.datum383 hm2) ⟨21000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137159

namespace Row137160
local instance : Fact (Nat.Prime 237271) := ⟨Elkies28.K28Q008.datum387.prime⟩
noncomputable def split : SplitData 237271 where
  t0 := Elkies28.K28Q008.datum387.translatedRoot
  t1 := Elkies28.K28Q008.datum388.translatedRoot
  t2 := Elkies28.K28Q008.datum389.translatedRoot
  exponent := Elkies28.K28Q008.datum387.exponent
  root0 := Elkies28.K28Q008.datum387.root
  root1 := Elkies28.K28Q008.datum388.root
  root2 := Elkies28.K28Q008.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21004, by decide⟩ ⟨21005, by decide⟩ ⟨21006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137160) = [(21004, 2), (21005, 2), (21006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum387 (mem105 Elkies28.K28Q008.datum387 hm0) ⟨21004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum388 (mem105 Elkies28.K28Q008.datum388 hm1) ⟨21005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum389 (mem105 Elkies28.K28Q008.datum389 hm2) ⟨21006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137160

namespace Row137161
local instance : Fact (Nat.Prime 237313) := ⟨Elkies28.K28Q008.datum392.prime⟩
noncomputable def split : SplitData 237313 where
  t0 := Elkies28.K28Q008.datum392.translatedRoot
  t1 := Elkies28.K28Q008.datum393.translatedRoot
  t2 := Elkies28.K28Q008.datum394.translatedRoot
  exponent := Elkies28.K28Q008.datum392.exponent
  root0 := Elkies28.K28Q008.datum392.root
  root1 := Elkies28.K28Q008.datum393.root
  root2 := Elkies28.K28Q008.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21009, by decide⟩ ⟨21010, by decide⟩ ⟨21011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137161) = [(21009, 2), (21010, 2), (21011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum392 (mem105 Elkies28.K28Q008.datum392 hm0) ⟨21009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum393 (mem105 Elkies28.K28Q008.datum393 hm1) ⟨21010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum394 (mem105 Elkies28.K28Q008.datum394 hm2) ⟨21011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137161

namespace Row137162
local instance : Fact (Nat.Prime 237373) := ⟨Elkies28.K28Q008.datum397.prime⟩
noncomputable def split : SplitData 237373 where
  t0 := Elkies28.K28Q008.datum397.translatedRoot
  t1 := Elkies28.K28Q008.datum398.translatedRoot
  t2 := Elkies28.K28Q008.datum399.translatedRoot
  exponent := Elkies28.K28Q008.datum397.exponent
  root0 := Elkies28.K28Q008.datum397.root
  root1 := Elkies28.K28Q008.datum398.root
  root2 := Elkies28.K28Q008.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21014, by decide⟩ ⟨21015, by decide⟩ ⟨21016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137162) = [(21014, 2), (21015, 2), (21016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum397 (mem105 Elkies28.K28Q008.datum397 hm0) ⟨21014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum398 (mem105 Elkies28.K28Q008.datum398 hm1) ⟨21015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum399 (mem105 Elkies28.K28Q008.datum399 hm2) ⟨21016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137162

namespace Row137163
local instance : Fact (Nat.Prime 237691) := ⟨Elkies28.K28Q009.datum010.prime⟩
noncomputable def split : SplitData 237691 where
  t0 := Elkies28.K28Q009.datum010.translatedRoot
  t1 := Elkies28.K28Q009.datum011.translatedRoot
  t2 := Elkies28.K28Q009.datum012.translatedRoot
  exponent := Elkies28.K28Q009.datum010.exponent
  root0 := Elkies28.K28Q009.datum010.root
  root1 := Elkies28.K28Q009.datum011.root
  root2 := Elkies28.K28Q009.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21027, by decide⟩ ⟨21028, by decide⟩ ⟨21029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137163) = [(21027, 2), (21028, 2), (21029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum010 (mem105 Elkies28.K28Q009.datum010 hm0) ⟨21027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum011 (mem105 Elkies28.K28Q009.datum011 hm1) ⟨21028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum012 (mem105 Elkies28.K28Q009.datum012 hm2) ⟨21029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137163

namespace Row137164
local instance : Fact (Nat.Prime 237767) := ⟨Elkies28.K28Q009.datum017.prime⟩
noncomputable def split : SplitData 237767 where
  t0 := Elkies28.K28Q009.datum017.translatedRoot
  t1 := Elkies28.K28Q009.datum018.translatedRoot
  t2 := Elkies28.K28Q009.datum019.translatedRoot
  exponent := Elkies28.K28Q009.datum017.exponent
  root0 := Elkies28.K28Q009.datum017.root
  root1 := Elkies28.K28Q009.datum018.root
  root2 := Elkies28.K28Q009.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21034, by decide⟩ ⟨21035, by decide⟩ ⟨21036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137164) = [(21034, 2), (21035, 2), (21036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum017 (mem105 Elkies28.K28Q009.datum017 hm0) ⟨21034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum018 (mem105 Elkies28.K28Q009.datum018 hm1) ⟨21035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum019 (mem105 Elkies28.K28Q009.datum019 hm2) ⟨21036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137164

namespace Row137165
local instance : Fact (Nat.Prime 237791) := ⟨Elkies28.K28Q009.datum021.prime⟩
noncomputable def split : SplitData 237791 where
  t0 := Elkies28.K28Q009.datum021.translatedRoot
  t1 := Elkies28.K28Q009.datum022.translatedRoot
  t2 := Elkies28.K28Q009.datum023.translatedRoot
  exponent := Elkies28.K28Q009.datum021.exponent
  root0 := Elkies28.K28Q009.datum021.root
  root1 := Elkies28.K28Q009.datum022.root
  root2 := Elkies28.K28Q009.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21038, by decide⟩ ⟨21039, by decide⟩ ⟨21040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137165) = [(21038, 2), (21039, 2), (21040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum021 (mem105 Elkies28.K28Q009.datum021 hm0) ⟨21038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum022 (mem105 Elkies28.K28Q009.datum022 hm1) ⟨21039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum023 (mem105 Elkies28.K28Q009.datum023 hm2) ⟨21040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137165

namespace Row137166
local instance : Fact (Nat.Prime 237883) := ⟨Elkies28.K28Q009.datum026.prime⟩
noncomputable def split : SplitData 237883 where
  t0 := Elkies28.K28Q009.datum026.translatedRoot
  t1 := Elkies28.K28Q009.datum027.translatedRoot
  t2 := Elkies28.K28Q009.datum028.translatedRoot
  exponent := Elkies28.K28Q009.datum026.exponent
  root0 := Elkies28.K28Q009.datum026.root
  root1 := Elkies28.K28Q009.datum027.root
  root2 := Elkies28.K28Q009.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21043, by decide⟩ ⟨21044, by decide⟩ ⟨21045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137166) = [(21043, 2), (21044, 2), (21045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum026 (mem105 Elkies28.K28Q009.datum026 hm0) ⟨21043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum027 (mem105 Elkies28.K28Q009.datum027 hm1) ⟨21044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum028 (mem105 Elkies28.K28Q009.datum028 hm2) ⟨21045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137166

namespace Row137167
local instance : Fact (Nat.Prime 237973) := ⟨Elkies28.K28Q009.datum034.prime⟩
noncomputable def split : SplitData 237973 where
  t0 := Elkies28.K28Q009.datum034.translatedRoot
  t1 := Elkies28.K28Q009.datum035.translatedRoot
  t2 := Elkies28.K28Q009.datum036.translatedRoot
  exponent := Elkies28.K28Q009.datum034.exponent
  root0 := Elkies28.K28Q009.datum034.root
  root1 := Elkies28.K28Q009.datum035.root
  root2 := Elkies28.K28Q009.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21051, by decide⟩ ⟨21052, by decide⟩ ⟨21053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137167) = [(21051, 2), (21052, 2), (21053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum034 (mem105 Elkies28.K28Q009.datum034 hm0) ⟨21051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum035 (mem105 Elkies28.K28Q009.datum035 hm1) ⟨21052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum036 (mem105 Elkies28.K28Q009.datum036 hm2) ⟨21053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137167

namespace Row137168
local instance : Fact (Nat.Prime 238159) := ⟨Elkies28.K28Q009.datum046.prime⟩
noncomputable def split : SplitData 238159 where
  t0 := Elkies28.K28Q009.datum046.translatedRoot
  t1 := Elkies28.K28Q009.datum047.translatedRoot
  t2 := Elkies28.K28Q009.datum048.translatedRoot
  exponent := Elkies28.K28Q009.datum046.exponent
  root0 := Elkies28.K28Q009.datum046.root
  root1 := Elkies28.K28Q009.datum047.root
  root2 := Elkies28.K28Q009.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21063, by decide⟩ ⟨21064, by decide⟩ ⟨21065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137168) = [(21063, 2), (21064, 2), (21065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum046 (mem105 Elkies28.K28Q009.datum046 hm0) ⟨21063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum047 (mem105 Elkies28.K28Q009.datum047 hm1) ⟨21064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum048 (mem105 Elkies28.K28Q009.datum048 hm2) ⟨21065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137168

namespace Row137169
local instance : Fact (Nat.Prime 238207) := ⟨Elkies28.K28Q009.datum052.prime⟩
noncomputable def split : SplitData 238207 where
  t0 := Elkies28.K28Q009.datum052.translatedRoot
  t1 := Elkies28.K28Q009.datum053.translatedRoot
  t2 := Elkies28.K28Q009.datum054.translatedRoot
  exponent := Elkies28.K28Q009.datum052.exponent
  root0 := Elkies28.K28Q009.datum052.root
  root1 := Elkies28.K28Q009.datum053.root
  root2 := Elkies28.K28Q009.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21069, by decide⟩ ⟨21070, by decide⟩ ⟨21071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137169) = [(21069, 2), (21070, 2), (21071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum052 (mem105 Elkies28.K28Q009.datum052 hm0) ⟨21069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum053 (mem105 Elkies28.K28Q009.datum053 hm1) ⟨21070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum054 (mem105 Elkies28.K28Q009.datum054 hm2) ⟨21071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137169

namespace Row137170
local instance : Fact (Nat.Prime 238291) := ⟨Elkies28.K28Q009.datum061.prime⟩
noncomputable def split : SplitData 238291 where
  t0 := Elkies28.K28Q009.datum061.translatedRoot
  t1 := Elkies28.K28Q009.datum062.translatedRoot
  t2 := Elkies28.K28Q009.datum063.translatedRoot
  exponent := Elkies28.K28Q009.datum061.exponent
  root0 := Elkies28.K28Q009.datum061.root
  root1 := Elkies28.K28Q009.datum062.root
  root2 := Elkies28.K28Q009.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21078, by decide⟩ ⟨21079, by decide⟩ ⟨21080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137170) = [(21078, 2), (21079, 2), (21080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum061 (mem105 Elkies28.K28Q009.datum061 hm0) ⟨21078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum062 (mem105 Elkies28.K28Q009.datum062 hm1) ⟨21079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum063 (mem105 Elkies28.K28Q009.datum063 hm2) ⟨21080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137170

namespace Row137171
local instance : Fact (Nat.Prime 238339) := ⟨Elkies28.K28Q009.datum066.prime⟩
noncomputable def split : SplitData 238339 where
  t0 := Elkies28.K28Q009.datum066.translatedRoot
  t1 := Elkies28.K28Q009.datum067.translatedRoot
  t2 := Elkies28.K28Q009.datum068.translatedRoot
  exponent := Elkies28.K28Q009.datum066.exponent
  root0 := Elkies28.K28Q009.datum066.root
  root1 := Elkies28.K28Q009.datum067.root
  root2 := Elkies28.K28Q009.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21083, by decide⟩ ⟨21084, by decide⟩ ⟨21085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137171) = [(21083, 2), (21084, 2), (21085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum066 (mem105 Elkies28.K28Q009.datum066 hm0) ⟨21083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum067 (mem105 Elkies28.K28Q009.datum067 hm1) ⟨21084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum068 (mem105 Elkies28.K28Q009.datum068 hm2) ⟨21085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137171

namespace Row137172
local instance : Fact (Nat.Prime 238361) := ⟨Elkies28.K28Q009.datum069.prime⟩
noncomputable def split : SplitData 238361 where
  t0 := Elkies28.K28Q009.datum069.translatedRoot
  t1 := Elkies28.K28Q009.datum070.translatedRoot
  t2 := Elkies28.K28Q009.datum071.translatedRoot
  exponent := Elkies28.K28Q009.datum069.exponent
  root0 := Elkies28.K28Q009.datum069.root
  root1 := Elkies28.K28Q009.datum070.root
  root2 := Elkies28.K28Q009.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21086, by decide⟩ ⟨21087, by decide⟩ ⟨21088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137172) = [(21086, 2), (21087, 2), (21088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum069 (mem105 Elkies28.K28Q009.datum069 hm0) ⟨21086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum070 (mem105 Elkies28.K28Q009.datum070 hm1) ⟨21087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum071 (mem105 Elkies28.K28Q009.datum071 hm2) ⟨21088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137172

namespace Row137173
local instance : Fact (Nat.Prime 238369) := ⟨Elkies28.K28Q009.datum072.prime⟩
noncomputable def split : SplitData 238369 where
  t0 := Elkies28.K28Q009.datum072.translatedRoot
  t1 := Elkies28.K28Q009.datum073.translatedRoot
  t2 := Elkies28.K28Q009.datum074.translatedRoot
  exponent := Elkies28.K28Q009.datum072.exponent
  root0 := Elkies28.K28Q009.datum072.root
  root1 := Elkies28.K28Q009.datum073.root
  root2 := Elkies28.K28Q009.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21089, by decide⟩ ⟨21090, by decide⟩ ⟨21091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137173) = [(21089, 2), (21090, 2), (21091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum072 (mem105 Elkies28.K28Q009.datum072 hm0) ⟨21089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum073 (mem105 Elkies28.K28Q009.datum073 hm1) ⟨21090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum074 (mem105 Elkies28.K28Q009.datum074 hm2) ⟨21091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137173

namespace Row137174
local instance : Fact (Nat.Prime 238451) := ⟨Elkies28.K28Q009.datum079.prime⟩
noncomputable def split : SplitData 238451 where
  t0 := Elkies28.K28Q009.datum079.translatedRoot
  t1 := Elkies28.K28Q009.datum080.translatedRoot
  t2 := Elkies28.K28Q009.datum081.translatedRoot
  exponent := Elkies28.K28Q009.datum079.exponent
  root0 := Elkies28.K28Q009.datum079.root
  root1 := Elkies28.K28Q009.datum080.root
  root2 := Elkies28.K28Q009.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21096, by decide⟩ ⟨21097, by decide⟩ ⟨21098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137174) = [(21096, 2), (21097, 2), (21098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum079 (mem105 Elkies28.K28Q009.datum079 hm0) ⟨21096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum080 (mem105 Elkies28.K28Q009.datum080 hm1) ⟨21097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum081 (mem105 Elkies28.K28Q009.datum081 hm2) ⟨21098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137174

namespace Row137175
local instance : Fact (Nat.Prime 238499) := ⟨Elkies28.K28Q009.datum086.prime⟩
noncomputable def split : SplitData 238499 where
  t0 := Elkies28.K28Q009.datum086.translatedRoot
  t1 := Elkies28.K28Q009.datum087.translatedRoot
  t2 := Elkies28.K28Q009.datum088.translatedRoot
  exponent := Elkies28.K28Q009.datum086.exponent
  root0 := Elkies28.K28Q009.datum086.root
  root1 := Elkies28.K28Q009.datum087.root
  root2 := Elkies28.K28Q009.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21103, by decide⟩ ⟨21104, by decide⟩ ⟨21105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137175) = [(21103, 2), (21104, 2), (21105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum086 (mem105 Elkies28.K28Q009.datum086 hm0) ⟨21103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum087 (mem105 Elkies28.K28Q009.datum087 hm1) ⟨21104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum088 (mem105 Elkies28.K28Q009.datum088 hm2) ⟨21105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137175

namespace Row137176
local instance : Fact (Nat.Prime 238547) := ⟨Elkies28.K28Q009.datum090.prime⟩
noncomputable def split : SplitData 238547 where
  t0 := Elkies28.K28Q009.datum090.translatedRoot
  t1 := Elkies28.K28Q009.datum091.translatedRoot
  t2 := Elkies28.K28Q009.datum092.translatedRoot
  exponent := Elkies28.K28Q009.datum090.exponent
  root0 := Elkies28.K28Q009.datum090.root
  root1 := Elkies28.K28Q009.datum091.root
  root2 := Elkies28.K28Q009.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21107, by decide⟩ ⟨21108, by decide⟩ ⟨21109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137176) = [(21107, 2), (21108, 2), (21109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum090 (mem105 Elkies28.K28Q009.datum090 hm0) ⟨21107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum091 (mem105 Elkies28.K28Q009.datum091 hm1) ⟨21108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum092 (mem105 Elkies28.K28Q009.datum092 hm2) ⟨21109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137176

namespace Row137177
local instance : Fact (Nat.Prime 238573) := ⟨Elkies28.K28Q009.datum093.prime⟩
noncomputable def split : SplitData 238573 where
  t0 := Elkies28.K28Q009.datum093.translatedRoot
  t1 := Elkies28.K28Q009.datum094.translatedRoot
  t2 := Elkies28.K28Q009.datum095.translatedRoot
  exponent := Elkies28.K28Q009.datum093.exponent
  root0 := Elkies28.K28Q009.datum093.root
  root1 := Elkies28.K28Q009.datum094.root
  root2 := Elkies28.K28Q009.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21110, by decide⟩ ⟨21111, by decide⟩ ⟨21112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137177) = [(21110, 2), (21111, 2), (21112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum093 (mem105 Elkies28.K28Q009.datum093 hm0) ⟨21110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum094 (mem105 Elkies28.K28Q009.datum094 hm1) ⟨21111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum095 (mem105 Elkies28.K28Q009.datum095 hm2) ⟨21112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137177

namespace Row137178
local instance : Fact (Nat.Prime 238681) := ⟨Elkies28.K28Q009.datum099.prime⟩
noncomputable def split : SplitData 238681 where
  t0 := Elkies28.K28Q009.datum099.translatedRoot
  t1 := Elkies28.K28Q009.datum100.translatedRoot
  t2 := Elkies28.K28Q009.datum101.translatedRoot
  exponent := Elkies28.K28Q009.datum099.exponent
  root0 := Elkies28.K28Q009.datum099.root
  root1 := Elkies28.K28Q009.datum100.root
  root2 := Elkies28.K28Q009.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21116, by decide⟩ ⟨21117, by decide⟩ ⟨21118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137178) = [(21116, 2), (21117, 2), (21118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum099 (mem105 Elkies28.K28Q009.datum099 hm0) ⟨21116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum100 (mem105 Elkies28.K28Q009.datum100 hm1) ⟨21117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum101 (mem105 Elkies28.K28Q009.datum101 hm2) ⟨21118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137178

namespace Row137179
local instance : Fact (Nat.Prime 238703) := ⟨Elkies28.K28Q009.datum102.prime⟩
noncomputable def split : SplitData 238703 where
  t0 := Elkies28.K28Q009.datum102.translatedRoot
  t1 := Elkies28.K28Q009.datum103.translatedRoot
  t2 := Elkies28.K28Q009.datum104.translatedRoot
  exponent := Elkies28.K28Q009.datum102.exponent
  root0 := Elkies28.K28Q009.datum102.root
  root1 := Elkies28.K28Q009.datum103.root
  root2 := Elkies28.K28Q009.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21119, by decide⟩ ⟨21120, by decide⟩ ⟨21121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137179) = [(21119, 2), (21120, 2), (21121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum102 (mem105 Elkies28.K28Q009.datum102 hm0) ⟨21119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum103 (mem105 Elkies28.K28Q009.datum103 hm1) ⟨21120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum104 (mem105 Elkies28.K28Q009.datum104 hm2) ⟨21121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137179

namespace Row137180
local instance : Fact (Nat.Prime 238829) := ⟨Elkies28.K28Q009.datum110.prime⟩
noncomputable def split : SplitData 238829 where
  t0 := Elkies28.K28Q009.datum110.translatedRoot
  t1 := Elkies28.K28Q009.datum111.translatedRoot
  t2 := Elkies28.K28Q009.datum112.translatedRoot
  exponent := Elkies28.K28Q009.datum110.exponent
  root0 := Elkies28.K28Q009.datum110.root
  root1 := Elkies28.K28Q009.datum111.root
  root2 := Elkies28.K28Q009.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21127, by decide⟩ ⟨21128, by decide⟩ ⟨21129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137180) = [(21127, 2), (21128, 2), (21129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum110 (mem105 Elkies28.K28Q009.datum110 hm0) ⟨21127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum111 (mem105 Elkies28.K28Q009.datum111 hm1) ⟨21128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum112 (mem105 Elkies28.K28Q009.datum112 hm2) ⟨21129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137180

namespace Row137181
local instance : Fact (Nat.Prime 238841) := ⟨Elkies28.K28Q009.datum114.prime⟩
noncomputable def split : SplitData 238841 where
  t0 := Elkies28.K28Q009.datum114.translatedRoot
  t1 := Elkies28.K28Q009.datum115.translatedRoot
  t2 := Elkies28.K28Q009.datum116.translatedRoot
  exponent := Elkies28.K28Q009.datum114.exponent
  root0 := Elkies28.K28Q009.datum114.root
  root1 := Elkies28.K28Q009.datum115.root
  root2 := Elkies28.K28Q009.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21131, by decide⟩ ⟨21132, by decide⟩ ⟨21133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137181) = [(21131, 2), (21132, 2), (21133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum114 (mem105 Elkies28.K28Q009.datum114 hm0) ⟨21131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum115 (mem105 Elkies28.K28Q009.datum115 hm1) ⟨21132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum116 (mem105 Elkies28.K28Q009.datum116 hm2) ⟨21133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137181

namespace Row137182
local instance : Fact (Nat.Prime 238877) := ⟨Elkies28.K28Q009.datum117.prime⟩
noncomputable def split : SplitData 238877 where
  t0 := Elkies28.K28Q009.datum117.translatedRoot
  t1 := Elkies28.K28Q009.datum118.translatedRoot
  t2 := Elkies28.K28Q009.datum119.translatedRoot
  exponent := Elkies28.K28Q009.datum117.exponent
  root0 := Elkies28.K28Q009.datum117.root
  root1 := Elkies28.K28Q009.datum118.root
  root2 := Elkies28.K28Q009.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21134, by decide⟩ ⟨21135, by decide⟩ ⟨21136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137182) = [(21134, 2), (21135, 2), (21136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum117 (mem105 Elkies28.K28Q009.datum117 hm0) ⟨21134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum118 (mem105 Elkies28.K28Q009.datum118 hm1) ⟨21135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum119 (mem105 Elkies28.K28Q009.datum119 hm2) ⟨21136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137182

namespace Row137183
local instance : Fact (Nat.Prime 238897) := ⟨Elkies28.K28Q009.datum121.prime⟩
noncomputable def split : SplitData 238897 where
  t0 := Elkies28.K28Q009.datum121.translatedRoot
  t1 := Elkies28.K28Q009.datum122.translatedRoot
  t2 := Elkies28.K28Q009.datum123.translatedRoot
  exponent := Elkies28.K28Q009.datum121.exponent
  root0 := Elkies28.K28Q009.datum121.root
  root1 := Elkies28.K28Q009.datum122.root
  root2 := Elkies28.K28Q009.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21138, by decide⟩ ⟨21139, by decide⟩ ⟨21140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137183) = [(21138, 2), (21139, 2), (21140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum121 (mem105 Elkies28.K28Q009.datum121 hm0) ⟨21138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum122 (mem105 Elkies28.K28Q009.datum122 hm1) ⟨21139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum123 (mem105 Elkies28.K28Q009.datum123 hm2) ⟨21140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137183

namespace Row137184
local instance : Fact (Nat.Prime 238919) := ⟨Elkies28.K28Q009.datum124.prime⟩
noncomputable def split : SplitData 238919 where
  t0 := Elkies28.K28Q009.datum124.translatedRoot
  t1 := Elkies28.K28Q009.datum125.translatedRoot
  t2 := Elkies28.K28Q009.datum126.translatedRoot
  exponent := Elkies28.K28Q009.datum124.exponent
  root0 := Elkies28.K28Q009.datum124.root
  root1 := Elkies28.K28Q009.datum125.root
  root2 := Elkies28.K28Q009.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21141, by decide⟩ ⟨21142, by decide⟩ ⟨21143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137184) = [(21141, 2), (21142, 2), (21143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum124 (mem105 Elkies28.K28Q009.datum124 hm0) ⟨21141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum125 (mem105 Elkies28.K28Q009.datum125 hm1) ⟨21142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum126 (mem105 Elkies28.K28Q009.datum126 hm2) ⟨21143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137184

namespace Row137185
local instance : Fact (Nat.Prime 238921) := ⟨Elkies28.K28Q009.datum127.prime⟩
noncomputable def split : SplitData 238921 where
  t0 := Elkies28.K28Q009.datum127.translatedRoot
  t1 := Elkies28.K28Q009.datum128.translatedRoot
  t2 := Elkies28.K28Q009.datum129.translatedRoot
  exponent := Elkies28.K28Q009.datum127.exponent
  root0 := Elkies28.K28Q009.datum127.root
  root1 := Elkies28.K28Q009.datum128.root
  root2 := Elkies28.K28Q009.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21144, by decide⟩ ⟨21145, by decide⟩ ⟨21146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137185) = [(21144, 2), (21145, 2), (21146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum127 (mem105 Elkies28.K28Q009.datum127 hm0) ⟨21144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum128 (mem105 Elkies28.K28Q009.datum128 hm1) ⟨21145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum129 (mem105 Elkies28.K28Q009.datum129 hm2) ⟨21146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137185

namespace Row137186
local instance : Fact (Nat.Prime 238939) := ⟨Elkies28.K28Q009.datum130.prime⟩
noncomputable def split : SplitData 238939 where
  t0 := Elkies28.K28Q009.datum130.translatedRoot
  t1 := Elkies28.K28Q009.datum131.translatedRoot
  t2 := Elkies28.K28Q009.datum132.translatedRoot
  exponent := Elkies28.K28Q009.datum130.exponent
  root0 := Elkies28.K28Q009.datum130.root
  root1 := Elkies28.K28Q009.datum131.root
  root2 := Elkies28.K28Q009.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21147, by decide⟩ ⟨21148, by decide⟩ ⟨21149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137186) = [(21147, 2), (21148, 2), (21149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum130 (mem105 Elkies28.K28Q009.datum130 hm0) ⟨21147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum131 (mem105 Elkies28.K28Q009.datum131 hm1) ⟨21148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum132 (mem105 Elkies28.K28Q009.datum132 hm2) ⟨21149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137186

namespace Row137187
local instance : Fact (Nat.Prime 238943) := ⟨Elkies28.K28Q009.datum133.prime⟩
noncomputable def split : SplitData 238943 where
  t0 := Elkies28.K28Q009.datum133.translatedRoot
  t1 := Elkies28.K28Q009.datum134.translatedRoot
  t2 := Elkies28.K28Q009.datum135.translatedRoot
  exponent := Elkies28.K28Q009.datum133.exponent
  root0 := Elkies28.K28Q009.datum133.root
  root1 := Elkies28.K28Q009.datum134.root
  root2 := Elkies28.K28Q009.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21150, by decide⟩ ⟨21151, by decide⟩ ⟨21152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137187) = [(21150, 2), (21151, 2), (21152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum133 (mem105 Elkies28.K28Q009.datum133 hm0) ⟨21150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum134 (mem105 Elkies28.K28Q009.datum134 hm1) ⟨21151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum135 (mem105 Elkies28.K28Q009.datum135 hm2) ⟨21152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137187

namespace Row137188
local instance : Fact (Nat.Prime 239023) := ⟨Elkies28.K28Q009.datum137.prime⟩
noncomputable def split : SplitData 239023 where
  t0 := Elkies28.K28Q009.datum137.translatedRoot
  t1 := Elkies28.K28Q009.datum138.translatedRoot
  t2 := Elkies28.K28Q009.datum139.translatedRoot
  exponent := Elkies28.K28Q009.datum137.exponent
  root0 := Elkies28.K28Q009.datum137.root
  root1 := Elkies28.K28Q009.datum138.root
  root2 := Elkies28.K28Q009.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21154, by decide⟩ ⟨21155, by decide⟩ ⟨21156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137188) = [(21154, 2), (21155, 2), (21156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum137 (mem105 Elkies28.K28Q009.datum137 hm0) ⟨21154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum138 (mem105 Elkies28.K28Q009.datum138 hm1) ⟨21155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum139 (mem105 Elkies28.K28Q009.datum139 hm2) ⟨21156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137188

namespace Row137189
local instance : Fact (Nat.Prime 239027) := ⟨Elkies28.K28Q009.datum140.prime⟩
noncomputable def split : SplitData 239027 where
  t0 := Elkies28.K28Q009.datum140.translatedRoot
  t1 := Elkies28.K28Q009.datum141.translatedRoot
  t2 := Elkies28.K28Q009.datum142.translatedRoot
  exponent := Elkies28.K28Q009.datum140.exponent
  root0 := Elkies28.K28Q009.datum140.root
  root1 := Elkies28.K28Q009.datum141.root
  root2 := Elkies28.K28Q009.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21157, by decide⟩ ⟨21158, by decide⟩ ⟨21159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137189) = [(21157, 2), (21158, 2), (21159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum140 (mem105 Elkies28.K28Q009.datum140 hm0) ⟨21157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum141 (mem105 Elkies28.K28Q009.datum141 hm1) ⟨21158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum142 (mem105 Elkies28.K28Q009.datum142 hm2) ⟨21159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137189

namespace Row137190
local instance : Fact (Nat.Prime 239069) := ⟨Elkies28.K28Q009.datum143.prime⟩
noncomputable def split : SplitData 239069 where
  t0 := Elkies28.K28Q009.datum143.translatedRoot
  t1 := Elkies28.K28Q009.datum144.translatedRoot
  t2 := Elkies28.K28Q009.datum145.translatedRoot
  exponent := Elkies28.K28Q009.datum143.exponent
  root0 := Elkies28.K28Q009.datum143.root
  root1 := Elkies28.K28Q009.datum144.root
  root2 := Elkies28.K28Q009.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21160, by decide⟩ ⟨21161, by decide⟩ ⟨21162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137190) = [(21160, 2), (21161, 2), (21162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum143 (mem105 Elkies28.K28Q009.datum143 hm0) ⟨21160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum144 (mem105 Elkies28.K28Q009.datum144 hm1) ⟨21161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum145 (mem105 Elkies28.K28Q009.datum145 hm2) ⟨21162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137190

namespace Row137191
local instance : Fact (Nat.Prime 239119) := ⟨Elkies28.K28Q009.datum147.prime⟩
noncomputable def split : SplitData 239119 where
  t0 := Elkies28.K28Q009.datum147.translatedRoot
  t1 := Elkies28.K28Q009.datum148.translatedRoot
  t2 := Elkies28.K28Q009.datum149.translatedRoot
  exponent := Elkies28.K28Q009.datum147.exponent
  root0 := Elkies28.K28Q009.datum147.root
  root1 := Elkies28.K28Q009.datum148.root
  root2 := Elkies28.K28Q009.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21164, by decide⟩ ⟨21165, by decide⟩ ⟨21166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137191) = [(21164, 2), (21165, 2), (21166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum147 (mem105 Elkies28.K28Q009.datum147 hm0) ⟨21164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum148 (mem105 Elkies28.K28Q009.datum148 hm1) ⟨21165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum149 (mem105 Elkies28.K28Q009.datum149 hm2) ⟨21166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137191

namespace Row137192
local instance : Fact (Nat.Prime 239147) := ⟨Elkies28.K28Q009.datum150.prime⟩
noncomputable def split : SplitData 239147 where
  t0 := Elkies28.K28Q009.datum150.translatedRoot
  t1 := Elkies28.K28Q009.datum151.translatedRoot
  t2 := Elkies28.K28Q009.datum152.translatedRoot
  exponent := Elkies28.K28Q009.datum150.exponent
  root0 := Elkies28.K28Q009.datum150.root
  root1 := Elkies28.K28Q009.datum151.root
  root2 := Elkies28.K28Q009.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21167, by decide⟩ ⟨21168, by decide⟩ ⟨21169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137192) = [(21167, 2), (21168, 2), (21169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum150 (mem105 Elkies28.K28Q009.datum150 hm0) ⟨21167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum151 (mem105 Elkies28.K28Q009.datum151 hm1) ⟨21168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum152 (mem105 Elkies28.K28Q009.datum152 hm2) ⟨21169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137192

namespace Row137193
local instance : Fact (Nat.Prime 239297) := ⟨Elkies28.K28Q009.datum160.prime⟩
noncomputable def split : SplitData 239297 where
  t0 := Elkies28.K28Q009.datum160.translatedRoot
  t1 := Elkies28.K28Q009.datum161.translatedRoot
  t2 := Elkies28.K28Q009.datum162.translatedRoot
  exponent := Elkies28.K28Q009.datum160.exponent
  root0 := Elkies28.K28Q009.datum160.root
  root1 := Elkies28.K28Q009.datum161.root
  root2 := Elkies28.K28Q009.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21177, by decide⟩ ⟨21178, by decide⟩ ⟨21179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137193) = [(21177, 2), (21178, 2), (21179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum160 (mem105 Elkies28.K28Q009.datum160 hm0) ⟨21177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum161 (mem105 Elkies28.K28Q009.datum161 hm1) ⟨21178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum162 (mem105 Elkies28.K28Q009.datum162 hm2) ⟨21179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137193

namespace Row137194
local instance : Fact (Nat.Prime 239357) := ⟨Elkies28.K28Q009.datum166.prime⟩
noncomputable def split : SplitData 239357 where
  t0 := Elkies28.K28Q009.datum166.translatedRoot
  t1 := Elkies28.K28Q009.datum167.translatedRoot
  t2 := Elkies28.K28Q009.datum168.translatedRoot
  exponent := Elkies28.K28Q009.datum166.exponent
  root0 := Elkies28.K28Q009.datum166.root
  root1 := Elkies28.K28Q009.datum167.root
  root2 := Elkies28.K28Q009.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21183, by decide⟩ ⟨21184, by decide⟩ ⟨21185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137194) = [(21183, 2), (21184, 2), (21185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum166 (mem105 Elkies28.K28Q009.datum166 hm0) ⟨21183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum167 (mem105 Elkies28.K28Q009.datum167 hm1) ⟨21184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum168 (mem105 Elkies28.K28Q009.datum168 hm2) ⟨21185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137194

namespace Row137195
local instance : Fact (Nat.Prime 239383) := ⟨Elkies28.K28Q009.datum169.prime⟩
noncomputable def split : SplitData 239383 where
  t0 := Elkies28.K28Q009.datum169.translatedRoot
  t1 := Elkies28.K28Q009.datum170.translatedRoot
  t2 := Elkies28.K28Q009.datum171.translatedRoot
  exponent := Elkies28.K28Q009.datum169.exponent
  root0 := Elkies28.K28Q009.datum169.root
  root1 := Elkies28.K28Q009.datum170.root
  root2 := Elkies28.K28Q009.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21186, by decide⟩ ⟨21187, by decide⟩ ⟨21188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137195) = [(21186, 2), (21187, 2), (21188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum169 (mem105 Elkies28.K28Q009.datum169 hm0) ⟨21186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum170 (mem105 Elkies28.K28Q009.datum170 hm1) ⟨21187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum171 (mem105 Elkies28.K28Q009.datum171 hm2) ⟨21188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137195

namespace Row137196
local instance : Fact (Nat.Prime 239489) := ⟨Elkies28.K28Q009.datum179.prime⟩
noncomputable def split : SplitData 239489 where
  t0 := Elkies28.K28Q009.datum179.translatedRoot
  t1 := Elkies28.K28Q009.datum180.translatedRoot
  t2 := Elkies28.K28Q009.datum181.translatedRoot
  exponent := Elkies28.K28Q009.datum179.exponent
  root0 := Elkies28.K28Q009.datum179.root
  root1 := Elkies28.K28Q009.datum180.root
  root2 := Elkies28.K28Q009.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21196, by decide⟩ ⟨21197, by decide⟩ ⟨21198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137196) = [(21196, 2), (21197, 2), (21198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ Elkies28.K28C105.rawData := by simp [Elkies28.K28C105.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum179 (mem105 Elkies28.K28Q009.datum179 hm0) ⟨21196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum180 (mem105 Elkies28.K28Q009.datum180 hm1) ⟨21197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum181 (mem105 Elkies28.K28Q009.datum181 hm2) ⟨21198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137196

namespace Row137197
local instance : Fact (Nat.Prime 239527) := ⟨Elkies28.K28Q009.datum183.prime⟩
noncomputable def split : SplitData 239527 where
  t0 := Elkies28.K28Q009.datum183.translatedRoot
  t1 := Elkies28.K28Q009.datum184.translatedRoot
  t2 := Elkies28.K28Q009.datum185.translatedRoot
  exponent := Elkies28.K28Q009.datum183.exponent
  root0 := Elkies28.K28Q009.datum183.root
  root1 := Elkies28.K28Q009.datum184.root
  root2 := Elkies28.K28Q009.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21200, by decide⟩ ⟨21201, by decide⟩ ⟨21202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137197) = [(21200, 2), (21201, 2), (21202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum183 (mem106 Elkies28.K28Q009.datum183 hm0) ⟨21200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum184 (mem106 Elkies28.K28Q009.datum184 hm1) ⟨21201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum185 (mem106 Elkies28.K28Q009.datum185 hm2) ⟨21202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137197

namespace Row137198
local instance : Fact (Nat.Prime 239633) := ⟨Elkies28.K28Q009.datum190.prime⟩
noncomputable def split : SplitData 239633 where
  t0 := Elkies28.K28Q009.datum190.translatedRoot
  t1 := Elkies28.K28Q009.datum191.translatedRoot
  t2 := Elkies28.K28Q009.datum192.translatedRoot
  exponent := Elkies28.K28Q009.datum190.exponent
  root0 := Elkies28.K28Q009.datum190.root
  root1 := Elkies28.K28Q009.datum191.root
  root2 := Elkies28.K28Q009.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21207, by decide⟩ ⟨21208, by decide⟩ ⟨21209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137198) = [(21207, 2), (21208, 2), (21209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum190 (mem106 Elkies28.K28Q009.datum190 hm0) ⟨21207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum191 (mem106 Elkies28.K28Q009.datum191 hm1) ⟨21208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum192 (mem106 Elkies28.K28Q009.datum192 hm2) ⟨21209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137198

namespace Row137199
local instance : Fact (Nat.Prime 239753) := ⟨Elkies28.K28Q009.datum198.prime⟩
noncomputable def split : SplitData 239753 where
  t0 := Elkies28.K28Q009.datum198.translatedRoot
  t1 := Elkies28.K28Q009.datum199.translatedRoot
  t2 := Elkies28.K28Q009.datum200.translatedRoot
  exponent := Elkies28.K28Q009.datum198.exponent
  root0 := Elkies28.K28Q009.datum198.root
  root1 := Elkies28.K28Q009.datum199.root
  root2 := Elkies28.K28Q009.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21215, by decide⟩ ⟨21216, by decide⟩ ⟨21217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137199) = [(21215, 2), (21216, 2), (21217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum198 (mem106 Elkies28.K28Q009.datum198 hm0) ⟨21215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum199 (mem106 Elkies28.K28Q009.datum199 hm1) ⟨21216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum200 (mem106 Elkies28.K28Q009.datum200 hm2) ⟨21217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137199

namespace Row137200
local instance : Fact (Nat.Prime 239843) := ⟨Elkies28.K28Q009.datum203.prime⟩
noncomputable def split : SplitData 239843 where
  t0 := Elkies28.K28Q009.datum203.translatedRoot
  t1 := Elkies28.K28Q009.datum204.translatedRoot
  t2 := Elkies28.K28Q009.datum205.translatedRoot
  exponent := Elkies28.K28Q009.datum203.exponent
  root0 := Elkies28.K28Q009.datum203.root
  root1 := Elkies28.K28Q009.datum204.root
  root2 := Elkies28.K28Q009.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21220, by decide⟩ ⟨21221, by decide⟩ ⟨21222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137200) = [(21220, 2), (21221, 2), (21222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum203 (mem106 Elkies28.K28Q009.datum203 hm0) ⟨21220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum204 (mem106 Elkies28.K28Q009.datum204 hm1) ⟨21221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum205 (mem106 Elkies28.K28Q009.datum205 hm2) ⟨21222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137200

namespace Row137201
local instance : Fact (Nat.Prime 239893) := ⟨Elkies28.K28Q009.datum210.prime⟩
noncomputable def split : SplitData 239893 where
  t0 := Elkies28.K28Q009.datum210.translatedRoot
  t1 := Elkies28.K28Q009.datum211.translatedRoot
  t2 := Elkies28.K28Q009.datum212.translatedRoot
  exponent := Elkies28.K28Q009.datum210.exponent
  root0 := Elkies28.K28Q009.datum210.root
  root1 := Elkies28.K28Q009.datum211.root
  root2 := Elkies28.K28Q009.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21227, by decide⟩ ⟨21228, by decide⟩ ⟨21229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137201) = [(21227, 2), (21228, 2), (21229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum210 (mem106 Elkies28.K28Q009.datum210 hm0) ⟨21227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum211 (mem106 Elkies28.K28Q009.datum211 hm1) ⟨21228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum212 (mem106 Elkies28.K28Q009.datum212 hm2) ⟨21229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137201

namespace Row137202
local instance : Fact (Nat.Prime 239929) := ⟨Elkies28.K28Q009.datum213.prime⟩
noncomputable def split : SplitData 239929 where
  t0 := Elkies28.K28Q009.datum213.translatedRoot
  t1 := Elkies28.K28Q009.datum214.translatedRoot
  t2 := Elkies28.K28Q009.datum215.translatedRoot
  exponent := Elkies28.K28Q009.datum213.exponent
  root0 := Elkies28.K28Q009.datum213.root
  root1 := Elkies28.K28Q009.datum214.root
  root2 := Elkies28.K28Q009.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21230, by decide⟩ ⟨21231, by decide⟩ ⟨21232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137202) = [(21230, 2), (21231, 2), (21232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum213 (mem106 Elkies28.K28Q009.datum213 hm0) ⟨21230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum214 (mem106 Elkies28.K28Q009.datum214 hm1) ⟨21231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum215 (mem106 Elkies28.K28Q009.datum215 hm2) ⟨21232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137202

namespace Row137203
local instance : Fact (Nat.Prime 239947) := ⟨Elkies28.K28Q009.datum216.prime⟩
noncomputable def split : SplitData 239947 where
  t0 := Elkies28.K28Q009.datum216.translatedRoot
  t1 := Elkies28.K28Q009.datum217.translatedRoot
  t2 := Elkies28.K28Q009.datum218.translatedRoot
  exponent := Elkies28.K28Q009.datum216.exponent
  root0 := Elkies28.K28Q009.datum216.root
  root1 := Elkies28.K28Q009.datum217.root
  root2 := Elkies28.K28Q009.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21233, by decide⟩ ⟨21234, by decide⟩ ⟨21235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137203) = [(21233, 2), (21234, 2), (21235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum216 (mem106 Elkies28.K28Q009.datum216 hm0) ⟨21233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum217 (mem106 Elkies28.K28Q009.datum217 hm1) ⟨21234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum218 (mem106 Elkies28.K28Q009.datum218 hm2) ⟨21235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137203

namespace Row137204
local instance : Fact (Nat.Prime 240059) := ⟨Elkies28.K28Q009.datum227.prime⟩
noncomputable def split : SplitData 240059 where
  t0 := Elkies28.K28Q009.datum227.translatedRoot
  t1 := Elkies28.K28Q009.datum228.translatedRoot
  t2 := Elkies28.K28Q009.datum229.translatedRoot
  exponent := Elkies28.K28Q009.datum227.exponent
  root0 := Elkies28.K28Q009.datum227.root
  root1 := Elkies28.K28Q009.datum228.root
  root2 := Elkies28.K28Q009.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21244, by decide⟩ ⟨21245, by decide⟩ ⟨21246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137204) = [(21244, 2), (21245, 2), (21246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum227 (mem106 Elkies28.K28Q009.datum227 hm0) ⟨21244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum228 (mem106 Elkies28.K28Q009.datum228 hm1) ⟨21245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum229 (mem106 Elkies28.K28Q009.datum229 hm2) ⟨21246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137204

namespace Row137205
local instance : Fact (Nat.Prime 240169) := ⟨Elkies28.K28Q009.datum237.prime⟩
noncomputable def split : SplitData 240169 where
  t0 := Elkies28.K28Q009.datum237.translatedRoot
  t1 := Elkies28.K28Q009.datum238.translatedRoot
  t2 := Elkies28.K28Q009.datum239.translatedRoot
  exponent := Elkies28.K28Q009.datum237.exponent
  root0 := Elkies28.K28Q009.datum237.root
  root1 := Elkies28.K28Q009.datum238.root
  root2 := Elkies28.K28Q009.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21254, by decide⟩ ⟨21255, by decide⟩ ⟨21256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137205) = [(21254, 2), (21255, 2), (21256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum237 (mem106 Elkies28.K28Q009.datum237 hm0) ⟨21254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum238 (mem106 Elkies28.K28Q009.datum238 hm1) ⟨21255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum239 (mem106 Elkies28.K28Q009.datum239 hm2) ⟨21256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137205

namespace Row137206
local instance : Fact (Nat.Prime 240283) := ⟨Elkies28.K28Q009.datum247.prime⟩
noncomputable def split : SplitData 240283 where
  t0 := Elkies28.K28Q009.datum247.translatedRoot
  t1 := Elkies28.K28Q009.datum248.translatedRoot
  t2 := Elkies28.K28Q009.datum249.translatedRoot
  exponent := Elkies28.K28Q009.datum247.exponent
  root0 := Elkies28.K28Q009.datum247.root
  root1 := Elkies28.K28Q009.datum248.root
  root2 := Elkies28.K28Q009.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21264, by decide⟩ ⟨21265, by decide⟩ ⟨21266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137206) = [(21264, 2), (21265, 2), (21266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum247 (mem106 Elkies28.K28Q009.datum247 hm0) ⟨21264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum248 (mem106 Elkies28.K28Q009.datum248 hm1) ⟨21265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum249 (mem106 Elkies28.K28Q009.datum249 hm2) ⟨21266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137206

namespace Row137207
local instance : Fact (Nat.Prime 240319) := ⟨Elkies28.K28Q009.datum251.prime⟩
noncomputable def split : SplitData 240319 where
  t0 := Elkies28.K28Q009.datum251.translatedRoot
  t1 := Elkies28.K28Q009.datum252.translatedRoot
  t2 := Elkies28.K28Q009.datum253.translatedRoot
  exponent := Elkies28.K28Q009.datum251.exponent
  root0 := Elkies28.K28Q009.datum251.root
  root1 := Elkies28.K28Q009.datum252.root
  root2 := Elkies28.K28Q009.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21268, by decide⟩ ⟨21269, by decide⟩ ⟨21270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137207) = [(21268, 2), (21269, 2), (21270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum251 (mem106 Elkies28.K28Q009.datum251 hm0) ⟨21268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum252 (mem106 Elkies28.K28Q009.datum252 hm1) ⟨21269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum253 (mem106 Elkies28.K28Q009.datum253 hm2) ⟨21270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137207

namespace Row137208
local instance : Fact (Nat.Prime 240341) := ⟨Elkies28.K28Q009.datum254.prime⟩
noncomputable def split : SplitData 240341 where
  t0 := Elkies28.K28Q009.datum254.translatedRoot
  t1 := Elkies28.K28Q009.datum255.translatedRoot
  t2 := Elkies28.K28Q009.datum256.translatedRoot
  exponent := Elkies28.K28Q009.datum254.exponent
  root0 := Elkies28.K28Q009.datum254.root
  root1 := Elkies28.K28Q009.datum255.root
  root2 := Elkies28.K28Q009.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21271, by decide⟩ ⟨21272, by decide⟩ ⟨21273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137208) = [(21271, 2), (21272, 2), (21273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum254 (mem106 Elkies28.K28Q009.datum254 hm0) ⟨21271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum255 (mem106 Elkies28.K28Q009.datum255 hm1) ⟨21272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum256 (mem106 Elkies28.K28Q009.datum256 hm2) ⟨21273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137208

namespace Row137209
local instance : Fact (Nat.Prime 240473) := ⟨Elkies28.K28Q009.datum259.prime⟩
noncomputable def split : SplitData 240473 where
  t0 := Elkies28.K28Q009.datum259.translatedRoot
  t1 := Elkies28.K28Q009.datum260.translatedRoot
  t2 := Elkies28.K28Q009.datum261.translatedRoot
  exponent := Elkies28.K28Q009.datum259.exponent
  root0 := Elkies28.K28Q009.datum259.root
  root1 := Elkies28.K28Q009.datum260.root
  root2 := Elkies28.K28Q009.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21276, by decide⟩ ⟨21277, by decide⟩ ⟨21278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137209) = [(21276, 2), (21277, 2), (21278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum259 (mem106 Elkies28.K28Q009.datum259 hm0) ⟨21276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum260 (mem106 Elkies28.K28Q009.datum260 hm1) ⟨21277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum261 (mem106 Elkies28.K28Q009.datum261 hm2) ⟨21278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137209

namespace Row137210
local instance : Fact (Nat.Prime 240509) := ⟨Elkies28.K28Q009.datum264.prime⟩
noncomputable def split : SplitData 240509 where
  t0 := Elkies28.K28Q009.datum264.translatedRoot
  t1 := Elkies28.K28Q009.datum265.translatedRoot
  t2 := Elkies28.K28Q009.datum266.translatedRoot
  exponent := Elkies28.K28Q009.datum264.exponent
  root0 := Elkies28.K28Q009.datum264.root
  root1 := Elkies28.K28Q009.datum265.root
  root2 := Elkies28.K28Q009.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21281, by decide⟩ ⟨21282, by decide⟩ ⟨21283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137210) = [(21281, 2), (21282, 2), (21283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum264 (mem106 Elkies28.K28Q009.datum264 hm0) ⟨21281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum265 (mem106 Elkies28.K28Q009.datum265 hm1) ⟨21282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum266 (mem106 Elkies28.K28Q009.datum266 hm2) ⟨21283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137210

namespace Row137211
local instance : Fact (Nat.Prime 240623) := ⟨Elkies28.K28Q009.datum271.prime⟩
noncomputable def split : SplitData 240623 where
  t0 := Elkies28.K28Q009.datum271.translatedRoot
  t1 := Elkies28.K28Q009.datum272.translatedRoot
  t2 := Elkies28.K28Q009.datum273.translatedRoot
  exponent := Elkies28.K28Q009.datum271.exponent
  root0 := Elkies28.K28Q009.datum271.root
  root1 := Elkies28.K28Q009.datum272.root
  root2 := Elkies28.K28Q009.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21288, by decide⟩ ⟨21289, by decide⟩ ⟨21290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137211) = [(21288, 2), (21289, 2), (21290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum271 (mem106 Elkies28.K28Q009.datum271 hm0) ⟨21288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum272 (mem106 Elkies28.K28Q009.datum272 hm1) ⟨21289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum273 (mem106 Elkies28.K28Q009.datum273 hm2) ⟨21290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137211

namespace Row137212
local instance : Fact (Nat.Prime 240719) := ⟨Elkies28.K28Q009.datum279.prime⟩
noncomputable def split : SplitData 240719 where
  t0 := Elkies28.K28Q009.datum279.translatedRoot
  t1 := Elkies28.K28Q009.datum280.translatedRoot
  t2 := Elkies28.K28Q009.datum281.translatedRoot
  exponent := Elkies28.K28Q009.datum279.exponent
  root0 := Elkies28.K28Q009.datum279.root
  root1 := Elkies28.K28Q009.datum280.root
  root2 := Elkies28.K28Q009.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21296, by decide⟩ ⟨21297, by decide⟩ ⟨21298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137212) = [(21296, 2), (21297, 2), (21298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum279 (mem106 Elkies28.K28Q009.datum279 hm0) ⟨21296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum280 (mem106 Elkies28.K28Q009.datum280 hm1) ⟨21297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum281 (mem106 Elkies28.K28Q009.datum281 hm2) ⟨21298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137212

namespace Row137213
local instance : Fact (Nat.Prime 240739) := ⟨Elkies28.K28Q009.datum282.prime⟩
noncomputable def split : SplitData 240739 where
  t0 := Elkies28.K28Q009.datum282.translatedRoot
  t1 := Elkies28.K28Q009.datum283.translatedRoot
  t2 := Elkies28.K28Q009.datum284.translatedRoot
  exponent := Elkies28.K28Q009.datum282.exponent
  root0 := Elkies28.K28Q009.datum282.root
  root1 := Elkies28.K28Q009.datum283.root
  root2 := Elkies28.K28Q009.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21299, by decide⟩ ⟨21300, by decide⟩ ⟨21301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137213) = [(21299, 2), (21300, 2), (21301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum282 (mem106 Elkies28.K28Q009.datum282 hm0) ⟨21299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum283 (mem106 Elkies28.K28Q009.datum283 hm1) ⟨21300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum284 (mem106 Elkies28.K28Q009.datum284 hm2) ⟨21301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137213

namespace Row137214
local instance : Fact (Nat.Prime 240763) := ⟨Elkies28.K28Q009.datum286.prime⟩
noncomputable def split : SplitData 240763 where
  t0 := Elkies28.K28Q009.datum286.translatedRoot
  t1 := Elkies28.K28Q009.datum287.translatedRoot
  t2 := Elkies28.K28Q009.datum288.translatedRoot
  exponent := Elkies28.K28Q009.datum286.exponent
  root0 := Elkies28.K28Q009.datum286.root
  root1 := Elkies28.K28Q009.datum287.root
  root2 := Elkies28.K28Q009.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21303, by decide⟩ ⟨21304, by decide⟩ ⟨21305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137214) = [(21303, 2), (21304, 2), (21305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum286 (mem106 Elkies28.K28Q009.datum286 hm0) ⟨21303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum287 (mem106 Elkies28.K28Q009.datum287 hm1) ⟨21304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum288 (mem106 Elkies28.K28Q009.datum288 hm2) ⟨21305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137214

namespace Row137215
local instance : Fact (Nat.Prime 240769) := ⟨Elkies28.K28Q009.datum289.prime⟩
noncomputable def split : SplitData 240769 where
  t0 := Elkies28.K28Q009.datum289.translatedRoot
  t1 := Elkies28.K28Q009.datum290.translatedRoot
  t2 := Elkies28.K28Q009.datum291.translatedRoot
  exponent := Elkies28.K28Q009.datum289.exponent
  root0 := Elkies28.K28Q009.datum289.root
  root1 := Elkies28.K28Q009.datum290.root
  root2 := Elkies28.K28Q009.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21306, by decide⟩ ⟨21307, by decide⟩ ⟨21308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137215) = [(21306, 2), (21307, 2), (21308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum289 (mem106 Elkies28.K28Q009.datum289 hm0) ⟨21306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum290 (mem106 Elkies28.K28Q009.datum290 hm1) ⟨21307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum291 (mem106 Elkies28.K28Q009.datum291 hm2) ⟨21308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137215

namespace Row137216
local instance : Fact (Nat.Prime 240899) := ⟨Elkies28.K28Q009.datum298.prime⟩
noncomputable def split : SplitData 240899 where
  t0 := Elkies28.K28Q009.datum298.translatedRoot
  t1 := Elkies28.K28Q009.datum299.translatedRoot
  t2 := Elkies28.K28Q009.datum300.translatedRoot
  exponent := Elkies28.K28Q009.datum298.exponent
  root0 := Elkies28.K28Q009.datum298.root
  root1 := Elkies28.K28Q009.datum299.root
  root2 := Elkies28.K28Q009.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21315, by decide⟩ ⟨21316, by decide⟩ ⟨21317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137216) = [(21315, 2), (21316, 2), (21317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum298 (mem106 Elkies28.K28Q009.datum298 hm0) ⟨21315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum299 (mem106 Elkies28.K28Q009.datum299 hm1) ⟨21316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum300 (mem106 Elkies28.K28Q009.datum300 hm2) ⟨21317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137216

namespace Row137217
local instance : Fact (Nat.Prime 240953) := ⟨Elkies28.K28Q009.datum303.prime⟩
noncomputable def split : SplitData 240953 where
  t0 := Elkies28.K28Q009.datum303.translatedRoot
  t1 := Elkies28.K28Q009.datum304.translatedRoot
  t2 := Elkies28.K28Q009.datum305.translatedRoot
  exponent := Elkies28.K28Q009.datum303.exponent
  root0 := Elkies28.K28Q009.datum303.root
  root1 := Elkies28.K28Q009.datum304.root
  root2 := Elkies28.K28Q009.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21320, by decide⟩ ⟨21321, by decide⟩ ⟨21322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137217) = [(21320, 2), (21321, 2), (21322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum303 (mem106 Elkies28.K28Q009.datum303 hm0) ⟨21320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum304 (mem106 Elkies28.K28Q009.datum304 hm1) ⟨21321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum305 (mem106 Elkies28.K28Q009.datum305 hm2) ⟨21322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137217

namespace Row137218
local instance : Fact (Nat.Prime 240967) := ⟨Elkies28.K28Q009.datum306.prime⟩
noncomputable def split : SplitData 240967 where
  t0 := Elkies28.K28Q009.datum306.translatedRoot
  t1 := Elkies28.K28Q009.datum307.translatedRoot
  t2 := Elkies28.K28Q009.datum308.translatedRoot
  exponent := Elkies28.K28Q009.datum306.exponent
  root0 := Elkies28.K28Q009.datum306.root
  root1 := Elkies28.K28Q009.datum307.root
  root2 := Elkies28.K28Q009.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21323, by decide⟩ ⟨21324, by decide⟩ ⟨21325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137218) = [(21323, 2), (21324, 2), (21325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum306 (mem106 Elkies28.K28Q009.datum306 hm0) ⟨21323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum307 (mem106 Elkies28.K28Q009.datum307 hm1) ⟨21324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum308 (mem106 Elkies28.K28Q009.datum308 hm2) ⟨21325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137218

namespace Row137219
local instance : Fact (Nat.Prime 241027) := ⟨Elkies28.K28Q009.datum310.prime⟩
noncomputable def split : SplitData 241027 where
  t0 := Elkies28.K28Q009.datum310.translatedRoot
  t1 := Elkies28.K28Q009.datum311.translatedRoot
  t2 := Elkies28.K28Q009.datum312.translatedRoot
  exponent := Elkies28.K28Q009.datum310.exponent
  root0 := Elkies28.K28Q009.datum310.root
  root1 := Elkies28.K28Q009.datum311.root
  root2 := Elkies28.K28Q009.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21327, by decide⟩ ⟨21328, by decide⟩ ⟨21329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137219) = [(21327, 2), (21328, 2), (21329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum310 (mem106 Elkies28.K28Q009.datum310 hm0) ⟨21327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum311 (mem106 Elkies28.K28Q009.datum311 hm1) ⟨21328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum312 (mem106 Elkies28.K28Q009.datum312 hm2) ⟨21329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137219

namespace Row137220
local instance : Fact (Nat.Prime 241093) := ⟨Elkies28.K28Q009.datum318.prime⟩
noncomputable def split : SplitData 241093 where
  t0 := Elkies28.K28Q009.datum318.translatedRoot
  t1 := Elkies28.K28Q009.datum319.translatedRoot
  t2 := Elkies28.K28Q009.datum320.translatedRoot
  exponent := Elkies28.K28Q009.datum318.exponent
  root0 := Elkies28.K28Q009.datum318.root
  root1 := Elkies28.K28Q009.datum319.root
  root2 := Elkies28.K28Q009.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21335, by decide⟩ ⟨21336, by decide⟩ ⟨21337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137220) = [(21335, 2), (21336, 2), (21337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum318 (mem106 Elkies28.K28Q009.datum318 hm0) ⟨21335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum319 (mem106 Elkies28.K28Q009.datum319 hm1) ⟨21336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum320 (mem106 Elkies28.K28Q009.datum320 hm2) ⟨21337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137220

namespace Row137221
local instance : Fact (Nat.Prime 241169) := ⟨Elkies28.K28Q009.datum324.prime⟩
noncomputable def split : SplitData 241169 where
  t0 := Elkies28.K28Q009.datum324.translatedRoot
  t1 := Elkies28.K28Q009.datum325.translatedRoot
  t2 := Elkies28.K28Q009.datum326.translatedRoot
  exponent := Elkies28.K28Q009.datum324.exponent
  root0 := Elkies28.K28Q009.datum324.root
  root1 := Elkies28.K28Q009.datum325.root
  root2 := Elkies28.K28Q009.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21341, by decide⟩ ⟨21342, by decide⟩ ⟨21343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137221) = [(21341, 2), (21342, 2), (21343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum324 (mem106 Elkies28.K28Q009.datum324 hm0) ⟨21341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum325 (mem106 Elkies28.K28Q009.datum325 hm1) ⟨21342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum326 (mem106 Elkies28.K28Q009.datum326 hm2) ⟨21343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137221

namespace Row137222
local instance : Fact (Nat.Prime 241207) := ⟨Elkies28.K28Q009.datum327.prime⟩
noncomputable def split : SplitData 241207 where
  t0 := Elkies28.K28Q009.datum327.translatedRoot
  t1 := Elkies28.K28Q009.datum328.translatedRoot
  t2 := Elkies28.K28Q009.datum329.translatedRoot
  exponent := Elkies28.K28Q009.datum327.exponent
  root0 := Elkies28.K28Q009.datum327.root
  root1 := Elkies28.K28Q009.datum328.root
  root2 := Elkies28.K28Q009.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21344, by decide⟩ ⟨21345, by decide⟩ ⟨21346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137222) = [(21344, 2), (21345, 2), (21346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum327 (mem106 Elkies28.K28Q009.datum327 hm0) ⟨21344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum328 (mem106 Elkies28.K28Q009.datum328 hm1) ⟨21345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum329 (mem106 Elkies28.K28Q009.datum329 hm2) ⟨21346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137222

namespace Row137223
local instance : Fact (Nat.Prime 241327) := ⟨Elkies28.K28Q009.datum333.prime⟩
noncomputable def split : SplitData 241327 where
  t0 := Elkies28.K28Q009.datum333.translatedRoot
  t1 := Elkies28.K28Q009.datum334.translatedRoot
  t2 := Elkies28.K28Q009.datum335.translatedRoot
  exponent := Elkies28.K28Q009.datum333.exponent
  root0 := Elkies28.K28Q009.datum333.root
  root1 := Elkies28.K28Q009.datum334.root
  root2 := Elkies28.K28Q009.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21350, by decide⟩ ⟨21351, by decide⟩ ⟨21352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137223) = [(21350, 2), (21351, 2), (21352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum333 (mem106 Elkies28.K28Q009.datum333 hm0) ⟨21350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum334 (mem106 Elkies28.K28Q009.datum334 hm1) ⟨21351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum335 (mem106 Elkies28.K28Q009.datum335 hm2) ⟨21352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137223

namespace Row137224
local instance : Fact (Nat.Prime 241429) := ⟨Elkies28.K28Q009.datum340.prime⟩
noncomputable def split : SplitData 241429 where
  t0 := Elkies28.K28Q009.datum340.translatedRoot
  t1 := Elkies28.K28Q009.datum341.translatedRoot
  t2 := Elkies28.K28Q009.datum342.translatedRoot
  exponent := Elkies28.K28Q009.datum340.exponent
  root0 := Elkies28.K28Q009.datum340.root
  root1 := Elkies28.K28Q009.datum341.root
  root2 := Elkies28.K28Q009.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21357, by decide⟩ ⟨21358, by decide⟩ ⟨21359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137224) = [(21357, 2), (21358, 2), (21359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum340 (mem106 Elkies28.K28Q009.datum340 hm0) ⟨21357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum341 (mem106 Elkies28.K28Q009.datum341 hm1) ⟨21358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum342 (mem106 Elkies28.K28Q009.datum342 hm2) ⟨21359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137224

namespace Row137225
local instance : Fact (Nat.Prime 241537) := ⟨Elkies28.K28Q009.datum348.prime⟩
noncomputable def split : SplitData 241537 where
  t0 := Elkies28.K28Q009.datum348.translatedRoot
  t1 := Elkies28.K28Q009.datum349.translatedRoot
  t2 := Elkies28.K28Q009.datum350.translatedRoot
  exponent := Elkies28.K28Q009.datum348.exponent
  root0 := Elkies28.K28Q009.datum348.root
  root1 := Elkies28.K28Q009.datum349.root
  root2 := Elkies28.K28Q009.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21365, by decide⟩ ⟨21366, by decide⟩ ⟨21367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137225) = [(21365, 2), (21366, 2), (21367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum348 (mem106 Elkies28.K28Q009.datum348 hm0) ⟨21365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum349 (mem106 Elkies28.K28Q009.datum349 hm1) ⟨21366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum350 (mem106 Elkies28.K28Q009.datum350 hm2) ⟨21367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137225

namespace Row137226
local instance : Fact (Nat.Prime 241559) := ⟨Elkies28.K28Q009.datum352.prime⟩
noncomputable def split : SplitData 241559 where
  t0 := Elkies28.K28Q009.datum352.translatedRoot
  t1 := Elkies28.K28Q009.datum353.translatedRoot
  t2 := Elkies28.K28Q009.datum354.translatedRoot
  exponent := Elkies28.K28Q009.datum352.exponent
  root0 := Elkies28.K28Q009.datum352.root
  root1 := Elkies28.K28Q009.datum353.root
  root2 := Elkies28.K28Q009.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21369, by decide⟩ ⟨21370, by decide⟩ ⟨21371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137226) = [(21369, 2), (21370, 2), (21371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum352 (mem106 Elkies28.K28Q009.datum352 hm0) ⟨21369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum353 (mem106 Elkies28.K28Q009.datum353 hm1) ⟨21370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum354 (mem106 Elkies28.K28Q009.datum354 hm2) ⟨21371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137226

namespace Row137227
local instance : Fact (Nat.Prime 241589) := ⟨Elkies28.K28Q009.datum357.prime⟩
noncomputable def split : SplitData 241589 where
  t0 := Elkies28.K28Q009.datum357.translatedRoot
  t1 := Elkies28.K28Q009.datum358.translatedRoot
  t2 := Elkies28.K28Q009.datum359.translatedRoot
  exponent := Elkies28.K28Q009.datum357.exponent
  root0 := Elkies28.K28Q009.datum357.root
  root1 := Elkies28.K28Q009.datum358.root
  root2 := Elkies28.K28Q009.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21374, by decide⟩ ⟨21375, by decide⟩ ⟨21376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137227) = [(21374, 2), (21375, 2), (21376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum357 (mem106 Elkies28.K28Q009.datum357 hm0) ⟨21374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum358 (mem106 Elkies28.K28Q009.datum358 hm1) ⟨21375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum359 (mem106 Elkies28.K28Q009.datum359 hm2) ⟨21376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137227

namespace Row137228
local instance : Fact (Nat.Prime 241679) := ⟨Elkies28.K28Q009.datum363.prime⟩
noncomputable def split : SplitData 241679 where
  t0 := Elkies28.K28Q009.datum363.translatedRoot
  t1 := Elkies28.K28Q009.datum364.translatedRoot
  t2 := Elkies28.K28Q009.datum365.translatedRoot
  exponent := Elkies28.K28Q009.datum363.exponent
  root0 := Elkies28.K28Q009.datum363.root
  root1 := Elkies28.K28Q009.datum364.root
  root2 := Elkies28.K28Q009.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21380, by decide⟩ ⟨21381, by decide⟩ ⟨21382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137228) = [(21380, 2), (21381, 2), (21382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum363 (mem106 Elkies28.K28Q009.datum363 hm0) ⟨21380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum364 (mem106 Elkies28.K28Q009.datum364 hm1) ⟨21381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum365 (mem106 Elkies28.K28Q009.datum365 hm2) ⟨21382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137228

namespace Row137229
local instance : Fact (Nat.Prime 241823) := ⟨Elkies28.K28Q009.datum375.prime⟩
noncomputable def split : SplitData 241823 where
  t0 := Elkies28.K28Q009.datum375.translatedRoot
  t1 := Elkies28.K28Q009.datum376.translatedRoot
  t2 := Elkies28.K28Q009.datum377.translatedRoot
  exponent := Elkies28.K28Q009.datum375.exponent
  root0 := Elkies28.K28Q009.datum375.root
  root1 := Elkies28.K28Q009.datum376.root
  root2 := Elkies28.K28Q009.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21392, by decide⟩ ⟨21393, by decide⟩ ⟨21394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137229) = [(21392, 2), (21393, 2), (21394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ Elkies28.K28C106.rawData := by simp [Elkies28.K28C106.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum375 (mem106 Elkies28.K28Q009.datum375 hm0) ⟨21392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum376 (mem106 Elkies28.K28Q009.datum376 hm1) ⟨21393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum377 (mem106 Elkies28.K28Q009.datum377 hm2) ⟨21394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137229

namespace Row137230
local instance : Fact (Nat.Prime 241931) := ⟨Elkies28.K28Q009.datum384.prime⟩
noncomputable def split : SplitData 241931 where
  t0 := Elkies28.K28Q009.datum384.translatedRoot
  t1 := Elkies28.K28Q009.datum385.translatedRoot
  t2 := Elkies28.K28Q009.datum386.translatedRoot
  exponent := Elkies28.K28Q009.datum384.exponent
  root0 := Elkies28.K28Q009.datum384.root
  root1 := Elkies28.K28Q009.datum385.root
  root2 := Elkies28.K28Q009.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21401, by decide⟩ ⟨21402, by decide⟩ ⟨21403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137230) = [(21401, 2), (21402, 2), (21403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum384 (mem107 Elkies28.K28Q009.datum384 hm0) ⟨21401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum385 (mem107 Elkies28.K28Q009.datum385 hm1) ⟨21402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum386 (mem107 Elkies28.K28Q009.datum386 hm2) ⟨21403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137230

namespace Row137231
local instance : Fact (Nat.Prime 241939) := ⟨Elkies28.K28Q009.datum387.prime⟩
noncomputable def split : SplitData 241939 where
  t0 := Elkies28.K28Q009.datum387.translatedRoot
  t1 := Elkies28.K28Q009.datum388.translatedRoot
  t2 := Elkies28.K28Q009.datum389.translatedRoot
  exponent := Elkies28.K28Q009.datum387.exponent
  root0 := Elkies28.K28Q009.datum387.root
  root1 := Elkies28.K28Q009.datum388.root
  root2 := Elkies28.K28Q009.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21404, by decide⟩ ⟨21405, by decide⟩ ⟨21406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137231) = [(21404, 2), (21405, 2), (21406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum387 (mem107 Elkies28.K28Q009.datum387 hm0) ⟨21404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum388 (mem107 Elkies28.K28Q009.datum388 hm1) ⟨21405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum389 (mem107 Elkies28.K28Q009.datum389 hm2) ⟨21406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137231

namespace Row137232
local instance : Fact (Nat.Prime 241963) := ⟨Elkies28.K28Q009.datum391.prime⟩
noncomputable def split : SplitData 241963 where
  t0 := Elkies28.K28Q009.datum391.translatedRoot
  t1 := Elkies28.K28Q009.datum392.translatedRoot
  t2 := Elkies28.K28Q009.datum393.translatedRoot
  exponent := Elkies28.K28Q009.datum391.exponent
  root0 := Elkies28.K28Q009.datum391.root
  root1 := Elkies28.K28Q009.datum392.root
  root2 := Elkies28.K28Q009.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21408, by decide⟩ ⟨21409, by decide⟩ ⟨21410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137232) = [(21408, 2), (21409, 2), (21410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum391 (mem107 Elkies28.K28Q009.datum391 hm0) ⟨21408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum392 (mem107 Elkies28.K28Q009.datum392 hm1) ⟨21409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum393 (mem107 Elkies28.K28Q009.datum393 hm2) ⟨21410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137232

namespace Row137233
local instance : Fact (Nat.Prime 241979) := ⟨Elkies28.K28Q009.datum394.prime⟩
noncomputable def split : SplitData 241979 where
  t0 := Elkies28.K28Q009.datum394.translatedRoot
  t1 := Elkies28.K28Q009.datum395.translatedRoot
  t2 := Elkies28.K28Q009.datum396.translatedRoot
  exponent := Elkies28.K28Q009.datum394.exponent
  root0 := Elkies28.K28Q009.datum394.root
  root1 := Elkies28.K28Q009.datum395.root
  root2 := Elkies28.K28Q009.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21411, by decide⟩ ⟨21412, by decide⟩ ⟨21413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137233) = [(21411, 2), (21412, 2), (21413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum394 (mem107 Elkies28.K28Q009.datum394 hm0) ⟨21411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum395 (mem107 Elkies28.K28Q009.datum395 hm1) ⟨21412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q009.datum396 (mem107 Elkies28.K28Q009.datum396 hm2) ⟨21413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137233

namespace Row137234
local instance : Fact (Nat.Prime 242083) := ⟨Elkies28.K28Q009.datum399.prime⟩
noncomputable def split : SplitData 242083 where
  t0 := Elkies28.K28Q009.datum399.translatedRoot
  t1 := Elkies28.K28Q010.datum000.translatedRoot
  t2 := Elkies28.K28Q010.datum001.translatedRoot
  exponent := Elkies28.K28Q009.datum399.exponent
  root0 := Elkies28.K28Q009.datum399.root
  root1 := Elkies28.K28Q010.datum000.root
  root2 := Elkies28.K28Q010.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21416, by decide⟩ ⟨21417, by decide⟩ ⟨21418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137234) = [(21416, 2), (21417, 2), (21418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q009.datum399 (mem107 Elkies28.K28Q009.datum399 hm0) ⟨21416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum000 (mem107 Elkies28.K28Q010.datum000 hm1) ⟨21417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum001 (mem107 Elkies28.K28Q010.datum001 hm2) ⟨21418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137234

namespace Row137235
local instance : Fact (Nat.Prime 242161) := ⟨Elkies28.K28Q010.datum006.prime⟩
noncomputable def split : SplitData 242161 where
  t0 := Elkies28.K28Q010.datum006.translatedRoot
  t1 := Elkies28.K28Q010.datum007.translatedRoot
  t2 := Elkies28.K28Q010.datum008.translatedRoot
  exponent := Elkies28.K28Q010.datum006.exponent
  root0 := Elkies28.K28Q010.datum006.root
  root1 := Elkies28.K28Q010.datum007.root
  root2 := Elkies28.K28Q010.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21423, by decide⟩ ⟨21424, by decide⟩ ⟨21425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137235) = [(21423, 2), (21424, 2), (21425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum006 (mem107 Elkies28.K28Q010.datum006 hm0) ⟨21423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum007 (mem107 Elkies28.K28Q010.datum007 hm1) ⟨21424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum008 (mem107 Elkies28.K28Q010.datum008 hm2) ⟨21425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137235

namespace Row137236
local instance : Fact (Nat.Prime 242171) := ⟨Elkies28.K28Q010.datum009.prime⟩
noncomputable def split : SplitData 242171 where
  t0 := Elkies28.K28Q010.datum009.translatedRoot
  t1 := Elkies28.K28Q010.datum010.translatedRoot
  t2 := Elkies28.K28Q010.datum011.translatedRoot
  exponent := Elkies28.K28Q010.datum009.exponent
  root0 := Elkies28.K28Q010.datum009.root
  root1 := Elkies28.K28Q010.datum010.root
  root2 := Elkies28.K28Q010.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21426, by decide⟩ ⟨21427, by decide⟩ ⟨21428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137236) = [(21426, 2), (21427, 2), (21428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum009 (mem107 Elkies28.K28Q010.datum009 hm0) ⟨21426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum010 (mem107 Elkies28.K28Q010.datum010 hm1) ⟨21427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum011 (mem107 Elkies28.K28Q010.datum011 hm2) ⟨21428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137236

namespace Row137237
local instance : Fact (Nat.Prime 242201) := ⟨Elkies28.K28Q010.datum014.prime⟩
noncomputable def split : SplitData 242201 where
  t0 := Elkies28.K28Q010.datum014.translatedRoot
  t1 := Elkies28.K28Q010.datum015.translatedRoot
  t2 := Elkies28.K28Q010.datum016.translatedRoot
  exponent := Elkies28.K28Q010.datum014.exponent
  root0 := Elkies28.K28Q010.datum014.root
  root1 := Elkies28.K28Q010.datum015.root
  root2 := Elkies28.K28Q010.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21431, by decide⟩ ⟨21432, by decide⟩ ⟨21433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137237) = [(21431, 2), (21432, 2), (21433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum014 (mem107 Elkies28.K28Q010.datum014 hm0) ⟨21431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum015 (mem107 Elkies28.K28Q010.datum015 hm1) ⟨21432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum016 (mem107 Elkies28.K28Q010.datum016 hm2) ⟨21433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137237

namespace Row137238
local instance : Fact (Nat.Prime 242467) := ⟨Elkies28.K28Q010.datum032.prime⟩
noncomputable def split : SplitData 242467 where
  t0 := Elkies28.K28Q010.datum032.translatedRoot
  t1 := Elkies28.K28Q010.datum033.translatedRoot
  t2 := Elkies28.K28Q010.datum034.translatedRoot
  exponent := Elkies28.K28Q010.datum032.exponent
  root0 := Elkies28.K28Q010.datum032.root
  root1 := Elkies28.K28Q010.datum033.root
  root2 := Elkies28.K28Q010.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21449, by decide⟩ ⟨21450, by decide⟩ ⟨21451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137238) = [(21449, 2), (21450, 2), (21451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum032 (mem107 Elkies28.K28Q010.datum032 hm0) ⟨21449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum033 (mem107 Elkies28.K28Q010.datum033 hm1) ⟨21450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum034 (mem107 Elkies28.K28Q010.datum034 hm2) ⟨21451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137238

namespace Row137239
local instance : Fact (Nat.Prime 242491) := ⟨Elkies28.K28Q010.datum035.prime⟩
noncomputable def split : SplitData 242491 where
  t0 := Elkies28.K28Q010.datum035.translatedRoot
  t1 := Elkies28.K28Q010.datum036.translatedRoot
  t2 := Elkies28.K28Q010.datum037.translatedRoot
  exponent := Elkies28.K28Q010.datum035.exponent
  root0 := Elkies28.K28Q010.datum035.root
  root1 := Elkies28.K28Q010.datum036.root
  root2 := Elkies28.K28Q010.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21452, by decide⟩ ⟨21453, by decide⟩ ⟨21454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137239) = [(21452, 2), (21453, 2), (21454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum035 (mem107 Elkies28.K28Q010.datum035 hm0) ⟨21452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum036 (mem107 Elkies28.K28Q010.datum036 hm1) ⟨21453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum037 (mem107 Elkies28.K28Q010.datum037 hm2) ⟨21454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137239

namespace Row137240
local instance : Fact (Nat.Prime 242551) := ⟨Elkies28.K28Q010.datum040.prime⟩
noncomputable def split : SplitData 242551 where
  t0 := Elkies28.K28Q010.datum040.translatedRoot
  t1 := Elkies28.K28Q010.datum041.translatedRoot
  t2 := Elkies28.K28Q010.datum042.translatedRoot
  exponent := Elkies28.K28Q010.datum040.exponent
  root0 := Elkies28.K28Q010.datum040.root
  root1 := Elkies28.K28Q010.datum041.root
  root2 := Elkies28.K28Q010.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21457, by decide⟩ ⟨21458, by decide⟩ ⟨21459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137240) = [(21457, 2), (21458, 2), (21459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum040 (mem107 Elkies28.K28Q010.datum040 hm0) ⟨21457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum041 (mem107 Elkies28.K28Q010.datum041 hm1) ⟨21458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum042 (mem107 Elkies28.K28Q010.datum042 hm2) ⟨21459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137240

namespace Row137241
local instance : Fact (Nat.Prime 242647) := ⟨Elkies28.K28Q010.datum048.prime⟩
noncomputable def split : SplitData 242647 where
  t0 := Elkies28.K28Q010.datum048.translatedRoot
  t1 := Elkies28.K28Q010.datum049.translatedRoot
  t2 := Elkies28.K28Q010.datum050.translatedRoot
  exponent := Elkies28.K28Q010.datum048.exponent
  root0 := Elkies28.K28Q010.datum048.root
  root1 := Elkies28.K28Q010.datum049.root
  root2 := Elkies28.K28Q010.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21465, by decide⟩ ⟨21466, by decide⟩ ⟨21467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137241) = [(21465, 2), (21466, 2), (21467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum048 (mem107 Elkies28.K28Q010.datum048 hm0) ⟨21465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum049 (mem107 Elkies28.K28Q010.datum049 hm1) ⟨21466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum050 (mem107 Elkies28.K28Q010.datum050 hm2) ⟨21467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137241

namespace Row137242
local instance : Fact (Nat.Prime 242729) := ⟨Elkies28.K28Q010.datum053.prime⟩
noncomputable def split : SplitData 242729 where
  t0 := Elkies28.K28Q010.datum053.translatedRoot
  t1 := Elkies28.K28Q010.datum054.translatedRoot
  t2 := Elkies28.K28Q010.datum055.translatedRoot
  exponent := Elkies28.K28Q010.datum053.exponent
  root0 := Elkies28.K28Q010.datum053.root
  root1 := Elkies28.K28Q010.datum054.root
  root2 := Elkies28.K28Q010.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21470, by decide⟩ ⟨21471, by decide⟩ ⟨21472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137242) = [(21470, 2), (21471, 2), (21472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum053 (mem107 Elkies28.K28Q010.datum053 hm0) ⟨21470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum054 (mem107 Elkies28.K28Q010.datum054 hm1) ⟨21471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum055 (mem107 Elkies28.K28Q010.datum055 hm2) ⟨21472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137242

namespace Row137243
local instance : Fact (Nat.Prime 242773) := ⟨Elkies28.K28Q010.datum057.prime⟩
noncomputable def split : SplitData 242773 where
  t0 := Elkies28.K28Q010.datum057.translatedRoot
  t1 := Elkies28.K28Q010.datum058.translatedRoot
  t2 := Elkies28.K28Q010.datum059.translatedRoot
  exponent := Elkies28.K28Q010.datum057.exponent
  root0 := Elkies28.K28Q010.datum057.root
  root1 := Elkies28.K28Q010.datum058.root
  root2 := Elkies28.K28Q010.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21474, by decide⟩ ⟨21475, by decide⟩ ⟨21476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137243) = [(21474, 2), (21475, 2), (21476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum057 (mem107 Elkies28.K28Q010.datum057 hm0) ⟨21474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum058 (mem107 Elkies28.K28Q010.datum058 hm1) ⟨21475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum059 (mem107 Elkies28.K28Q010.datum059 hm2) ⟨21476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137243

namespace Row137244
local instance : Fact (Nat.Prime 242911) := ⟨Elkies28.K28Q010.datum066.prime⟩
noncomputable def split : SplitData 242911 where
  t0 := Elkies28.K28Q010.datum066.translatedRoot
  t1 := Elkies28.K28Q010.datum067.translatedRoot
  t2 := Elkies28.K28Q010.datum068.translatedRoot
  exponent := Elkies28.K28Q010.datum066.exponent
  root0 := Elkies28.K28Q010.datum066.root
  root1 := Elkies28.K28Q010.datum067.root
  root2 := Elkies28.K28Q010.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21483, by decide⟩ ⟨21484, by decide⟩ ⟨21485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137244) = [(21483, 2), (21484, 2), (21485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum066 (mem107 Elkies28.K28Q010.datum066 hm0) ⟨21483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum067 (mem107 Elkies28.K28Q010.datum067 hm1) ⟨21484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum068 (mem107 Elkies28.K28Q010.datum068 hm2) ⟨21485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137244

namespace Row137245
local instance : Fact (Nat.Prime 242923) := ⟨Elkies28.K28Q010.datum069.prime⟩
noncomputable def split : SplitData 242923 where
  t0 := Elkies28.K28Q010.datum069.translatedRoot
  t1 := Elkies28.K28Q010.datum070.translatedRoot
  t2 := Elkies28.K28Q010.datum071.translatedRoot
  exponent := Elkies28.K28Q010.datum069.exponent
  root0 := Elkies28.K28Q010.datum069.root
  root1 := Elkies28.K28Q010.datum070.root
  root2 := Elkies28.K28Q010.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21486, by decide⟩ ⟨21487, by decide⟩ ⟨21488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137245) = [(21486, 2), (21487, 2), (21488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum069 (mem107 Elkies28.K28Q010.datum069 hm0) ⟨21486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum070 (mem107 Elkies28.K28Q010.datum070 hm1) ⟨21487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum071 (mem107 Elkies28.K28Q010.datum071 hm2) ⟨21488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137245

namespace Row137246
local instance : Fact (Nat.Prime 243011) := ⟨Elkies28.K28Q010.datum075.prime⟩
noncomputable def split : SplitData 243011 where
  t0 := Elkies28.K28Q010.datum075.translatedRoot
  t1 := Elkies28.K28Q010.datum076.translatedRoot
  t2 := Elkies28.K28Q010.datum077.translatedRoot
  exponent := Elkies28.K28Q010.datum075.exponent
  root0 := Elkies28.K28Q010.datum075.root
  root1 := Elkies28.K28Q010.datum076.root
  root2 := Elkies28.K28Q010.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21492, by decide⟩ ⟨21493, by decide⟩ ⟨21494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137246) = [(21492, 2), (21493, 2), (21494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum075 (mem107 Elkies28.K28Q010.datum075 hm0) ⟨21492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum076 (mem107 Elkies28.K28Q010.datum076 hm1) ⟨21493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum077 (mem107 Elkies28.K28Q010.datum077 hm2) ⟨21494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137246

namespace Row137247
local instance : Fact (Nat.Prime 243073) := ⟨Elkies28.K28Q010.datum078.prime⟩
noncomputable def split : SplitData 243073 where
  t0 := Elkies28.K28Q010.datum078.translatedRoot
  t1 := Elkies28.K28Q010.datum079.translatedRoot
  t2 := Elkies28.K28Q010.datum080.translatedRoot
  exponent := Elkies28.K28Q010.datum078.exponent
  root0 := Elkies28.K28Q010.datum078.root
  root1 := Elkies28.K28Q010.datum079.root
  root2 := Elkies28.K28Q010.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨21495, by decide⟩ ⟨21496, by decide⟩ ⟨21497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137247) = [(21495, 2), (21496, 2), (21497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ Elkies28.K28C107.rawData := by simp [Elkies28.K28C107.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q010.datum078 (mem107 Elkies28.K28Q010.datum078 hm0) ⟨21495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum079 (mem107 Elkies28.K28Q010.datum079 hm1) ⟨21496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q010.datum080 (mem107 Elkies28.K28Q010.datum080 hm2) ⟨21497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137247

def part000 : List (Fin 149155) := [rowFin 137148, rowFin 137149, rowFin 137150, rowFin 137151, rowFin 137152, rowFin 137153, rowFin 137154, rowFin 137155, rowFin 137156, rowFin 137157]

def part001 : List (Fin 149155) := [rowFin 137158, rowFin 137159, rowFin 137160, rowFin 137161, rowFin 137162, rowFin 137163, rowFin 137164, rowFin 137165, rowFin 137166, rowFin 137167]

def part002 : List (Fin 149155) := [rowFin 137168, rowFin 137169, rowFin 137170, rowFin 137171, rowFin 137172, rowFin 137173, rowFin 137174, rowFin 137175, rowFin 137176, rowFin 137177]

def part003 : List (Fin 149155) := [rowFin 137178, rowFin 137179, rowFin 137180, rowFin 137181, rowFin 137182, rowFin 137183, rowFin 137184, rowFin 137185, rowFin 137186, rowFin 137187]

def part004 : List (Fin 149155) := [rowFin 137188, rowFin 137189, rowFin 137190, rowFin 137191, rowFin 137192, rowFin 137193, rowFin 137194, rowFin 137195, rowFin 137196, rowFin 137197]

def part005 : List (Fin 149155) := [rowFin 137198, rowFin 137199, rowFin 137200, rowFin 137201, rowFin 137202, rowFin 137203, rowFin 137204, rowFin 137205, rowFin 137206, rowFin 137207]

def part006 : List (Fin 149155) := [rowFin 137208, rowFin 137209, rowFin 137210, rowFin 137211, rowFin 137212, rowFin 137213, rowFin 137214, rowFin 137215, rowFin 137216, rowFin 137217]

def part007 : List (Fin 149155) := [rowFin 137218, rowFin 137219, rowFin 137220, rowFin 137221, rowFin 137222, rowFin 137223, rowFin 137224, rowFin 137225, rowFin 137226, rowFin 137227]

def part008 : List (Fin 149155) := [rowFin 137228, rowFin 137229, rowFin 137230, rowFin 137231, rowFin 137232, rowFin 137233, rowFin 137234, rowFin 137235, rowFin 137236, rowFin 137237]

def part009 : List (Fin 149155) := [rowFin 137238, rowFin 137239, rowFin 137240, rowFin 137241, rowFin 137242, rowFin 137243, rowFin 137244, rowFin 137245, rowFin 137246, rowFin 137247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137148.done (And.intro Row137149.done (And.intro Row137150.done (And.intro Row137151.done (And.intro Row137152.done (And.intro Row137153.done (And.intro Row137154.done (And.intro Row137155.done (And.intro Row137156.done (Row137157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137158.done (And.intro Row137159.done (And.intro Row137160.done (And.intro Row137161.done (And.intro Row137162.done (And.intro Row137163.done (And.intro Row137164.done (And.intro Row137165.done (And.intro Row137166.done (Row137167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137168.done (And.intro Row137169.done (And.intro Row137170.done (And.intro Row137171.done (And.intro Row137172.done (And.intro Row137173.done (And.intro Row137174.done (And.intro Row137175.done (And.intro Row137176.done (Row137177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137178.done (And.intro Row137179.done (And.intro Row137180.done (And.intro Row137181.done (And.intro Row137182.done (And.intro Row137183.done (And.intro Row137184.done (And.intro Row137185.done (And.intro Row137186.done (Row137187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137188.done (And.intro Row137189.done (And.intro Row137190.done (And.intro Row137191.done (And.intro Row137192.done (And.intro Row137193.done (And.intro Row137194.done (And.intro Row137195.done (And.intro Row137196.done (Row137197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137198.done (And.intro Row137199.done (And.intro Row137200.done (And.intro Row137201.done (And.intro Row137202.done (And.intro Row137203.done (And.intro Row137204.done (And.intro Row137205.done (And.intro Row137206.done (Row137207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137208.done (And.intro Row137209.done (And.intro Row137210.done (And.intro Row137211.done (And.intro Row137212.done (And.intro Row137213.done (And.intro Row137214.done (And.intro Row137215.done (And.intro Row137216.done (Row137217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137218.done (And.intro Row137219.done (And.intro Row137220.done (And.intro Row137221.done (And.intro Row137222.done (And.intro Row137223.done (And.intro Row137224.done (And.intro Row137225.done (And.intro Row137226.done (Row137227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137228.done (And.intro Row137229.done (And.intro Row137230.done (And.intro Row137231.done (And.intro Row137232.done (And.intro Row137233.done (And.intro Row137234.done (And.intro Row137235.done (And.intro Row137236.done (Row137237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137238.done (And.intro Row137239.done (And.intro Row137240.done (And.intro Row137241.done (And.intro Row137242.done (And.intro Row137243.done (And.intro Row137244.done (And.intro Row137245.done (And.intro Row137246.done (Row137247.done)))))))))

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
end Elkies28.ScalarShards.G036
