import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q037
import roots.K28Q038
import roots.K28Q039

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G055
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem162 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C162.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem163 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C163.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem164 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C164.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem165 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C165.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row139048
local instance : Fact (Nat.Prime 383153) := ⟨Elkies28.K28Q037.datum262.prime⟩
noncomputable def split : SplitData 383153 where
  t0 := Elkies28.K28Q037.datum262.translatedRoot
  t1 := Elkies28.K28Q037.datum263.translatedRoot
  t2 := Elkies28.K28Q037.datum264.translatedRoot
  exponent := Elkies28.K28Q037.datum262.exponent
  root0 := Elkies28.K28Q037.datum262.root
  root1 := Elkies28.K28Q037.datum263.root
  root2 := Elkies28.K28Q037.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32479, by decide⟩ ⟨32480, by decide⟩ ⟨32481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139048) = [(32479, 2), (32480, 2), (32481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum262 (mem162 Elkies28.K28Q037.datum262 hm0) ⟨32479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum263 (mem162 Elkies28.K28Q037.datum263 hm1) ⟨32480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum264 (mem162 Elkies28.K28Q037.datum264 hm2) ⟨32481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139048

namespace Row139049
local instance : Fact (Nat.Prime 383179) := ⟨Elkies28.K28Q037.datum265.prime⟩
noncomputable def split : SplitData 383179 where
  t0 := Elkies28.K28Q037.datum265.translatedRoot
  t1 := Elkies28.K28Q037.datum266.translatedRoot
  t2 := Elkies28.K28Q037.datum267.translatedRoot
  exponent := Elkies28.K28Q037.datum265.exponent
  root0 := Elkies28.K28Q037.datum265.root
  root1 := Elkies28.K28Q037.datum266.root
  root2 := Elkies28.K28Q037.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32482, by decide⟩ ⟨32483, by decide⟩ ⟨32484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139049) = [(32482, 2), (32483, 2), (32484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum265 (mem162 Elkies28.K28Q037.datum265 hm0) ⟨32482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum266 (mem162 Elkies28.K28Q037.datum266 hm1) ⟨32483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum267 (mem162 Elkies28.K28Q037.datum267 hm2) ⟨32484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139049

namespace Row139050
local instance : Fact (Nat.Prime 383267) := ⟨Elkies28.K28Q037.datum269.prime⟩
noncomputable def split : SplitData 383267 where
  t0 := Elkies28.K28Q037.datum269.translatedRoot
  t1 := Elkies28.K28Q037.datum270.translatedRoot
  t2 := Elkies28.K28Q037.datum271.translatedRoot
  exponent := Elkies28.K28Q037.datum269.exponent
  root0 := Elkies28.K28Q037.datum269.root
  root1 := Elkies28.K28Q037.datum270.root
  root2 := Elkies28.K28Q037.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32486, by decide⟩ ⟨32487, by decide⟩ ⟨32488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139050) = [(32486, 2), (32487, 2), (32488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum269 (mem162 Elkies28.K28Q037.datum269 hm0) ⟨32486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum270 (mem162 Elkies28.K28Q037.datum270 hm1) ⟨32487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum271 (mem162 Elkies28.K28Q037.datum271 hm2) ⟨32488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139050

namespace Row139051
local instance : Fact (Nat.Prime 383303) := ⟨Elkies28.K28Q037.datum274.prime⟩
noncomputable def split : SplitData 383303 where
  t0 := Elkies28.K28Q037.datum274.translatedRoot
  t1 := Elkies28.K28Q037.datum275.translatedRoot
  t2 := Elkies28.K28Q037.datum276.translatedRoot
  exponent := Elkies28.K28Q037.datum274.exponent
  root0 := Elkies28.K28Q037.datum274.root
  root1 := Elkies28.K28Q037.datum275.root
  root2 := Elkies28.K28Q037.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32491, by decide⟩ ⟨32492, by decide⟩ ⟨32493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139051) = [(32491, 2), (32492, 2), (32493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum274 (mem162 Elkies28.K28Q037.datum274 hm0) ⟨32491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum275 (mem162 Elkies28.K28Q037.datum275 hm1) ⟨32492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum276 (mem162 Elkies28.K28Q037.datum276 hm2) ⟨32493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139051

namespace Row139052
local instance : Fact (Nat.Prime 383347) := ⟨Elkies28.K28Q037.datum277.prime⟩
noncomputable def split : SplitData 383347 where
  t0 := Elkies28.K28Q037.datum277.translatedRoot
  t1 := Elkies28.K28Q037.datum278.translatedRoot
  t2 := Elkies28.K28Q037.datum279.translatedRoot
  exponent := Elkies28.K28Q037.datum277.exponent
  root0 := Elkies28.K28Q037.datum277.root
  root1 := Elkies28.K28Q037.datum278.root
  root2 := Elkies28.K28Q037.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32494, by decide⟩ ⟨32495, by decide⟩ ⟨32496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139052) = [(32494, 2), (32495, 2), (32496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum277 (mem162 Elkies28.K28Q037.datum277 hm0) ⟨32494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum278 (mem162 Elkies28.K28Q037.datum278 hm1) ⟨32495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum279 (mem162 Elkies28.K28Q037.datum279 hm2) ⟨32496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139052

namespace Row139053
local instance : Fact (Nat.Prime 383371) := ⟨Elkies28.K28Q037.datum280.prime⟩
noncomputable def split : SplitData 383371 where
  t0 := Elkies28.K28Q037.datum280.translatedRoot
  t1 := Elkies28.K28Q037.datum281.translatedRoot
  t2 := Elkies28.K28Q037.datum282.translatedRoot
  exponent := Elkies28.K28Q037.datum280.exponent
  root0 := Elkies28.K28Q037.datum280.root
  root1 := Elkies28.K28Q037.datum281.root
  root2 := Elkies28.K28Q037.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32497, by decide⟩ ⟨32498, by decide⟩ ⟨32499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139053) = [(32497, 2), (32498, 2), (32499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum280 (mem162 Elkies28.K28Q037.datum280 hm0) ⟨32497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum281 (mem162 Elkies28.K28Q037.datum281 hm1) ⟨32498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum282 (mem162 Elkies28.K28Q037.datum282 hm2) ⟨32499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139053

namespace Row139054
local instance : Fact (Nat.Prime 383527) := ⟨Elkies28.K28Q037.datum290.prime⟩
noncomputable def split : SplitData 383527 where
  t0 := Elkies28.K28Q037.datum290.translatedRoot
  t1 := Elkies28.K28Q037.datum291.translatedRoot
  t2 := Elkies28.K28Q037.datum292.translatedRoot
  exponent := Elkies28.K28Q037.datum290.exponent
  root0 := Elkies28.K28Q037.datum290.root
  root1 := Elkies28.K28Q037.datum291.root
  root2 := Elkies28.K28Q037.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32507, by decide⟩ ⟨32508, by decide⟩ ⟨32509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139054) = [(32507, 2), (32508, 2), (32509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum290 (mem162 Elkies28.K28Q037.datum290 hm0) ⟨32507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum291 (mem162 Elkies28.K28Q037.datum291 hm1) ⟨32508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum292 (mem162 Elkies28.K28Q037.datum292 hm2) ⟨32509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139054

namespace Row139055
local instance : Fact (Nat.Prime 383573) := ⟨Elkies28.K28Q037.datum294.prime⟩
noncomputable def split : SplitData 383573 where
  t0 := Elkies28.K28Q037.datum294.translatedRoot
  t1 := Elkies28.K28Q037.datum295.translatedRoot
  t2 := Elkies28.K28Q037.datum296.translatedRoot
  exponent := Elkies28.K28Q037.datum294.exponent
  root0 := Elkies28.K28Q037.datum294.root
  root1 := Elkies28.K28Q037.datum295.root
  root2 := Elkies28.K28Q037.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32511, by decide⟩ ⟨32512, by decide⟩ ⟨32513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139055) = [(32511, 2), (32512, 2), (32513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum294 (mem162 Elkies28.K28Q037.datum294 hm0) ⟨32511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum295 (mem162 Elkies28.K28Q037.datum295 hm1) ⟨32512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum296 (mem162 Elkies28.K28Q037.datum296 hm2) ⟨32513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139055

namespace Row139056
local instance : Fact (Nat.Prime 383791) := ⟨Elkies28.K28Q037.datum306.prime⟩
noncomputable def split : SplitData 383791 where
  t0 := Elkies28.K28Q037.datum306.translatedRoot
  t1 := Elkies28.K28Q037.datum307.translatedRoot
  t2 := Elkies28.K28Q037.datum308.translatedRoot
  exponent := Elkies28.K28Q037.datum306.exponent
  root0 := Elkies28.K28Q037.datum306.root
  root1 := Elkies28.K28Q037.datum307.root
  root2 := Elkies28.K28Q037.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32523, by decide⟩ ⟨32524, by decide⟩ ⟨32525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139056) = [(32523, 2), (32524, 2), (32525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum306 (mem162 Elkies28.K28Q037.datum306 hm0) ⟨32523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum307 (mem162 Elkies28.K28Q037.datum307 hm1) ⟨32524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum308 (mem162 Elkies28.K28Q037.datum308 hm2) ⟨32525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139056

namespace Row139057
local instance : Fact (Nat.Prime 383917) := ⟨Elkies28.K28Q037.datum313.prime⟩
noncomputable def split : SplitData 383917 where
  t0 := Elkies28.K28Q037.datum313.translatedRoot
  t1 := Elkies28.K28Q037.datum314.translatedRoot
  t2 := Elkies28.K28Q037.datum315.translatedRoot
  exponent := Elkies28.K28Q037.datum313.exponent
  root0 := Elkies28.K28Q037.datum313.root
  root1 := Elkies28.K28Q037.datum314.root
  root2 := Elkies28.K28Q037.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32530, by decide⟩ ⟨32531, by decide⟩ ⟨32532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139057) = [(32530, 2), (32531, 2), (32532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum313 (mem162 Elkies28.K28Q037.datum313 hm0) ⟨32530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum314 (mem162 Elkies28.K28Q037.datum314 hm1) ⟨32531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum315 (mem162 Elkies28.K28Q037.datum315 hm2) ⟨32532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139057

namespace Row139058
local instance : Fact (Nat.Prime 384079) := ⟨Elkies28.K28Q037.datum326.prime⟩
noncomputable def split : SplitData 384079 where
  t0 := Elkies28.K28Q037.datum326.translatedRoot
  t1 := Elkies28.K28Q037.datum327.translatedRoot
  t2 := Elkies28.K28Q037.datum328.translatedRoot
  exponent := Elkies28.K28Q037.datum326.exponent
  root0 := Elkies28.K28Q037.datum326.root
  root1 := Elkies28.K28Q037.datum327.root
  root2 := Elkies28.K28Q037.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32543, by decide⟩ ⟨32544, by decide⟩ ⟨32545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139058) = [(32543, 2), (32544, 2), (32545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum326 (mem162 Elkies28.K28Q037.datum326 hm0) ⟨32543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum327 (mem162 Elkies28.K28Q037.datum327 hm1) ⟨32544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum328 (mem162 Elkies28.K28Q037.datum328 hm2) ⟨32545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139058

namespace Row139059
local instance : Fact (Nat.Prime 384089) := ⟨Elkies28.K28Q037.datum329.prime⟩
noncomputable def split : SplitData 384089 where
  t0 := Elkies28.K28Q037.datum329.translatedRoot
  t1 := Elkies28.K28Q037.datum330.translatedRoot
  t2 := Elkies28.K28Q037.datum331.translatedRoot
  exponent := Elkies28.K28Q037.datum329.exponent
  root0 := Elkies28.K28Q037.datum329.root
  root1 := Elkies28.K28Q037.datum330.root
  root2 := Elkies28.K28Q037.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32546, by decide⟩ ⟨32547, by decide⟩ ⟨32548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139059) = [(32546, 2), (32547, 2), (32548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum329 (mem162 Elkies28.K28Q037.datum329 hm0) ⟨32546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum330 (mem162 Elkies28.K28Q037.datum330 hm1) ⟨32547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum331 (mem162 Elkies28.K28Q037.datum331 hm2) ⟨32548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139059

namespace Row139060
local instance : Fact (Nat.Prime 384133) := ⟨Elkies28.K28Q037.datum332.prime⟩
noncomputable def split : SplitData 384133 where
  t0 := Elkies28.K28Q037.datum332.translatedRoot
  t1 := Elkies28.K28Q037.datum333.translatedRoot
  t2 := Elkies28.K28Q037.datum334.translatedRoot
  exponent := Elkies28.K28Q037.datum332.exponent
  root0 := Elkies28.K28Q037.datum332.root
  root1 := Elkies28.K28Q037.datum333.root
  root2 := Elkies28.K28Q037.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32549, by decide⟩ ⟨32550, by decide⟩ ⟨32551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139060) = [(32549, 2), (32550, 2), (32551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum332 (mem162 Elkies28.K28Q037.datum332 hm0) ⟨32549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum333 (mem162 Elkies28.K28Q037.datum333 hm1) ⟨32550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum334 (mem162 Elkies28.K28Q037.datum334 hm2) ⟨32551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139060

namespace Row139061
local instance : Fact (Nat.Prime 384143) := ⟨Elkies28.K28Q037.datum335.prime⟩
noncomputable def split : SplitData 384143 where
  t0 := Elkies28.K28Q037.datum335.translatedRoot
  t1 := Elkies28.K28Q037.datum336.translatedRoot
  t2 := Elkies28.K28Q037.datum337.translatedRoot
  exponent := Elkies28.K28Q037.datum335.exponent
  root0 := Elkies28.K28Q037.datum335.root
  root1 := Elkies28.K28Q037.datum336.root
  root2 := Elkies28.K28Q037.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32552, by decide⟩ ⟨32553, by decide⟩ ⟨32554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139061) = [(32552, 2), (32553, 2), (32554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum335 (mem162 Elkies28.K28Q037.datum335 hm0) ⟨32552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum336 (mem162 Elkies28.K28Q037.datum336 hm1) ⟨32553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum337 (mem162 Elkies28.K28Q037.datum337 hm2) ⟨32554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139061

namespace Row139062
local instance : Fact (Nat.Prime 384187) := ⟨Elkies28.K28Q037.datum341.prime⟩
noncomputable def split : SplitData 384187 where
  t0 := Elkies28.K28Q037.datum341.translatedRoot
  t1 := Elkies28.K28Q037.datum342.translatedRoot
  t2 := Elkies28.K28Q037.datum343.translatedRoot
  exponent := Elkies28.K28Q037.datum341.exponent
  root0 := Elkies28.K28Q037.datum341.root
  root1 := Elkies28.K28Q037.datum342.root
  root2 := Elkies28.K28Q037.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32558, by decide⟩ ⟨32559, by decide⟩ ⟨32560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139062) = [(32558, 2), (32559, 2), (32560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum341 (mem162 Elkies28.K28Q037.datum341 hm0) ⟨32558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum342 (mem162 Elkies28.K28Q037.datum342 hm1) ⟨32559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum343 (mem162 Elkies28.K28Q037.datum343 hm2) ⟨32560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139062

namespace Row139063
local instance : Fact (Nat.Prime 384203) := ⟨Elkies28.K28Q037.datum344.prime⟩
noncomputable def split : SplitData 384203 where
  t0 := Elkies28.K28Q037.datum344.translatedRoot
  t1 := Elkies28.K28Q037.datum345.translatedRoot
  t2 := Elkies28.K28Q037.datum346.translatedRoot
  exponent := Elkies28.K28Q037.datum344.exponent
  root0 := Elkies28.K28Q037.datum344.root
  root1 := Elkies28.K28Q037.datum345.root
  root2 := Elkies28.K28Q037.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32561, by decide⟩ ⟨32562, by decide⟩ ⟨32563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139063) = [(32561, 2), (32562, 2), (32563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum344 (mem162 Elkies28.K28Q037.datum344 hm0) ⟨32561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum345 (mem162 Elkies28.K28Q037.datum345 hm1) ⟨32562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum346 (mem162 Elkies28.K28Q037.datum346 hm2) ⟨32563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139063

namespace Row139064
local instance : Fact (Nat.Prime 384289) := ⟨Elkies28.K28Q037.datum353.prime⟩
noncomputable def split : SplitData 384289 where
  t0 := Elkies28.K28Q037.datum353.translatedRoot
  t1 := Elkies28.K28Q037.datum354.translatedRoot
  t2 := Elkies28.K28Q037.datum355.translatedRoot
  exponent := Elkies28.K28Q037.datum353.exponent
  root0 := Elkies28.K28Q037.datum353.root
  root1 := Elkies28.K28Q037.datum354.root
  root2 := Elkies28.K28Q037.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32570, by decide⟩ ⟨32571, by decide⟩ ⟨32572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139064) = [(32570, 2), (32571, 2), (32572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum353 (mem162 Elkies28.K28Q037.datum353 hm0) ⟨32570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum354 (mem162 Elkies28.K28Q037.datum354 hm1) ⟨32571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum355 (mem162 Elkies28.K28Q037.datum355 hm2) ⟨32572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139064

namespace Row139065
local instance : Fact (Nat.Prime 384383) := ⟨Elkies28.K28Q037.datum363.prime⟩
noncomputable def split : SplitData 384383 where
  t0 := Elkies28.K28Q037.datum363.translatedRoot
  t1 := Elkies28.K28Q037.datum364.translatedRoot
  t2 := Elkies28.K28Q037.datum365.translatedRoot
  exponent := Elkies28.K28Q037.datum363.exponent
  root0 := Elkies28.K28Q037.datum363.root
  root1 := Elkies28.K28Q037.datum364.root
  root2 := Elkies28.K28Q037.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32580, by decide⟩ ⟨32581, by decide⟩ ⟨32582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139065) = [(32580, 2), (32581, 2), (32582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum363 (mem162 Elkies28.K28Q037.datum363 hm0) ⟨32580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum364 (mem162 Elkies28.K28Q037.datum364 hm1) ⟨32581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum365 (mem162 Elkies28.K28Q037.datum365 hm2) ⟨32582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139065

namespace Row139066
local instance : Fact (Nat.Prime 384547) := ⟨Elkies28.K28Q037.datum374.prime⟩
noncomputable def split : SplitData 384547 where
  t0 := Elkies28.K28Q037.datum374.translatedRoot
  t1 := Elkies28.K28Q037.datum375.translatedRoot
  t2 := Elkies28.K28Q037.datum376.translatedRoot
  exponent := Elkies28.K28Q037.datum374.exponent
  root0 := Elkies28.K28Q037.datum374.root
  root1 := Elkies28.K28Q037.datum375.root
  root2 := Elkies28.K28Q037.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32591, by decide⟩ ⟨32592, by decide⟩ ⟨32593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139066) = [(32591, 2), (32592, 2), (32593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum374 (mem162 Elkies28.K28Q037.datum374 hm0) ⟨32591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum375 (mem162 Elkies28.K28Q037.datum375 hm1) ⟨32592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum376 (mem162 Elkies28.K28Q037.datum376 hm2) ⟨32593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139066

namespace Row139067
local instance : Fact (Nat.Prime 384673) := ⟨Elkies28.K28Q037.datum381.prime⟩
noncomputable def split : SplitData 384673 where
  t0 := Elkies28.K28Q037.datum381.translatedRoot
  t1 := Elkies28.K28Q037.datum382.translatedRoot
  t2 := Elkies28.K28Q037.datum383.translatedRoot
  exponent := Elkies28.K28Q037.datum381.exponent
  root0 := Elkies28.K28Q037.datum381.root
  root1 := Elkies28.K28Q037.datum382.root
  root2 := Elkies28.K28Q037.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32598, by decide⟩ ⟨32599, by decide⟩ ⟨32600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139067) = [(32598, 2), (32599, 2), (32600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum381 (mem162 Elkies28.K28Q037.datum381 hm0) ⟨32598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum382 (mem162 Elkies28.K28Q037.datum382 hm1) ⟨32599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum383 (mem163 Elkies28.K28Q037.datum383 hm2) ⟨32600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139067

namespace Row139068
local instance : Fact (Nat.Prime 384701) := ⟨Elkies28.K28Q037.datum385.prime⟩
noncomputable def split : SplitData 384701 where
  t0 := Elkies28.K28Q037.datum385.translatedRoot
  t1 := Elkies28.K28Q037.datum386.translatedRoot
  t2 := Elkies28.K28Q037.datum387.translatedRoot
  exponent := Elkies28.K28Q037.datum385.exponent
  root0 := Elkies28.K28Q037.datum385.root
  root1 := Elkies28.K28Q037.datum386.root
  root2 := Elkies28.K28Q037.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32602, by decide⟩ ⟨32603, by decide⟩ ⟨32604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139068) = [(32602, 2), (32603, 2), (32604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum385 (mem163 Elkies28.K28Q037.datum385 hm0) ⟨32602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum386 (mem163 Elkies28.K28Q037.datum386 hm1) ⟨32603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum387 (mem163 Elkies28.K28Q037.datum387 hm2) ⟨32604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139068

namespace Row139069
local instance : Fact (Nat.Prime 384913) := ⟨Elkies28.K28Q037.datum398.prime⟩
noncomputable def split : SplitData 384913 where
  t0 := Elkies28.K28Q037.datum398.translatedRoot
  t1 := Elkies28.K28Q037.datum399.translatedRoot
  t2 := Elkies28.K28Q038.datum000.translatedRoot
  exponent := Elkies28.K28Q037.datum398.exponent
  root0 := Elkies28.K28Q037.datum398.root
  root1 := Elkies28.K28Q037.datum399.root
  root2 := Elkies28.K28Q038.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32615, by decide⟩ ⟨32616, by decide⟩ ⟨32617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139069) = [(32615, 2), (32616, 2), (32617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum398 (mem163 Elkies28.K28Q037.datum398 hm0) ⟨32615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum399 (mem163 Elkies28.K28Q037.datum399 hm1) ⟨32616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum000 (mem163 Elkies28.K28Q038.datum000 hm2) ⟨32617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139069

namespace Row139070
local instance : Fact (Nat.Prime 385039) := ⟨Elkies28.K28Q038.datum003.prime⟩
noncomputable def split : SplitData 385039 where
  t0 := Elkies28.K28Q038.datum003.translatedRoot
  t1 := Elkies28.K28Q038.datum004.translatedRoot
  t2 := Elkies28.K28Q038.datum005.translatedRoot
  exponent := Elkies28.K28Q038.datum003.exponent
  root0 := Elkies28.K28Q038.datum003.root
  root1 := Elkies28.K28Q038.datum004.root
  root2 := Elkies28.K28Q038.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32620, by decide⟩ ⟨32621, by decide⟩ ⟨32622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139070) = [(32620, 2), (32621, 2), (32622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum003 (mem163 Elkies28.K28Q038.datum003 hm0) ⟨32620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum004 (mem163 Elkies28.K28Q038.datum004 hm1) ⟨32621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum005 (mem163 Elkies28.K28Q038.datum005 hm2) ⟨32622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139070

namespace Row139071
local instance : Fact (Nat.Prime 385069) := ⟨Elkies28.K28Q038.datum007.prime⟩
noncomputable def split : SplitData 385069 where
  t0 := Elkies28.K28Q038.datum007.translatedRoot
  t1 := Elkies28.K28Q038.datum008.translatedRoot
  t2 := Elkies28.K28Q038.datum009.translatedRoot
  exponent := Elkies28.K28Q038.datum007.exponent
  root0 := Elkies28.K28Q038.datum007.root
  root1 := Elkies28.K28Q038.datum008.root
  root2 := Elkies28.K28Q038.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32624, by decide⟩ ⟨32625, by decide⟩ ⟨32626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139071) = [(32624, 2), (32625, 2), (32626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum007 (mem163 Elkies28.K28Q038.datum007 hm0) ⟨32624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum008 (mem163 Elkies28.K28Q038.datum008 hm1) ⟨32625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum009 (mem163 Elkies28.K28Q038.datum009 hm2) ⟨32626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139071

namespace Row139072
local instance : Fact (Nat.Prime 385079) := ⟨Elkies28.K28Q038.datum010.prime⟩
noncomputable def split : SplitData 385079 where
  t0 := Elkies28.K28Q038.datum010.translatedRoot
  t1 := Elkies28.K28Q038.datum011.translatedRoot
  t2 := Elkies28.K28Q038.datum012.translatedRoot
  exponent := Elkies28.K28Q038.datum010.exponent
  root0 := Elkies28.K28Q038.datum010.root
  root1 := Elkies28.K28Q038.datum011.root
  root2 := Elkies28.K28Q038.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32627, by decide⟩ ⟨32628, by decide⟩ ⟨32629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139072) = [(32627, 2), (32628, 2), (32629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum010 (mem163 Elkies28.K28Q038.datum010 hm0) ⟨32627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum011 (mem163 Elkies28.K28Q038.datum011 hm1) ⟨32628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum012 (mem163 Elkies28.K28Q038.datum012 hm2) ⟨32629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139072

namespace Row139073
local instance : Fact (Nat.Prime 385153) := ⟨Elkies28.K28Q038.datum016.prime⟩
noncomputable def split : SplitData 385153 where
  t0 := Elkies28.K28Q038.datum016.translatedRoot
  t1 := Elkies28.K28Q038.datum017.translatedRoot
  t2 := Elkies28.K28Q038.datum018.translatedRoot
  exponent := Elkies28.K28Q038.datum016.exponent
  root0 := Elkies28.K28Q038.datum016.root
  root1 := Elkies28.K28Q038.datum017.root
  root2 := Elkies28.K28Q038.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32633, by decide⟩ ⟨32634, by decide⟩ ⟨32635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139073) = [(32633, 2), (32634, 2), (32635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum016 (mem163 Elkies28.K28Q038.datum016 hm0) ⟨32633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum017 (mem163 Elkies28.K28Q038.datum017 hm1) ⟨32634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum018 (mem163 Elkies28.K28Q038.datum018 hm2) ⟨32635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139073

namespace Row139074
local instance : Fact (Nat.Prime 385159) := ⟨Elkies28.K28Q038.datum019.prime⟩
noncomputable def split : SplitData 385159 where
  t0 := Elkies28.K28Q038.datum019.translatedRoot
  t1 := Elkies28.K28Q038.datum020.translatedRoot
  t2 := Elkies28.K28Q038.datum021.translatedRoot
  exponent := Elkies28.K28Q038.datum019.exponent
  root0 := Elkies28.K28Q038.datum019.root
  root1 := Elkies28.K28Q038.datum020.root
  root2 := Elkies28.K28Q038.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32636, by decide⟩ ⟨32637, by decide⟩ ⟨32638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139074) = [(32636, 2), (32637, 2), (32638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum019 (mem163 Elkies28.K28Q038.datum019 hm0) ⟨32636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum020 (mem163 Elkies28.K28Q038.datum020 hm1) ⟨32637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum021 (mem163 Elkies28.K28Q038.datum021 hm2) ⟨32638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139074

namespace Row139075
local instance : Fact (Nat.Prime 385279) := ⟨Elkies28.K28Q038.datum025.prime⟩
noncomputable def split : SplitData 385279 where
  t0 := Elkies28.K28Q038.datum025.translatedRoot
  t1 := Elkies28.K28Q038.datum026.translatedRoot
  t2 := Elkies28.K28Q038.datum027.translatedRoot
  exponent := Elkies28.K28Q038.datum025.exponent
  root0 := Elkies28.K28Q038.datum025.root
  root1 := Elkies28.K28Q038.datum026.root
  root2 := Elkies28.K28Q038.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32642, by decide⟩ ⟨32643, by decide⟩ ⟨32644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139075) = [(32642, 2), (32643, 2), (32644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum025 (mem163 Elkies28.K28Q038.datum025 hm0) ⟨32642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum026 (mem163 Elkies28.K28Q038.datum026 hm1) ⟨32643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum027 (mem163 Elkies28.K28Q038.datum027 hm2) ⟨32644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139075

namespace Row139076
local instance : Fact (Nat.Prime 385433) := ⟨Elkies28.K28Q038.datum035.prime⟩
noncomputable def split : SplitData 385433 where
  t0 := Elkies28.K28Q038.datum035.translatedRoot
  t1 := Elkies28.K28Q038.datum036.translatedRoot
  t2 := Elkies28.K28Q038.datum037.translatedRoot
  exponent := Elkies28.K28Q038.datum035.exponent
  root0 := Elkies28.K28Q038.datum035.root
  root1 := Elkies28.K28Q038.datum036.root
  root2 := Elkies28.K28Q038.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32652, by decide⟩ ⟨32653, by decide⟩ ⟨32654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139076) = [(32652, 2), (32653, 2), (32654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum035 (mem163 Elkies28.K28Q038.datum035 hm0) ⟨32652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum036 (mem163 Elkies28.K28Q038.datum036 hm1) ⟨32653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum037 (mem163 Elkies28.K28Q038.datum037 hm2) ⟨32654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139076

namespace Row139077
local instance : Fact (Nat.Prime 385621) := ⟨Elkies28.K28Q038.datum046.prime⟩
noncomputable def split : SplitData 385621 where
  t0 := Elkies28.K28Q038.datum046.translatedRoot
  t1 := Elkies28.K28Q038.datum047.translatedRoot
  t2 := Elkies28.K28Q038.datum048.translatedRoot
  exponent := Elkies28.K28Q038.datum046.exponent
  root0 := Elkies28.K28Q038.datum046.root
  root1 := Elkies28.K28Q038.datum047.root
  root2 := Elkies28.K28Q038.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32663, by decide⟩ ⟨32664, by decide⟩ ⟨32665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139077) = [(32663, 2), (32664, 2), (32665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum046 (mem163 Elkies28.K28Q038.datum046 hm0) ⟨32663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum047 (mem163 Elkies28.K28Q038.datum047 hm1) ⟨32664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum048 (mem163 Elkies28.K28Q038.datum048 hm2) ⟨32665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139077

namespace Row139078
local instance : Fact (Nat.Prime 385657) := ⟨Elkies28.K28Q038.datum050.prime⟩
noncomputable def split : SplitData 385657 where
  t0 := Elkies28.K28Q038.datum050.translatedRoot
  t1 := Elkies28.K28Q038.datum051.translatedRoot
  t2 := Elkies28.K28Q038.datum052.translatedRoot
  exponent := Elkies28.K28Q038.datum050.exponent
  root0 := Elkies28.K28Q038.datum050.root
  root1 := Elkies28.K28Q038.datum051.root
  root2 := Elkies28.K28Q038.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32667, by decide⟩ ⟨32668, by decide⟩ ⟨32669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139078) = [(32667, 2), (32668, 2), (32669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum050 (mem163 Elkies28.K28Q038.datum050 hm0) ⟨32667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum051 (mem163 Elkies28.K28Q038.datum051 hm1) ⟨32668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum052 (mem163 Elkies28.K28Q038.datum052 hm2) ⟨32669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139078

namespace Row139079
local instance : Fact (Nat.Prime 385661) := ⟨Elkies28.K28Q038.datum053.prime⟩
noncomputable def split : SplitData 385661 where
  t0 := Elkies28.K28Q038.datum053.translatedRoot
  t1 := Elkies28.K28Q038.datum054.translatedRoot
  t2 := Elkies28.K28Q038.datum055.translatedRoot
  exponent := Elkies28.K28Q038.datum053.exponent
  root0 := Elkies28.K28Q038.datum053.root
  root1 := Elkies28.K28Q038.datum054.root
  root2 := Elkies28.K28Q038.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32670, by decide⟩ ⟨32671, by decide⟩ ⟨32672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139079) = [(32670, 2), (32671, 2), (32672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum053 (mem163 Elkies28.K28Q038.datum053 hm0) ⟨32670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum054 (mem163 Elkies28.K28Q038.datum054 hm1) ⟨32671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum055 (mem163 Elkies28.K28Q038.datum055 hm2) ⟨32672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139079

namespace Row139080
local instance : Fact (Nat.Prime 385837) := ⟨Elkies28.K28Q038.datum064.prime⟩
noncomputable def split : SplitData 385837 where
  t0 := Elkies28.K28Q038.datum064.translatedRoot
  t1 := Elkies28.K28Q038.datum065.translatedRoot
  t2 := Elkies28.K28Q038.datum066.translatedRoot
  exponent := Elkies28.K28Q038.datum064.exponent
  root0 := Elkies28.K28Q038.datum064.root
  root1 := Elkies28.K28Q038.datum065.root
  root2 := Elkies28.K28Q038.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32681, by decide⟩ ⟨32682, by decide⟩ ⟨32683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139080) = [(32681, 2), (32682, 2), (32683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum064 (mem163 Elkies28.K28Q038.datum064 hm0) ⟨32681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum065 (mem163 Elkies28.K28Q038.datum065 hm1) ⟨32682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum066 (mem163 Elkies28.K28Q038.datum066 hm2) ⟨32683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139080

namespace Row139081
local instance : Fact (Nat.Prime 385859) := ⟨Elkies28.K28Q038.datum068.prime⟩
noncomputable def split : SplitData 385859 where
  t0 := Elkies28.K28Q038.datum068.translatedRoot
  t1 := Elkies28.K28Q038.datum069.translatedRoot
  t2 := Elkies28.K28Q038.datum070.translatedRoot
  exponent := Elkies28.K28Q038.datum068.exponent
  root0 := Elkies28.K28Q038.datum068.root
  root1 := Elkies28.K28Q038.datum069.root
  root2 := Elkies28.K28Q038.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32685, by decide⟩ ⟨32686, by decide⟩ ⟨32687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139081) = [(32685, 2), (32686, 2), (32687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum068 (mem163 Elkies28.K28Q038.datum068 hm0) ⟨32685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum069 (mem163 Elkies28.K28Q038.datum069 hm1) ⟨32686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum070 (mem163 Elkies28.K28Q038.datum070 hm2) ⟨32687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139081

namespace Row139082
local instance : Fact (Nat.Prime 385991) := ⟨Elkies28.K28Q038.datum076.prime⟩
noncomputable def split : SplitData 385991 where
  t0 := Elkies28.K28Q038.datum076.translatedRoot
  t1 := Elkies28.K28Q038.datum077.translatedRoot
  t2 := Elkies28.K28Q038.datum078.translatedRoot
  exponent := Elkies28.K28Q038.datum076.exponent
  root0 := Elkies28.K28Q038.datum076.root
  root1 := Elkies28.K28Q038.datum077.root
  root2 := Elkies28.K28Q038.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32693, by decide⟩ ⟨32694, by decide⟩ ⟨32695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139082) = [(32693, 2), (32694, 2), (32695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum076 (mem163 Elkies28.K28Q038.datum076 hm0) ⟨32693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum077 (mem163 Elkies28.K28Q038.datum077 hm1) ⟨32694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum078 (mem163 Elkies28.K28Q038.datum078 hm2) ⟨32695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139082

namespace Row139083
local instance : Fact (Nat.Prime 386039) := ⟨Elkies28.K28Q038.datum079.prime⟩
noncomputable def split : SplitData 386039 where
  t0 := Elkies28.K28Q038.datum079.translatedRoot
  t1 := Elkies28.K28Q038.datum080.translatedRoot
  t2 := Elkies28.K28Q038.datum081.translatedRoot
  exponent := Elkies28.K28Q038.datum079.exponent
  root0 := Elkies28.K28Q038.datum079.root
  root1 := Elkies28.K28Q038.datum080.root
  root2 := Elkies28.K28Q038.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32696, by decide⟩ ⟨32697, by decide⟩ ⟨32698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139083) = [(32696, 2), (32697, 2), (32698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum079 (mem163 Elkies28.K28Q038.datum079 hm0) ⟨32696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum080 (mem163 Elkies28.K28Q038.datum080 hm1) ⟨32697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum081 (mem163 Elkies28.K28Q038.datum081 hm2) ⟨32698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139083

namespace Row139084
local instance : Fact (Nat.Prime 386041) := ⟨Elkies28.K28Q038.datum082.prime⟩
noncomputable def split : SplitData 386041 where
  t0 := Elkies28.K28Q038.datum082.translatedRoot
  t1 := Elkies28.K28Q038.datum083.translatedRoot
  t2 := Elkies28.K28Q038.datum084.translatedRoot
  exponent := Elkies28.K28Q038.datum082.exponent
  root0 := Elkies28.K28Q038.datum082.root
  root1 := Elkies28.K28Q038.datum083.root
  root2 := Elkies28.K28Q038.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32699, by decide⟩ ⟨32700, by decide⟩ ⟨32701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139084) = [(32699, 2), (32700, 2), (32701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum082 (mem163 Elkies28.K28Q038.datum082 hm0) ⟨32699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum083 (mem163 Elkies28.K28Q038.datum083 hm1) ⟨32700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum084 (mem163 Elkies28.K28Q038.datum084 hm2) ⟨32701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139084

namespace Row139085
local instance : Fact (Nat.Prime 386119) := ⟨Elkies28.K28Q038.datum089.prime⟩
noncomputable def split : SplitData 386119 where
  t0 := Elkies28.K28Q038.datum089.translatedRoot
  t1 := Elkies28.K28Q038.datum090.translatedRoot
  t2 := Elkies28.K28Q038.datum091.translatedRoot
  exponent := Elkies28.K28Q038.datum089.exponent
  root0 := Elkies28.K28Q038.datum089.root
  root1 := Elkies28.K28Q038.datum090.root
  root2 := Elkies28.K28Q038.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32706, by decide⟩ ⟨32707, by decide⟩ ⟨32708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139085) = [(32706, 2), (32707, 2), (32708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum089 (mem163 Elkies28.K28Q038.datum089 hm0) ⟨32706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum090 (mem163 Elkies28.K28Q038.datum090 hm1) ⟨32707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum091 (mem163 Elkies28.K28Q038.datum091 hm2) ⟨32708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139085

namespace Row139086
local instance : Fact (Nat.Prime 386237) := ⟨Elkies28.K28Q038.datum097.prime⟩
noncomputable def split : SplitData 386237 where
  t0 := Elkies28.K28Q038.datum097.translatedRoot
  t1 := Elkies28.K28Q038.datum098.translatedRoot
  t2 := Elkies28.K28Q038.datum099.translatedRoot
  exponent := Elkies28.K28Q038.datum097.exponent
  root0 := Elkies28.K28Q038.datum097.root
  root1 := Elkies28.K28Q038.datum098.root
  root2 := Elkies28.K28Q038.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32714, by decide⟩ ⟨32715, by decide⟩ ⟨32716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139086) = [(32714, 2), (32715, 2), (32716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum097 (mem163 Elkies28.K28Q038.datum097 hm0) ⟨32714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum098 (mem163 Elkies28.K28Q038.datum098 hm1) ⟨32715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum099 (mem163 Elkies28.K28Q038.datum099 hm2) ⟨32716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139086

namespace Row139087
local instance : Fact (Nat.Prime 386299) := ⟨Elkies28.K28Q038.datum103.prime⟩
noncomputable def split : SplitData 386299 where
  t0 := Elkies28.K28Q038.datum103.translatedRoot
  t1 := Elkies28.K28Q038.datum104.translatedRoot
  t2 := Elkies28.K28Q038.datum105.translatedRoot
  exponent := Elkies28.K28Q038.datum103.exponent
  root0 := Elkies28.K28Q038.datum103.root
  root1 := Elkies28.K28Q038.datum104.root
  root2 := Elkies28.K28Q038.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32720, by decide⟩ ⟨32721, by decide⟩ ⟨32722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139087) = [(32720, 2), (32721, 2), (32722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum103 (mem163 Elkies28.K28Q038.datum103 hm0) ⟨32720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum104 (mem163 Elkies28.K28Q038.datum104 hm1) ⟨32721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum105 (mem163 Elkies28.K28Q038.datum105 hm2) ⟨32722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139087

namespace Row139088
local instance : Fact (Nat.Prime 386333) := ⟨Elkies28.K28Q038.datum106.prime⟩
noncomputable def split : SplitData 386333 where
  t0 := Elkies28.K28Q038.datum106.translatedRoot
  t1 := Elkies28.K28Q038.datum107.translatedRoot
  t2 := Elkies28.K28Q038.datum108.translatedRoot
  exponent := Elkies28.K28Q038.datum106.exponent
  root0 := Elkies28.K28Q038.datum106.root
  root1 := Elkies28.K28Q038.datum107.root
  root2 := Elkies28.K28Q038.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32723, by decide⟩ ⟨32724, by decide⟩ ⟨32725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139088) = [(32723, 2), (32724, 2), (32725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum106 (mem163 Elkies28.K28Q038.datum106 hm0) ⟨32723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum107 (mem163 Elkies28.K28Q038.datum107 hm1) ⟨32724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum108 (mem163 Elkies28.K28Q038.datum108 hm2) ⟨32725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139088

namespace Row139089
local instance : Fact (Nat.Prime 386339) := ⟨Elkies28.K28Q038.datum109.prime⟩
noncomputable def split : SplitData 386339 where
  t0 := Elkies28.K28Q038.datum109.translatedRoot
  t1 := Elkies28.K28Q038.datum110.translatedRoot
  t2 := Elkies28.K28Q038.datum111.translatedRoot
  exponent := Elkies28.K28Q038.datum109.exponent
  root0 := Elkies28.K28Q038.datum109.root
  root1 := Elkies28.K28Q038.datum110.root
  root2 := Elkies28.K28Q038.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32726, by decide⟩ ⟨32727, by decide⟩ ⟨32728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139089) = [(32726, 2), (32727, 2), (32728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum109 (mem163 Elkies28.K28Q038.datum109 hm0) ⟨32726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum110 (mem163 Elkies28.K28Q038.datum110 hm1) ⟨32727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum111 (mem163 Elkies28.K28Q038.datum111 hm2) ⟨32728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139089

namespace Row139090
local instance : Fact (Nat.Prime 386383) := ⟨Elkies28.K28Q038.datum114.prime⟩
noncomputable def split : SplitData 386383 where
  t0 := Elkies28.K28Q038.datum114.translatedRoot
  t1 := Elkies28.K28Q038.datum115.translatedRoot
  t2 := Elkies28.K28Q038.datum116.translatedRoot
  exponent := Elkies28.K28Q038.datum114.exponent
  root0 := Elkies28.K28Q038.datum114.root
  root1 := Elkies28.K28Q038.datum115.root
  root2 := Elkies28.K28Q038.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32731, by decide⟩ ⟨32732, by decide⟩ ⟨32733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139090) = [(32731, 2), (32732, 2), (32733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum114 (mem163 Elkies28.K28Q038.datum114 hm0) ⟨32731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum115 (mem163 Elkies28.K28Q038.datum115 hm1) ⟨32732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum116 (mem163 Elkies28.K28Q038.datum116 hm2) ⟨32733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139090

namespace Row139091
local instance : Fact (Nat.Prime 386431) := ⟨Elkies28.K28Q038.datum120.prime⟩
noncomputable def split : SplitData 386431 where
  t0 := Elkies28.K28Q038.datum120.translatedRoot
  t1 := Elkies28.K28Q038.datum121.translatedRoot
  t2 := Elkies28.K28Q038.datum122.translatedRoot
  exponent := Elkies28.K28Q038.datum120.exponent
  root0 := Elkies28.K28Q038.datum120.root
  root1 := Elkies28.K28Q038.datum121.root
  root2 := Elkies28.K28Q038.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32737, by decide⟩ ⟨32738, by decide⟩ ⟨32739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139091) = [(32737, 2), (32738, 2), (32739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum120 (mem163 Elkies28.K28Q038.datum120 hm0) ⟨32737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum121 (mem163 Elkies28.K28Q038.datum121 hm1) ⟨32738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum122 (mem163 Elkies28.K28Q038.datum122 hm2) ⟨32739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139091

namespace Row139092
local instance : Fact (Nat.Prime 386489) := ⟨Elkies28.K28Q038.datum124.prime⟩
noncomputable def split : SplitData 386489 where
  t0 := Elkies28.K28Q038.datum124.translatedRoot
  t1 := Elkies28.K28Q038.datum125.translatedRoot
  t2 := Elkies28.K28Q038.datum126.translatedRoot
  exponent := Elkies28.K28Q038.datum124.exponent
  root0 := Elkies28.K28Q038.datum124.root
  root1 := Elkies28.K28Q038.datum125.root
  root2 := Elkies28.K28Q038.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32741, by decide⟩ ⟨32742, by decide⟩ ⟨32743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139092) = [(32741, 2), (32742, 2), (32743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum124 (mem163 Elkies28.K28Q038.datum124 hm0) ⟨32741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum125 (mem163 Elkies28.K28Q038.datum125 hm1) ⟨32742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum126 (mem163 Elkies28.K28Q038.datum126 hm2) ⟨32743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139092

namespace Row139093
local instance : Fact (Nat.Prime 386651) := ⟨Elkies28.K28Q038.datum136.prime⟩
noncomputable def split : SplitData 386651 where
  t0 := Elkies28.K28Q038.datum136.translatedRoot
  t1 := Elkies28.K28Q038.datum137.translatedRoot
  t2 := Elkies28.K28Q038.datum138.translatedRoot
  exponent := Elkies28.K28Q038.datum136.exponent
  root0 := Elkies28.K28Q038.datum136.root
  root1 := Elkies28.K28Q038.datum137.root
  root2 := Elkies28.K28Q038.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32753, by decide⟩ ⟨32754, by decide⟩ ⟨32755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139093) = [(32753, 2), (32754, 2), (32755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum136 (mem163 Elkies28.K28Q038.datum136 hm0) ⟨32753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum137 (mem163 Elkies28.K28Q038.datum137 hm1) ⟨32754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum138 (mem163 Elkies28.K28Q038.datum138 hm2) ⟨32755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139093

namespace Row139094
local instance : Fact (Nat.Prime 386693) := ⟨Elkies28.K28Q038.datum139.prime⟩
noncomputable def split : SplitData 386693 where
  t0 := Elkies28.K28Q038.datum139.translatedRoot
  t1 := Elkies28.K28Q038.datum140.translatedRoot
  t2 := Elkies28.K28Q038.datum141.translatedRoot
  exponent := Elkies28.K28Q038.datum139.exponent
  root0 := Elkies28.K28Q038.datum139.root
  root1 := Elkies28.K28Q038.datum140.root
  root2 := Elkies28.K28Q038.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32756, by decide⟩ ⟨32757, by decide⟩ ⟨32758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139094) = [(32756, 2), (32757, 2), (32758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum139 (mem163 Elkies28.K28Q038.datum139 hm0) ⟨32756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum140 (mem163 Elkies28.K28Q038.datum140 hm1) ⟨32757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum141 (mem163 Elkies28.K28Q038.datum141 hm2) ⟨32758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139094

namespace Row139095
local instance : Fact (Nat.Prime 386851) := ⟨Elkies28.K28Q038.datum147.prime⟩
noncomputable def split : SplitData 386851 where
  t0 := Elkies28.K28Q038.datum147.translatedRoot
  t1 := Elkies28.K28Q038.datum148.translatedRoot
  t2 := Elkies28.K28Q038.datum149.translatedRoot
  exponent := Elkies28.K28Q038.datum147.exponent
  root0 := Elkies28.K28Q038.datum147.root
  root1 := Elkies28.K28Q038.datum148.root
  root2 := Elkies28.K28Q038.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32764, by decide⟩ ⟨32765, by decide⟩ ⟨32766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139095) = [(32764, 2), (32765, 2), (32766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum147 (mem163 Elkies28.K28Q038.datum147 hm0) ⟨32764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum148 (mem163 Elkies28.K28Q038.datum148 hm1) ⟨32765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum149 (mem163 Elkies28.K28Q038.datum149 hm2) ⟨32766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139095

namespace Row139096
local instance : Fact (Nat.Prime 386987) := ⟨Elkies28.K28Q038.datum152.prime⟩
noncomputable def split : SplitData 386987 where
  t0 := Elkies28.K28Q038.datum152.translatedRoot
  t1 := Elkies28.K28Q038.datum153.translatedRoot
  t2 := Elkies28.K28Q038.datum154.translatedRoot
  exponent := Elkies28.K28Q038.datum152.exponent
  root0 := Elkies28.K28Q038.datum152.root
  root1 := Elkies28.K28Q038.datum153.root
  root2 := Elkies28.K28Q038.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32769, by decide⟩ ⟨32770, by decide⟩ ⟨32771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139096) = [(32769, 2), (32770, 2), (32771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum152 (mem163 Elkies28.K28Q038.datum152 hm0) ⟨32769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum153 (mem163 Elkies28.K28Q038.datum153 hm1) ⟨32770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum154 (mem163 Elkies28.K28Q038.datum154 hm2) ⟨32771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139096

namespace Row139097
local instance : Fact (Nat.Prime 387161) := ⟨Elkies28.K28Q038.datum164.prime⟩
noncomputable def split : SplitData 387161 where
  t0 := Elkies28.K28Q038.datum164.translatedRoot
  t1 := Elkies28.K28Q038.datum165.translatedRoot
  t2 := Elkies28.K28Q038.datum166.translatedRoot
  exponent := Elkies28.K28Q038.datum164.exponent
  root0 := Elkies28.K28Q038.datum164.root
  root1 := Elkies28.K28Q038.datum165.root
  root2 := Elkies28.K28Q038.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32781, by decide⟩ ⟨32782, by decide⟩ ⟨32783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139097) = [(32781, 2), (32782, 2), (32783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum164 (mem163 Elkies28.K28Q038.datum164 hm0) ⟨32781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum165 (mem163 Elkies28.K28Q038.datum165 hm1) ⟨32782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum166 (mem163 Elkies28.K28Q038.datum166 hm2) ⟨32783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139097

namespace Row139098
local instance : Fact (Nat.Prime 387253) := ⟨Elkies28.K28Q038.datum171.prime⟩
noncomputable def split : SplitData 387253 where
  t0 := Elkies28.K28Q038.datum171.translatedRoot
  t1 := Elkies28.K28Q038.datum172.translatedRoot
  t2 := Elkies28.K28Q038.datum173.translatedRoot
  exponent := Elkies28.K28Q038.datum171.exponent
  root0 := Elkies28.K28Q038.datum171.root
  root1 := Elkies28.K28Q038.datum172.root
  root2 := Elkies28.K28Q038.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32788, by decide⟩ ⟨32789, by decide⟩ ⟨32790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139098) = [(32788, 2), (32789, 2), (32790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum171 (mem163 Elkies28.K28Q038.datum171 hm0) ⟨32788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum172 (mem163 Elkies28.K28Q038.datum172 hm1) ⟨32789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum173 (mem163 Elkies28.K28Q038.datum173 hm2) ⟨32790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139098

namespace Row139099
local instance : Fact (Nat.Prime 387341) := ⟨Elkies28.K28Q038.datum180.prime⟩
noncomputable def split : SplitData 387341 where
  t0 := Elkies28.K28Q038.datum180.translatedRoot
  t1 := Elkies28.K28Q038.datum181.translatedRoot
  t2 := Elkies28.K28Q038.datum182.translatedRoot
  exponent := Elkies28.K28Q038.datum180.exponent
  root0 := Elkies28.K28Q038.datum180.root
  root1 := Elkies28.K28Q038.datum181.root
  root2 := Elkies28.K28Q038.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32797, by decide⟩ ⟨32798, by decide⟩ ⟨32799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139099) = [(32797, 2), (32798, 2), (32799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ Elkies28.K28C163.rawData := by simp [Elkies28.K28C163.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum180 (mem163 Elkies28.K28Q038.datum180 hm0) ⟨32797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum181 (mem163 Elkies28.K28Q038.datum181 hm1) ⟨32798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum182 (mem163 Elkies28.K28Q038.datum182 hm2) ⟨32799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139099

namespace Row139100
local instance : Fact (Nat.Prime 387397) := ⟨Elkies28.K28Q038.datum184.prime⟩
noncomputable def split : SplitData 387397 where
  t0 := Elkies28.K28Q038.datum184.translatedRoot
  t1 := Elkies28.K28Q038.datum185.translatedRoot
  t2 := Elkies28.K28Q038.datum186.translatedRoot
  exponent := Elkies28.K28Q038.datum184.exponent
  root0 := Elkies28.K28Q038.datum184.root
  root1 := Elkies28.K28Q038.datum185.root
  root2 := Elkies28.K28Q038.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32801, by decide⟩ ⟨32802, by decide⟩ ⟨32803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139100) = [(32801, 2), (32802, 2), (32803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum184 (mem164 Elkies28.K28Q038.datum184 hm0) ⟨32801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum185 (mem164 Elkies28.K28Q038.datum185 hm1) ⟨32802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum186 (mem164 Elkies28.K28Q038.datum186 hm2) ⟨32803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139100

namespace Row139101
local instance : Fact (Nat.Prime 387433) := ⟨Elkies28.K28Q038.datum187.prime⟩
noncomputable def split : SplitData 387433 where
  t0 := Elkies28.K28Q038.datum187.translatedRoot
  t1 := Elkies28.K28Q038.datum188.translatedRoot
  t2 := Elkies28.K28Q038.datum189.translatedRoot
  exponent := Elkies28.K28Q038.datum187.exponent
  root0 := Elkies28.K28Q038.datum187.root
  root1 := Elkies28.K28Q038.datum188.root
  root2 := Elkies28.K28Q038.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32804, by decide⟩ ⟨32805, by decide⟩ ⟨32806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139101) = [(32804, 2), (32805, 2), (32806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum187 (mem164 Elkies28.K28Q038.datum187 hm0) ⟨32804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum188 (mem164 Elkies28.K28Q038.datum188 hm1) ⟨32805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum189 (mem164 Elkies28.K28Q038.datum189 hm2) ⟨32806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139101

namespace Row139102
local instance : Fact (Nat.Prime 387791) := ⟨Elkies28.K28Q038.datum205.prime⟩
noncomputable def split : SplitData 387791 where
  t0 := Elkies28.K28Q038.datum205.translatedRoot
  t1 := Elkies28.K28Q038.datum206.translatedRoot
  t2 := Elkies28.K28Q038.datum207.translatedRoot
  exponent := Elkies28.K28Q038.datum205.exponent
  root0 := Elkies28.K28Q038.datum205.root
  root1 := Elkies28.K28Q038.datum206.root
  root2 := Elkies28.K28Q038.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32822, by decide⟩ ⟨32823, by decide⟩ ⟨32824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139102) = [(32822, 2), (32823, 2), (32824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum205 (mem164 Elkies28.K28Q038.datum205 hm0) ⟨32822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum206 (mem164 Elkies28.K28Q038.datum206 hm1) ⟨32823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum207 (mem164 Elkies28.K28Q038.datum207 hm2) ⟨32824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139102

namespace Row139103
local instance : Fact (Nat.Prime 387839) := ⟨Elkies28.K28Q038.datum209.prime⟩
noncomputable def split : SplitData 387839 where
  t0 := Elkies28.K28Q038.datum209.translatedRoot
  t1 := Elkies28.K28Q038.datum210.translatedRoot
  t2 := Elkies28.K28Q038.datum211.translatedRoot
  exponent := Elkies28.K28Q038.datum209.exponent
  root0 := Elkies28.K28Q038.datum209.root
  root1 := Elkies28.K28Q038.datum210.root
  root2 := Elkies28.K28Q038.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32826, by decide⟩ ⟨32827, by decide⟩ ⟨32828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139103) = [(32826, 2), (32827, 2), (32828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum209 (mem164 Elkies28.K28Q038.datum209 hm0) ⟨32826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum210 (mem164 Elkies28.K28Q038.datum210 hm1) ⟨32827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum211 (mem164 Elkies28.K28Q038.datum211 hm2) ⟨32828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139103

namespace Row139104
local instance : Fact (Nat.Prime 387913) := ⟨Elkies28.K28Q038.datum213.prime⟩
noncomputable def split : SplitData 387913 where
  t0 := Elkies28.K28Q038.datum213.translatedRoot
  t1 := Elkies28.K28Q038.datum214.translatedRoot
  t2 := Elkies28.K28Q038.datum215.translatedRoot
  exponent := Elkies28.K28Q038.datum213.exponent
  root0 := Elkies28.K28Q038.datum213.root
  root1 := Elkies28.K28Q038.datum214.root
  root2 := Elkies28.K28Q038.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32830, by decide⟩ ⟨32831, by decide⟩ ⟨32832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139104) = [(32830, 2), (32831, 2), (32832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum213 (mem164 Elkies28.K28Q038.datum213 hm0) ⟨32830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum214 (mem164 Elkies28.K28Q038.datum214 hm1) ⟨32831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum215 (mem164 Elkies28.K28Q038.datum215 hm2) ⟨32832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139104

namespace Row139105
local instance : Fact (Nat.Prime 387917) := ⟨Elkies28.K28Q038.datum216.prime⟩
noncomputable def split : SplitData 387917 where
  t0 := Elkies28.K28Q038.datum216.translatedRoot
  t1 := Elkies28.K28Q038.datum217.translatedRoot
  t2 := Elkies28.K28Q038.datum218.translatedRoot
  exponent := Elkies28.K28Q038.datum216.exponent
  root0 := Elkies28.K28Q038.datum216.root
  root1 := Elkies28.K28Q038.datum217.root
  root2 := Elkies28.K28Q038.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32833, by decide⟩ ⟨32834, by decide⟩ ⟨32835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139105) = [(32833, 2), (32834, 2), (32835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum216 (mem164 Elkies28.K28Q038.datum216 hm0) ⟨32833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum217 (mem164 Elkies28.K28Q038.datum217 hm1) ⟨32834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum218 (mem164 Elkies28.K28Q038.datum218 hm2) ⟨32835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139105

namespace Row139106
local instance : Fact (Nat.Prime 388051) := ⟨Elkies28.K28Q038.datum221.prime⟩
noncomputable def split : SplitData 388051 where
  t0 := Elkies28.K28Q038.datum221.translatedRoot
  t1 := Elkies28.K28Q038.datum222.translatedRoot
  t2 := Elkies28.K28Q038.datum223.translatedRoot
  exponent := Elkies28.K28Q038.datum221.exponent
  root0 := Elkies28.K28Q038.datum221.root
  root1 := Elkies28.K28Q038.datum222.root
  root2 := Elkies28.K28Q038.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32838, by decide⟩ ⟨32839, by decide⟩ ⟨32840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139106) = [(32838, 2), (32839, 2), (32840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum221 (mem164 Elkies28.K28Q038.datum221 hm0) ⟨32838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum222 (mem164 Elkies28.K28Q038.datum222 hm1) ⟨32839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum223 (mem164 Elkies28.K28Q038.datum223 hm2) ⟨32840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139106

namespace Row139107
local instance : Fact (Nat.Prime 388081) := ⟨Elkies28.K28Q038.datum226.prime⟩
noncomputable def split : SplitData 388081 where
  t0 := Elkies28.K28Q038.datum226.translatedRoot
  t1 := Elkies28.K28Q038.datum227.translatedRoot
  t2 := Elkies28.K28Q038.datum228.translatedRoot
  exponent := Elkies28.K28Q038.datum226.exponent
  root0 := Elkies28.K28Q038.datum226.root
  root1 := Elkies28.K28Q038.datum227.root
  root2 := Elkies28.K28Q038.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32843, by decide⟩ ⟨32844, by decide⟩ ⟨32845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139107) = [(32843, 2), (32844, 2), (32845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum226 (mem164 Elkies28.K28Q038.datum226 hm0) ⟨32843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum227 (mem164 Elkies28.K28Q038.datum227 hm1) ⟨32844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum228 (mem164 Elkies28.K28Q038.datum228 hm2) ⟨32845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139107

namespace Row139108
local instance : Fact (Nat.Prime 388211) := ⟨Elkies28.K28Q038.datum235.prime⟩
noncomputable def split : SplitData 388211 where
  t0 := Elkies28.K28Q038.datum235.translatedRoot
  t1 := Elkies28.K28Q038.datum236.translatedRoot
  t2 := Elkies28.K28Q038.datum237.translatedRoot
  exponent := Elkies28.K28Q038.datum235.exponent
  root0 := Elkies28.K28Q038.datum235.root
  root1 := Elkies28.K28Q038.datum236.root
  root2 := Elkies28.K28Q038.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32852, by decide⟩ ⟨32853, by decide⟩ ⟨32854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139108) = [(32852, 2), (32853, 2), (32854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum235 (mem164 Elkies28.K28Q038.datum235 hm0) ⟨32852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum236 (mem164 Elkies28.K28Q038.datum236 hm1) ⟨32853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum237 (mem164 Elkies28.K28Q038.datum237 hm2) ⟨32854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139108

namespace Row139109
local instance : Fact (Nat.Prime 388351) := ⟨Elkies28.K28Q038.datum243.prime⟩
noncomputable def split : SplitData 388351 where
  t0 := Elkies28.K28Q038.datum243.translatedRoot
  t1 := Elkies28.K28Q038.datum244.translatedRoot
  t2 := Elkies28.K28Q038.datum245.translatedRoot
  exponent := Elkies28.K28Q038.datum243.exponent
  root0 := Elkies28.K28Q038.datum243.root
  root1 := Elkies28.K28Q038.datum244.root
  root2 := Elkies28.K28Q038.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32860, by decide⟩ ⟨32861, by decide⟩ ⟨32862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139109) = [(32860, 2), (32861, 2), (32862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum243 (mem164 Elkies28.K28Q038.datum243 hm0) ⟨32860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum244 (mem164 Elkies28.K28Q038.datum244 hm1) ⟨32861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum245 (mem164 Elkies28.K28Q038.datum245 hm2) ⟨32862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139109

namespace Row139110
local instance : Fact (Nat.Prime 388363) := ⟨Elkies28.K28Q038.datum246.prime⟩
noncomputable def split : SplitData 388363 where
  t0 := Elkies28.K28Q038.datum246.translatedRoot
  t1 := Elkies28.K28Q038.datum247.translatedRoot
  t2 := Elkies28.K28Q038.datum248.translatedRoot
  exponent := Elkies28.K28Q038.datum246.exponent
  root0 := Elkies28.K28Q038.datum246.root
  root1 := Elkies28.K28Q038.datum247.root
  root2 := Elkies28.K28Q038.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32863, by decide⟩ ⟨32864, by decide⟩ ⟨32865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139110) = [(32863, 2), (32864, 2), (32865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum246 (mem164 Elkies28.K28Q038.datum246 hm0) ⟨32863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum247 (mem164 Elkies28.K28Q038.datum247 hm1) ⟨32864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum248 (mem164 Elkies28.K28Q038.datum248 hm2) ⟨32865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139110

namespace Row139111
local instance : Fact (Nat.Prime 388529) := ⟨Elkies28.K28Q038.datum256.prime⟩
noncomputable def split : SplitData 388529 where
  t0 := Elkies28.K28Q038.datum256.translatedRoot
  t1 := Elkies28.K28Q038.datum257.translatedRoot
  t2 := Elkies28.K28Q038.datum258.translatedRoot
  exponent := Elkies28.K28Q038.datum256.exponent
  root0 := Elkies28.K28Q038.datum256.root
  root1 := Elkies28.K28Q038.datum257.root
  root2 := Elkies28.K28Q038.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32873, by decide⟩ ⟨32874, by decide⟩ ⟨32875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139111) = [(32873, 2), (32874, 2), (32875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum256 (mem164 Elkies28.K28Q038.datum256 hm0) ⟨32873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum257 (mem164 Elkies28.K28Q038.datum257 hm1) ⟨32874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum258 (mem164 Elkies28.K28Q038.datum258 hm2) ⟨32875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139111

namespace Row139112
local instance : Fact (Nat.Prime 388657) := ⟨Elkies28.K28Q038.datum263.prime⟩
noncomputable def split : SplitData 388657 where
  t0 := Elkies28.K28Q038.datum263.translatedRoot
  t1 := Elkies28.K28Q038.datum264.translatedRoot
  t2 := Elkies28.K28Q038.datum265.translatedRoot
  exponent := Elkies28.K28Q038.datum263.exponent
  root0 := Elkies28.K28Q038.datum263.root
  root1 := Elkies28.K28Q038.datum264.root
  root2 := Elkies28.K28Q038.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32880, by decide⟩ ⟨32881, by decide⟩ ⟨32882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139112) = [(32880, 2), (32881, 2), (32882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum263 (mem164 Elkies28.K28Q038.datum263 hm0) ⟨32880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum264 (mem164 Elkies28.K28Q038.datum264 hm1) ⟨32881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum265 (mem164 Elkies28.K28Q038.datum265 hm2) ⟨32882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139112

namespace Row139113
local instance : Fact (Nat.Prime 388757) := ⟨Elkies28.K28Q038.datum271.prime⟩
noncomputable def split : SplitData 388757 where
  t0 := Elkies28.K28Q038.datum271.translatedRoot
  t1 := Elkies28.K28Q038.datum272.translatedRoot
  t2 := Elkies28.K28Q038.datum273.translatedRoot
  exponent := Elkies28.K28Q038.datum271.exponent
  root0 := Elkies28.K28Q038.datum271.root
  root1 := Elkies28.K28Q038.datum272.root
  root2 := Elkies28.K28Q038.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32888, by decide⟩ ⟨32889, by decide⟩ ⟨32890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139113) = [(32888, 2), (32889, 2), (32890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum271 (mem164 Elkies28.K28Q038.datum271 hm0) ⟨32888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum272 (mem164 Elkies28.K28Q038.datum272 hm1) ⟨32889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum273 (mem164 Elkies28.K28Q038.datum273 hm2) ⟨32890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139113

namespace Row139114
local instance : Fact (Nat.Prime 388789) := ⟨Elkies28.K28Q038.datum275.prime⟩
noncomputable def split : SplitData 388789 where
  t0 := Elkies28.K28Q038.datum275.translatedRoot
  t1 := Elkies28.K28Q038.datum276.translatedRoot
  t2 := Elkies28.K28Q038.datum277.translatedRoot
  exponent := Elkies28.K28Q038.datum275.exponent
  root0 := Elkies28.K28Q038.datum275.root
  root1 := Elkies28.K28Q038.datum276.root
  root2 := Elkies28.K28Q038.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32892, by decide⟩ ⟨32893, by decide⟩ ⟨32894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139114) = [(32892, 2), (32893, 2), (32894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum275 (mem164 Elkies28.K28Q038.datum275 hm0) ⟨32892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum276 (mem164 Elkies28.K28Q038.datum276 hm1) ⟨32893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum277 (mem164 Elkies28.K28Q038.datum277 hm2) ⟨32894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139114

namespace Row139115
local instance : Fact (Nat.Prime 388837) := ⟨Elkies28.K28Q038.datum280.prime⟩
noncomputable def split : SplitData 388837 where
  t0 := Elkies28.K28Q038.datum280.translatedRoot
  t1 := Elkies28.K28Q038.datum281.translatedRoot
  t2 := Elkies28.K28Q038.datum282.translatedRoot
  exponent := Elkies28.K28Q038.datum280.exponent
  root0 := Elkies28.K28Q038.datum280.root
  root1 := Elkies28.K28Q038.datum281.root
  root2 := Elkies28.K28Q038.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32897, by decide⟩ ⟨32898, by decide⟩ ⟨32899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139115) = [(32897, 2), (32898, 2), (32899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum280 (mem164 Elkies28.K28Q038.datum280 hm0) ⟨32897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum281 (mem164 Elkies28.K28Q038.datum281 hm1) ⟨32898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum282 (mem164 Elkies28.K28Q038.datum282 hm2) ⟨32899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139115

namespace Row139116
local instance : Fact (Nat.Prime 388903) := ⟨Elkies28.K28Q038.datum287.prime⟩
noncomputable def split : SplitData 388903 where
  t0 := Elkies28.K28Q038.datum287.translatedRoot
  t1 := Elkies28.K28Q038.datum288.translatedRoot
  t2 := Elkies28.K28Q038.datum289.translatedRoot
  exponent := Elkies28.K28Q038.datum287.exponent
  root0 := Elkies28.K28Q038.datum287.root
  root1 := Elkies28.K28Q038.datum288.root
  root2 := Elkies28.K28Q038.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32904, by decide⟩ ⟨32905, by decide⟩ ⟨32906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139116) = [(32904, 2), (32905, 2), (32906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum287 (mem164 Elkies28.K28Q038.datum287 hm0) ⟨32904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum288 (mem164 Elkies28.K28Q038.datum288 hm1) ⟨32905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum289 (mem164 Elkies28.K28Q038.datum289 hm2) ⟨32906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139116

namespace Row139117
local instance : Fact (Nat.Prime 389023) := ⟨Elkies28.K28Q038.datum294.prime⟩
noncomputable def split : SplitData 389023 where
  t0 := Elkies28.K28Q038.datum294.translatedRoot
  t1 := Elkies28.K28Q038.datum295.translatedRoot
  t2 := Elkies28.K28Q038.datum296.translatedRoot
  exponent := Elkies28.K28Q038.datum294.exponent
  root0 := Elkies28.K28Q038.datum294.root
  root1 := Elkies28.K28Q038.datum295.root
  root2 := Elkies28.K28Q038.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32911, by decide⟩ ⟨32912, by decide⟩ ⟨32913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139117) = [(32911, 2), (32912, 2), (32913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum294 (mem164 Elkies28.K28Q038.datum294 hm0) ⟨32911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum295 (mem164 Elkies28.K28Q038.datum295 hm1) ⟨32912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum296 (mem164 Elkies28.K28Q038.datum296 hm2) ⟨32913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139117

namespace Row139118
local instance : Fact (Nat.Prime 389227) := ⟨Elkies28.K28Q038.datum303.prime⟩
noncomputable def split : SplitData 389227 where
  t0 := Elkies28.K28Q038.datum303.translatedRoot
  t1 := Elkies28.K28Q038.datum304.translatedRoot
  t2 := Elkies28.K28Q038.datum305.translatedRoot
  exponent := Elkies28.K28Q038.datum303.exponent
  root0 := Elkies28.K28Q038.datum303.root
  root1 := Elkies28.K28Q038.datum304.root
  root2 := Elkies28.K28Q038.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32920, by decide⟩ ⟨32921, by decide⟩ ⟨32922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139118) = [(32920, 2), (32921, 2), (32922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum303 (mem164 Elkies28.K28Q038.datum303 hm0) ⟨32920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum304 (mem164 Elkies28.K28Q038.datum304 hm1) ⟨32921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum305 (mem164 Elkies28.K28Q038.datum305 hm2) ⟨32922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139118

namespace Row139119
local instance : Fact (Nat.Prime 389269) := ⟨Elkies28.K28Q038.datum306.prime⟩
noncomputable def split : SplitData 389269 where
  t0 := Elkies28.K28Q038.datum306.translatedRoot
  t1 := Elkies28.K28Q038.datum307.translatedRoot
  t2 := Elkies28.K28Q038.datum308.translatedRoot
  exponent := Elkies28.K28Q038.datum306.exponent
  root0 := Elkies28.K28Q038.datum306.root
  root1 := Elkies28.K28Q038.datum307.root
  root2 := Elkies28.K28Q038.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32923, by decide⟩ ⟨32924, by decide⟩ ⟨32925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139119) = [(32923, 2), (32924, 2), (32925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum306 (mem164 Elkies28.K28Q038.datum306 hm0) ⟨32923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum307 (mem164 Elkies28.K28Q038.datum307 hm1) ⟨32924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum308 (mem164 Elkies28.K28Q038.datum308 hm2) ⟨32925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139119

namespace Row139120
local instance : Fact (Nat.Prime 389401) := ⟨Elkies28.K28Q038.datum314.prime⟩
noncomputable def split : SplitData 389401 where
  t0 := Elkies28.K28Q038.datum314.translatedRoot
  t1 := Elkies28.K28Q038.datum315.translatedRoot
  t2 := Elkies28.K28Q038.datum316.translatedRoot
  exponent := Elkies28.K28Q038.datum314.exponent
  root0 := Elkies28.K28Q038.datum314.root
  root1 := Elkies28.K28Q038.datum315.root
  root2 := Elkies28.K28Q038.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32931, by decide⟩ ⟨32932, by decide⟩ ⟨32933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139120) = [(32931, 2), (32932, 2), (32933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum314 (mem164 Elkies28.K28Q038.datum314 hm0) ⟨32931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum315 (mem164 Elkies28.K28Q038.datum315 hm1) ⟨32932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum316 (mem164 Elkies28.K28Q038.datum316 hm2) ⟨32933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139120

namespace Row139121
local instance : Fact (Nat.Prime 389461) := ⟨Elkies28.K28Q038.datum317.prime⟩
noncomputable def split : SplitData 389461 where
  t0 := Elkies28.K28Q038.datum317.translatedRoot
  t1 := Elkies28.K28Q038.datum318.translatedRoot
  t2 := Elkies28.K28Q038.datum319.translatedRoot
  exponent := Elkies28.K28Q038.datum317.exponent
  root0 := Elkies28.K28Q038.datum317.root
  root1 := Elkies28.K28Q038.datum318.root
  root2 := Elkies28.K28Q038.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32934, by decide⟩ ⟨32935, by decide⟩ ⟨32936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139121) = [(32934, 2), (32935, 2), (32936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum317 (mem164 Elkies28.K28Q038.datum317 hm0) ⟨32934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum318 (mem164 Elkies28.K28Q038.datum318 hm1) ⟨32935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum319 (mem164 Elkies28.K28Q038.datum319 hm2) ⟨32936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139121

namespace Row139122
local instance : Fact (Nat.Prime 389539) := ⟨Elkies28.K28Q038.datum324.prime⟩
noncomputable def split : SplitData 389539 where
  t0 := Elkies28.K28Q038.datum324.translatedRoot
  t1 := Elkies28.K28Q038.datum325.translatedRoot
  t2 := Elkies28.K28Q038.datum326.translatedRoot
  exponent := Elkies28.K28Q038.datum324.exponent
  root0 := Elkies28.K28Q038.datum324.root
  root1 := Elkies28.K28Q038.datum325.root
  root2 := Elkies28.K28Q038.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32941, by decide⟩ ⟨32942, by decide⟩ ⟨32943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139122) = [(32941, 2), (32942, 2), (32943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum324 (mem164 Elkies28.K28Q038.datum324 hm0) ⟨32941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum325 (mem164 Elkies28.K28Q038.datum325 hm1) ⟨32942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum326 (mem164 Elkies28.K28Q038.datum326 hm2) ⟨32943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139122

namespace Row139123
local instance : Fact (Nat.Prime 389567) := ⟨Elkies28.K28Q038.datum328.prime⟩
noncomputable def split : SplitData 389567 where
  t0 := Elkies28.K28Q038.datum328.translatedRoot
  t1 := Elkies28.K28Q038.datum329.translatedRoot
  t2 := Elkies28.K28Q038.datum330.translatedRoot
  exponent := Elkies28.K28Q038.datum328.exponent
  root0 := Elkies28.K28Q038.datum328.root
  root1 := Elkies28.K28Q038.datum329.root
  root2 := Elkies28.K28Q038.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32945, by decide⟩ ⟨32946, by decide⟩ ⟨32947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139123) = [(32945, 2), (32946, 2), (32947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum328 (mem164 Elkies28.K28Q038.datum328 hm0) ⟨32945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum329 (mem164 Elkies28.K28Q038.datum329 hm1) ⟨32946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum330 (mem164 Elkies28.K28Q038.datum330 hm2) ⟨32947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139123

namespace Row139124
local instance : Fact (Nat.Prime 389569) := ⟨Elkies28.K28Q038.datum331.prime⟩
noncomputable def split : SplitData 389569 where
  t0 := Elkies28.K28Q038.datum331.translatedRoot
  t1 := Elkies28.K28Q038.datum332.translatedRoot
  t2 := Elkies28.K28Q038.datum333.translatedRoot
  exponent := Elkies28.K28Q038.datum331.exponent
  root0 := Elkies28.K28Q038.datum331.root
  root1 := Elkies28.K28Q038.datum332.root
  root2 := Elkies28.K28Q038.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32948, by decide⟩ ⟨32949, by decide⟩ ⟨32950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139124) = [(32948, 2), (32949, 2), (32950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum331 (mem164 Elkies28.K28Q038.datum331 hm0) ⟨32948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum332 (mem164 Elkies28.K28Q038.datum332 hm1) ⟨32949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum333 (mem164 Elkies28.K28Q038.datum333 hm2) ⟨32950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139124

namespace Row139125
local instance : Fact (Nat.Prime 389743) := ⟨Elkies28.K28Q038.datum339.prime⟩
noncomputable def split : SplitData 389743 where
  t0 := Elkies28.K28Q038.datum339.translatedRoot
  t1 := Elkies28.K28Q038.datum340.translatedRoot
  t2 := Elkies28.K28Q038.datum341.translatedRoot
  exponent := Elkies28.K28Q038.datum339.exponent
  root0 := Elkies28.K28Q038.datum339.root
  root1 := Elkies28.K28Q038.datum340.root
  root2 := Elkies28.K28Q038.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32956, by decide⟩ ⟨32957, by decide⟩ ⟨32958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139125) = [(32956, 2), (32957, 2), (32958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum339 (mem164 Elkies28.K28Q038.datum339 hm0) ⟨32956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum340 (mem164 Elkies28.K28Q038.datum340 hm1) ⟨32957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum341 (mem164 Elkies28.K28Q038.datum341 hm2) ⟨32958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139125

namespace Row139126
local instance : Fact (Nat.Prime 389783) := ⟨Elkies28.K28Q038.datum343.prime⟩
noncomputable def split : SplitData 389783 where
  t0 := Elkies28.K28Q038.datum343.translatedRoot
  t1 := Elkies28.K28Q038.datum344.translatedRoot
  t2 := Elkies28.K28Q038.datum345.translatedRoot
  exponent := Elkies28.K28Q038.datum343.exponent
  root0 := Elkies28.K28Q038.datum343.root
  root1 := Elkies28.K28Q038.datum344.root
  root2 := Elkies28.K28Q038.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32960, by decide⟩ ⟨32961, by decide⟩ ⟨32962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139126) = [(32960, 2), (32961, 2), (32962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum343 (mem164 Elkies28.K28Q038.datum343 hm0) ⟨32960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum344 (mem164 Elkies28.K28Q038.datum344 hm1) ⟨32961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum345 (mem164 Elkies28.K28Q038.datum345 hm2) ⟨32962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139126

namespace Row139127
local instance : Fact (Nat.Prime 389797) := ⟨Elkies28.K28Q038.datum346.prime⟩
noncomputable def split : SplitData 389797 where
  t0 := Elkies28.K28Q038.datum346.translatedRoot
  t1 := Elkies28.K28Q038.datum347.translatedRoot
  t2 := Elkies28.K28Q038.datum348.translatedRoot
  exponent := Elkies28.K28Q038.datum346.exponent
  root0 := Elkies28.K28Q038.datum346.root
  root1 := Elkies28.K28Q038.datum347.root
  root2 := Elkies28.K28Q038.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32963, by decide⟩ ⟨32964, by decide⟩ ⟨32965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139127) = [(32963, 2), (32964, 2), (32965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum346 (mem164 Elkies28.K28Q038.datum346 hm0) ⟨32963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum347 (mem164 Elkies28.K28Q038.datum347 hm1) ⟨32964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum348 (mem164 Elkies28.K28Q038.datum348 hm2) ⟨32965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139127

namespace Row139128
local instance : Fact (Nat.Prime 389819) := ⟨Elkies28.K28Q038.datum349.prime⟩
noncomputable def split : SplitData 389819 where
  t0 := Elkies28.K28Q038.datum349.translatedRoot
  t1 := Elkies28.K28Q038.datum350.translatedRoot
  t2 := Elkies28.K28Q038.datum351.translatedRoot
  exponent := Elkies28.K28Q038.datum349.exponent
  root0 := Elkies28.K28Q038.datum349.root
  root1 := Elkies28.K28Q038.datum350.root
  root2 := Elkies28.K28Q038.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32966, by decide⟩ ⟨32967, by decide⟩ ⟨32968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139128) = [(32966, 2), (32967, 2), (32968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum349 (mem164 Elkies28.K28Q038.datum349 hm0) ⟨32966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum350 (mem164 Elkies28.K28Q038.datum350 hm1) ⟨32967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum351 (mem164 Elkies28.K28Q038.datum351 hm2) ⟨32968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139128

namespace Row139129
local instance : Fact (Nat.Prime 389957) := ⟨Elkies28.K28Q038.datum359.prime⟩
noncomputable def split : SplitData 389957 where
  t0 := Elkies28.K28Q038.datum359.translatedRoot
  t1 := Elkies28.K28Q038.datum360.translatedRoot
  t2 := Elkies28.K28Q038.datum361.translatedRoot
  exponent := Elkies28.K28Q038.datum359.exponent
  root0 := Elkies28.K28Q038.datum359.root
  root1 := Elkies28.K28Q038.datum360.root
  root2 := Elkies28.K28Q038.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32976, by decide⟩ ⟨32977, by decide⟩ ⟨32978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139129) = [(32976, 2), (32977, 2), (32978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum359 (mem164 Elkies28.K28Q038.datum359 hm0) ⟨32976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum360 (mem164 Elkies28.K28Q038.datum360 hm1) ⟨32977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum361 (mem164 Elkies28.K28Q038.datum361 hm2) ⟨32978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139129

namespace Row139130
local instance : Fact (Nat.Prime 390193) := ⟨Elkies28.K28Q038.datum370.prime⟩
noncomputable def split : SplitData 390193 where
  t0 := Elkies28.K28Q038.datum370.translatedRoot
  t1 := Elkies28.K28Q038.datum371.translatedRoot
  t2 := Elkies28.K28Q038.datum372.translatedRoot
  exponent := Elkies28.K28Q038.datum370.exponent
  root0 := Elkies28.K28Q038.datum370.root
  root1 := Elkies28.K28Q038.datum371.root
  root2 := Elkies28.K28Q038.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32987, by decide⟩ ⟨32988, by decide⟩ ⟨32989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139130) = [(32987, 2), (32988, 2), (32989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum370 (mem164 Elkies28.K28Q038.datum370 hm0) ⟨32987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum371 (mem164 Elkies28.K28Q038.datum371 hm1) ⟨32988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum372 (mem164 Elkies28.K28Q038.datum372 hm2) ⟨32989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139130

namespace Row139131
local instance : Fact (Nat.Prime 390199) := ⟨Elkies28.K28Q038.datum373.prime⟩
noncomputable def split : SplitData 390199 where
  t0 := Elkies28.K28Q038.datum373.translatedRoot
  t1 := Elkies28.K28Q038.datum374.translatedRoot
  t2 := Elkies28.K28Q038.datum375.translatedRoot
  exponent := Elkies28.K28Q038.datum373.exponent
  root0 := Elkies28.K28Q038.datum373.root
  root1 := Elkies28.K28Q038.datum374.root
  root2 := Elkies28.K28Q038.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32990, by decide⟩ ⟨32991, by decide⟩ ⟨32992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139131) = [(32990, 2), (32991, 2), (32992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum373 (mem164 Elkies28.K28Q038.datum373 hm0) ⟨32990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum374 (mem164 Elkies28.K28Q038.datum374 hm1) ⟨32991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum375 (mem164 Elkies28.K28Q038.datum375 hm2) ⟨32992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139131

namespace Row139132
local instance : Fact (Nat.Prime 390209) := ⟨Elkies28.K28Q038.datum376.prime⟩
noncomputable def split : SplitData 390209 where
  t0 := Elkies28.K28Q038.datum376.translatedRoot
  t1 := Elkies28.K28Q038.datum377.translatedRoot
  t2 := Elkies28.K28Q038.datum378.translatedRoot
  exponent := Elkies28.K28Q038.datum376.exponent
  root0 := Elkies28.K28Q038.datum376.root
  root1 := Elkies28.K28Q038.datum377.root
  root2 := Elkies28.K28Q038.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32993, by decide⟩ ⟨32994, by decide⟩ ⟨32995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139132) = [(32993, 2), (32994, 2), (32995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum376 (mem164 Elkies28.K28Q038.datum376 hm0) ⟨32993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum377 (mem164 Elkies28.K28Q038.datum377 hm1) ⟨32994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum378 (mem164 Elkies28.K28Q038.datum378 hm2) ⟨32995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139132

namespace Row139133
local instance : Fact (Nat.Prime 390307) := ⟨Elkies28.K28Q038.datum381.prime⟩
noncomputable def split : SplitData 390307 where
  t0 := Elkies28.K28Q038.datum381.translatedRoot
  t1 := Elkies28.K28Q038.datum382.translatedRoot
  t2 := Elkies28.K28Q038.datum383.translatedRoot
  exponent := Elkies28.K28Q038.datum381.exponent
  root0 := Elkies28.K28Q038.datum381.root
  root1 := Elkies28.K28Q038.datum382.root
  root2 := Elkies28.K28Q038.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32998, by decide⟩ ⟨32999, by decide⟩ ⟨33000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139133) = [(32998, 2), (32999, 2), (33000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ Elkies28.K28C164.rawData := by simp [Elkies28.K28C164.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum381 (mem164 Elkies28.K28Q038.datum381 hm0) ⟨32998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum382 (mem164 Elkies28.K28Q038.datum382 hm1) ⟨32999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum383 (mem165 Elkies28.K28Q038.datum383 hm2) ⟨33000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139133

namespace Row139134
local instance : Fact (Nat.Prime 390353) := ⟨Elkies28.K28Q038.datum386.prime⟩
noncomputable def split : SplitData 390353 where
  t0 := Elkies28.K28Q038.datum386.translatedRoot
  t1 := Elkies28.K28Q038.datum387.translatedRoot
  t2 := Elkies28.K28Q038.datum388.translatedRoot
  exponent := Elkies28.K28Q038.datum386.exponent
  root0 := Elkies28.K28Q038.datum386.root
  root1 := Elkies28.K28Q038.datum387.root
  root2 := Elkies28.K28Q038.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33003, by decide⟩ ⟨33004, by decide⟩ ⟨33005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139134) = [(33003, 2), (33004, 2), (33005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum386 (mem165 Elkies28.K28Q038.datum386 hm0) ⟨33003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum387 (mem165 Elkies28.K28Q038.datum387 hm1) ⟨33004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum388 (mem165 Elkies28.K28Q038.datum388 hm2) ⟨33005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139134

namespace Row139135
local instance : Fact (Nat.Prime 390359) := ⟨Elkies28.K28Q038.datum389.prime⟩
noncomputable def split : SplitData 390359 where
  t0 := Elkies28.K28Q038.datum389.translatedRoot
  t1 := Elkies28.K28Q038.datum390.translatedRoot
  t2 := Elkies28.K28Q038.datum391.translatedRoot
  exponent := Elkies28.K28Q038.datum389.exponent
  root0 := Elkies28.K28Q038.datum389.root
  root1 := Elkies28.K28Q038.datum390.root
  root2 := Elkies28.K28Q038.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33006, by decide⟩ ⟨33007, by decide⟩ ⟨33008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139135) = [(33006, 2), (33007, 2), (33008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum389 (mem165 Elkies28.K28Q038.datum389 hm0) ⟨33006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum390 (mem165 Elkies28.K28Q038.datum390 hm1) ⟨33007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum391 (mem165 Elkies28.K28Q038.datum391 hm2) ⟨33008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139135

namespace Row139136
local instance : Fact (Nat.Prime 390391) := ⟨Elkies28.K28Q038.datum394.prime⟩
noncomputable def split : SplitData 390391 where
  t0 := Elkies28.K28Q038.datum394.translatedRoot
  t1 := Elkies28.K28Q038.datum395.translatedRoot
  t2 := Elkies28.K28Q038.datum396.translatedRoot
  exponent := Elkies28.K28Q038.datum394.exponent
  root0 := Elkies28.K28Q038.datum394.root
  root1 := Elkies28.K28Q038.datum395.root
  root2 := Elkies28.K28Q038.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33011, by decide⟩ ⟨33012, by decide⟩ ⟨33013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139136) = [(33011, 2), (33012, 2), (33013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum394 (mem165 Elkies28.K28Q038.datum394 hm0) ⟨33011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum395 (mem165 Elkies28.K28Q038.datum395 hm1) ⟨33012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum396 (mem165 Elkies28.K28Q038.datum396 hm2) ⟨33013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139136

namespace Row139137
local instance : Fact (Nat.Prime 390407) := ⟨Elkies28.K28Q038.datum397.prime⟩
noncomputable def split : SplitData 390407 where
  t0 := Elkies28.K28Q038.datum397.translatedRoot
  t1 := Elkies28.K28Q038.datum398.translatedRoot
  t2 := Elkies28.K28Q038.datum399.translatedRoot
  exponent := Elkies28.K28Q038.datum397.exponent
  root0 := Elkies28.K28Q038.datum397.root
  root1 := Elkies28.K28Q038.datum398.root
  root2 := Elkies28.K28Q038.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33014, by decide⟩ ⟨33015, by decide⟩ ⟨33016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139137) = [(33014, 2), (33015, 2), (33016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q038.datum397 (mem165 Elkies28.K28Q038.datum397 hm0) ⟨33014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum398 (mem165 Elkies28.K28Q038.datum398 hm1) ⟨33015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q038.datum399 (mem165 Elkies28.K28Q038.datum399 hm2) ⟨33016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139137

namespace Row139138
local instance : Fact (Nat.Prime 390493) := ⟨Elkies28.K28Q039.datum006.prime⟩
noncomputable def split : SplitData 390493 where
  t0 := Elkies28.K28Q039.datum006.translatedRoot
  t1 := Elkies28.K28Q039.datum007.translatedRoot
  t2 := Elkies28.K28Q039.datum008.translatedRoot
  exponent := Elkies28.K28Q039.datum006.exponent
  root0 := Elkies28.K28Q039.datum006.root
  root1 := Elkies28.K28Q039.datum007.root
  root2 := Elkies28.K28Q039.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33023, by decide⟩ ⟨33024, by decide⟩ ⟨33025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139138) = [(33023, 2), (33024, 2), (33025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum006 (mem165 Elkies28.K28Q039.datum006 hm0) ⟨33023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum007 (mem165 Elkies28.K28Q039.datum007 hm1) ⟨33024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum008 (mem165 Elkies28.K28Q039.datum008 hm2) ⟨33025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139138

namespace Row139139
local instance : Fact (Nat.Prime 390527) := ⟨Elkies28.K28Q039.datum010.prime⟩
noncomputable def split : SplitData 390527 where
  t0 := Elkies28.K28Q039.datum010.translatedRoot
  t1 := Elkies28.K28Q039.datum011.translatedRoot
  t2 := Elkies28.K28Q039.datum012.translatedRoot
  exponent := Elkies28.K28Q039.datum010.exponent
  root0 := Elkies28.K28Q039.datum010.root
  root1 := Elkies28.K28Q039.datum011.root
  root2 := Elkies28.K28Q039.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33027, by decide⟩ ⟨33028, by decide⟩ ⟨33029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139139) = [(33027, 2), (33028, 2), (33029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum010 (mem165 Elkies28.K28Q039.datum010 hm0) ⟨33027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum011 (mem165 Elkies28.K28Q039.datum011 hm1) ⟨33028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum012 (mem165 Elkies28.K28Q039.datum012 hm2) ⟨33029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139139

namespace Row139140
local instance : Fact (Nat.Prime 390647) := ⟨Elkies28.K28Q039.datum015.prime⟩
noncomputable def split : SplitData 390647 where
  t0 := Elkies28.K28Q039.datum015.translatedRoot
  t1 := Elkies28.K28Q039.datum016.translatedRoot
  t2 := Elkies28.K28Q039.datum017.translatedRoot
  exponent := Elkies28.K28Q039.datum015.exponent
  root0 := Elkies28.K28Q039.datum015.root
  root1 := Elkies28.K28Q039.datum016.root
  root2 := Elkies28.K28Q039.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33032, by decide⟩ ⟨33033, by decide⟩ ⟨33034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139140) = [(33032, 2), (33033, 2), (33034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum015 (mem165 Elkies28.K28Q039.datum015 hm0) ⟨33032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum016 (mem165 Elkies28.K28Q039.datum016 hm1) ⟨33033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum017 (mem165 Elkies28.K28Q039.datum017 hm2) ⟨33034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139140

namespace Row139141
local instance : Fact (Nat.Prime 390673) := ⟨Elkies28.K28Q039.datum019.prime⟩
noncomputable def split : SplitData 390673 where
  t0 := Elkies28.K28Q039.datum019.translatedRoot
  t1 := Elkies28.K28Q039.datum020.translatedRoot
  t2 := Elkies28.K28Q039.datum021.translatedRoot
  exponent := Elkies28.K28Q039.datum019.exponent
  root0 := Elkies28.K28Q039.datum019.root
  root1 := Elkies28.K28Q039.datum020.root
  root2 := Elkies28.K28Q039.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33036, by decide⟩ ⟨33037, by decide⟩ ⟨33038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139141) = [(33036, 2), (33037, 2), (33038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum019 (mem165 Elkies28.K28Q039.datum019 hm0) ⟨33036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum020 (mem165 Elkies28.K28Q039.datum020 hm1) ⟨33037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum021 (mem165 Elkies28.K28Q039.datum021 hm2) ⟨33038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139141

namespace Row139142
local instance : Fact (Nat.Prime 390763) := ⟨Elkies28.K28Q039.datum028.prime⟩
noncomputable def split : SplitData 390763 where
  t0 := Elkies28.K28Q039.datum028.translatedRoot
  t1 := Elkies28.K28Q039.datum029.translatedRoot
  t2 := Elkies28.K28Q039.datum030.translatedRoot
  exponent := Elkies28.K28Q039.datum028.exponent
  root0 := Elkies28.K28Q039.datum028.root
  root1 := Elkies28.K28Q039.datum029.root
  root2 := Elkies28.K28Q039.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33045, by decide⟩ ⟨33046, by decide⟩ ⟨33047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139142) = [(33045, 2), (33046, 2), (33047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum028 (mem165 Elkies28.K28Q039.datum028 hm0) ⟨33045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum029 (mem165 Elkies28.K28Q039.datum029 hm1) ⟨33046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum030 (mem165 Elkies28.K28Q039.datum030 hm2) ⟨33047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139142

namespace Row139143
local instance : Fact (Nat.Prime 390781) := ⟨Elkies28.K28Q039.datum031.prime⟩
noncomputable def split : SplitData 390781 where
  t0 := Elkies28.K28Q039.datum031.translatedRoot
  t1 := Elkies28.K28Q039.datum032.translatedRoot
  t2 := Elkies28.K28Q039.datum033.translatedRoot
  exponent := Elkies28.K28Q039.datum031.exponent
  root0 := Elkies28.K28Q039.datum031.root
  root1 := Elkies28.K28Q039.datum032.root
  root2 := Elkies28.K28Q039.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33048, by decide⟩ ⟨33049, by decide⟩ ⟨33050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139143) = [(33048, 2), (33049, 2), (33050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum031 (mem165 Elkies28.K28Q039.datum031 hm0) ⟨33048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum032 (mem165 Elkies28.K28Q039.datum032 hm1) ⟨33049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum033 (mem165 Elkies28.K28Q039.datum033 hm2) ⟨33050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139143

namespace Row139144
local instance : Fact (Nat.Prime 390821) := ⟨Elkies28.K28Q039.datum035.prime⟩
noncomputable def split : SplitData 390821 where
  t0 := Elkies28.K28Q039.datum035.translatedRoot
  t1 := Elkies28.K28Q039.datum036.translatedRoot
  t2 := Elkies28.K28Q039.datum037.translatedRoot
  exponent := Elkies28.K28Q039.datum035.exponent
  root0 := Elkies28.K28Q039.datum035.root
  root1 := Elkies28.K28Q039.datum036.root
  root2 := Elkies28.K28Q039.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33052, by decide⟩ ⟨33053, by decide⟩ ⟨33054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139144) = [(33052, 2), (33053, 2), (33054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum035 (mem165 Elkies28.K28Q039.datum035 hm0) ⟨33052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum036 (mem165 Elkies28.K28Q039.datum036 hm1) ⟨33053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum037 (mem165 Elkies28.K28Q039.datum037 hm2) ⟨33054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139144

namespace Row139145
local instance : Fact (Nat.Prime 390851) := ⟨Elkies28.K28Q039.datum038.prime⟩
noncomputable def split : SplitData 390851 where
  t0 := Elkies28.K28Q039.datum038.translatedRoot
  t1 := Elkies28.K28Q039.datum039.translatedRoot
  t2 := Elkies28.K28Q039.datum040.translatedRoot
  exponent := Elkies28.K28Q039.datum038.exponent
  root0 := Elkies28.K28Q039.datum038.root
  root1 := Elkies28.K28Q039.datum039.root
  root2 := Elkies28.K28Q039.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33055, by decide⟩ ⟨33056, by decide⟩ ⟨33057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139145) = [(33055, 2), (33056, 2), (33057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum038 (mem165 Elkies28.K28Q039.datum038 hm0) ⟨33055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum039 (mem165 Elkies28.K28Q039.datum039 hm1) ⟨33056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum040 (mem165 Elkies28.K28Q039.datum040 hm2) ⟨33057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139145

namespace Row139146
local instance : Fact (Nat.Prime 391021) := ⟨Elkies28.K28Q039.datum046.prime⟩
noncomputable def split : SplitData 391021 where
  t0 := Elkies28.K28Q039.datum046.translatedRoot
  t1 := Elkies28.K28Q039.datum047.translatedRoot
  t2 := Elkies28.K28Q039.datum048.translatedRoot
  exponent := Elkies28.K28Q039.datum046.exponent
  root0 := Elkies28.K28Q039.datum046.root
  root1 := Elkies28.K28Q039.datum047.root
  root2 := Elkies28.K28Q039.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33063, by decide⟩ ⟨33064, by decide⟩ ⟨33065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139146) = [(33063, 2), (33064, 2), (33065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum046 (mem165 Elkies28.K28Q039.datum046 hm0) ⟨33063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum047 (mem165 Elkies28.K28Q039.datum047 hm1) ⟨33064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum048 (mem165 Elkies28.K28Q039.datum048 hm2) ⟨33065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139146

namespace Row139147
local instance : Fact (Nat.Prime 391049) := ⟨Elkies28.K28Q039.datum050.prime⟩
noncomputable def split : SplitData 391049 where
  t0 := Elkies28.K28Q039.datum050.translatedRoot
  t1 := Elkies28.K28Q039.datum051.translatedRoot
  t2 := Elkies28.K28Q039.datum052.translatedRoot
  exponent := Elkies28.K28Q039.datum050.exponent
  root0 := Elkies28.K28Q039.datum050.root
  root1 := Elkies28.K28Q039.datum051.root
  root2 := Elkies28.K28Q039.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33067, by decide⟩ ⟨33068, by decide⟩ ⟨33069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139147) = [(33067, 2), (33068, 2), (33069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum050 (mem165 Elkies28.K28Q039.datum050 hm0) ⟨33067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum051 (mem165 Elkies28.K28Q039.datum051 hm1) ⟨33068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum052 (mem165 Elkies28.K28Q039.datum052 hm2) ⟨33069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139147

def part000 : List (Fin 149155) := [rowFin 139048, rowFin 139049, rowFin 139050, rowFin 139051, rowFin 139052, rowFin 139053, rowFin 139054, rowFin 139055, rowFin 139056, rowFin 139057]

def part001 : List (Fin 149155) := [rowFin 139058, rowFin 139059, rowFin 139060, rowFin 139061, rowFin 139062, rowFin 139063, rowFin 139064, rowFin 139065, rowFin 139066, rowFin 139067]

def part002 : List (Fin 149155) := [rowFin 139068, rowFin 139069, rowFin 139070, rowFin 139071, rowFin 139072, rowFin 139073, rowFin 139074, rowFin 139075, rowFin 139076, rowFin 139077]

def part003 : List (Fin 149155) := [rowFin 139078, rowFin 139079, rowFin 139080, rowFin 139081, rowFin 139082, rowFin 139083, rowFin 139084, rowFin 139085, rowFin 139086, rowFin 139087]

def part004 : List (Fin 149155) := [rowFin 139088, rowFin 139089, rowFin 139090, rowFin 139091, rowFin 139092, rowFin 139093, rowFin 139094, rowFin 139095, rowFin 139096, rowFin 139097]

def part005 : List (Fin 149155) := [rowFin 139098, rowFin 139099, rowFin 139100, rowFin 139101, rowFin 139102, rowFin 139103, rowFin 139104, rowFin 139105, rowFin 139106, rowFin 139107]

def part006 : List (Fin 149155) := [rowFin 139108, rowFin 139109, rowFin 139110, rowFin 139111, rowFin 139112, rowFin 139113, rowFin 139114, rowFin 139115, rowFin 139116, rowFin 139117]

def part007 : List (Fin 149155) := [rowFin 139118, rowFin 139119, rowFin 139120, rowFin 139121, rowFin 139122, rowFin 139123, rowFin 139124, rowFin 139125, rowFin 139126, rowFin 139127]

def part008 : List (Fin 149155) := [rowFin 139128, rowFin 139129, rowFin 139130, rowFin 139131, rowFin 139132, rowFin 139133, rowFin 139134, rowFin 139135, rowFin 139136, rowFin 139137]

def part009 : List (Fin 149155) := [rowFin 139138, rowFin 139139, rowFin 139140, rowFin 139141, rowFin 139142, rowFin 139143, rowFin 139144, rowFin 139145, rowFin 139146, rowFin 139147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139048.done (And.intro Row139049.done (And.intro Row139050.done (And.intro Row139051.done (And.intro Row139052.done (And.intro Row139053.done (And.intro Row139054.done (And.intro Row139055.done (And.intro Row139056.done (Row139057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139058.done (And.intro Row139059.done (And.intro Row139060.done (And.intro Row139061.done (And.intro Row139062.done (And.intro Row139063.done (And.intro Row139064.done (And.intro Row139065.done (And.intro Row139066.done (Row139067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139068.done (And.intro Row139069.done (And.intro Row139070.done (And.intro Row139071.done (And.intro Row139072.done (And.intro Row139073.done (And.intro Row139074.done (And.intro Row139075.done (And.intro Row139076.done (Row139077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139078.done (And.intro Row139079.done (And.intro Row139080.done (And.intro Row139081.done (And.intro Row139082.done (And.intro Row139083.done (And.intro Row139084.done (And.intro Row139085.done (And.intro Row139086.done (Row139087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139088.done (And.intro Row139089.done (And.intro Row139090.done (And.intro Row139091.done (And.intro Row139092.done (And.intro Row139093.done (And.intro Row139094.done (And.intro Row139095.done (And.intro Row139096.done (Row139097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139098.done (And.intro Row139099.done (And.intro Row139100.done (And.intro Row139101.done (And.intro Row139102.done (And.intro Row139103.done (And.intro Row139104.done (And.intro Row139105.done (And.intro Row139106.done (Row139107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139108.done (And.intro Row139109.done (And.intro Row139110.done (And.intro Row139111.done (And.intro Row139112.done (And.intro Row139113.done (And.intro Row139114.done (And.intro Row139115.done (And.intro Row139116.done (Row139117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139118.done (And.intro Row139119.done (And.intro Row139120.done (And.intro Row139121.done (And.intro Row139122.done (And.intro Row139123.done (And.intro Row139124.done (And.intro Row139125.done (And.intro Row139126.done (Row139127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139128.done (And.intro Row139129.done (And.intro Row139130.done (And.intro Row139131.done (And.intro Row139132.done (And.intro Row139133.done (And.intro Row139134.done (And.intro Row139135.done (And.intro Row139136.done (Row139137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139138.done (And.intro Row139139.done (And.intro Row139140.done (And.intro Row139141.done (And.intro Row139142.done (And.intro Row139143.done (And.intro Row139144.done (And.intro Row139145.done (And.intro Row139146.done (Row139147.done)))))))))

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
end Elkies28.ScalarShards.G055
