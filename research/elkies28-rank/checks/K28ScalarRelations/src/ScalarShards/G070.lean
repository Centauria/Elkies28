import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q059
import roots.K28Q060
import roots.K28Q061

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G070
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem206 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C206.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem207 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C207.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))

private lemma mem208 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C208.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem209 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C209.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row140548
local instance : Fact (Nat.Prime 497659) := ⟨Elkies28.K28Q059.datum242.prime⟩
noncomputable def split : SplitData 497659 where
  t0 := Elkies28.K28Q059.datum242.translatedRoot
  t1 := Elkies28.K28Q059.datum243.translatedRoot
  t2 := Elkies28.K28Q059.datum244.translatedRoot
  exponent := Elkies28.K28Q059.datum242.exponent
  root0 := Elkies28.K28Q059.datum242.root
  root1 := Elkies28.K28Q059.datum243.root
  root2 := Elkies28.K28Q059.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41259, by decide⟩ ⟨41260, by decide⟩ ⟨41261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140548) = [(41259, 2), (41260, 2), (41261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum242 (mem206 Elkies28.K28Q059.datum242 hm0) ⟨41259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum243 (mem206 Elkies28.K28Q059.datum243 hm1) ⟨41260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum244 (mem206 Elkies28.K28Q059.datum244 hm2) ⟨41261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140548

namespace Row140549
local instance : Fact (Nat.Prime 497671) := ⟨Elkies28.K28Q059.datum246.prime⟩
noncomputable def split : SplitData 497671 where
  t0 := Elkies28.K28Q059.datum246.translatedRoot
  t1 := Elkies28.K28Q059.datum247.translatedRoot
  t2 := Elkies28.K28Q059.datum248.translatedRoot
  exponent := Elkies28.K28Q059.datum246.exponent
  root0 := Elkies28.K28Q059.datum246.root
  root1 := Elkies28.K28Q059.datum247.root
  root2 := Elkies28.K28Q059.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41263, by decide⟩ ⟨41264, by decide⟩ ⟨41265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140549) = [(41263, 2), (41264, 2), (41265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum246 (mem206 Elkies28.K28Q059.datum246 hm0) ⟨41263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum247 (mem206 Elkies28.K28Q059.datum247 hm1) ⟨41264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum248 (mem206 Elkies28.K28Q059.datum248 hm2) ⟨41265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140549

namespace Row140550
local instance : Fact (Nat.Prime 497737) := ⟨Elkies28.K28Q059.datum255.prime⟩
noncomputable def split : SplitData 497737 where
  t0 := Elkies28.K28Q059.datum255.translatedRoot
  t1 := Elkies28.K28Q059.datum256.translatedRoot
  t2 := Elkies28.K28Q059.datum257.translatedRoot
  exponent := Elkies28.K28Q059.datum255.exponent
  root0 := Elkies28.K28Q059.datum255.root
  root1 := Elkies28.K28Q059.datum256.root
  root2 := Elkies28.K28Q059.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41272, by decide⟩ ⟨41273, by decide⟩ ⟨41274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140550) = [(41272, 2), (41273, 2), (41274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum255 (mem206 Elkies28.K28Q059.datum255 hm0) ⟨41272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum256 (mem206 Elkies28.K28Q059.datum256 hm1) ⟨41273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum257 (mem206 Elkies28.K28Q059.datum257 hm2) ⟨41274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140550

namespace Row140551
local instance : Fact (Nat.Prime 497839) := ⟨Elkies28.K28Q059.datum260.prime⟩
noncomputable def split : SplitData 497839 where
  t0 := Elkies28.K28Q059.datum260.translatedRoot
  t1 := Elkies28.K28Q059.datum261.translatedRoot
  t2 := Elkies28.K28Q059.datum262.translatedRoot
  exponent := Elkies28.K28Q059.datum260.exponent
  root0 := Elkies28.K28Q059.datum260.root
  root1 := Elkies28.K28Q059.datum261.root
  root2 := Elkies28.K28Q059.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41277, by decide⟩ ⟨41278, by decide⟩ ⟨41279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140551) = [(41277, 2), (41278, 2), (41279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum260 (mem206 Elkies28.K28Q059.datum260 hm0) ⟨41277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum261 (mem206 Elkies28.K28Q059.datum261 hm1) ⟨41278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum262 (mem206 Elkies28.K28Q059.datum262 hm2) ⟨41279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140551

namespace Row140552
local instance : Fact (Nat.Prime 497899) := ⟨Elkies28.K28Q059.datum266.prime⟩
noncomputable def split : SplitData 497899 where
  t0 := Elkies28.K28Q059.datum266.translatedRoot
  t1 := Elkies28.K28Q059.datum267.translatedRoot
  t2 := Elkies28.K28Q059.datum268.translatedRoot
  exponent := Elkies28.K28Q059.datum266.exponent
  root0 := Elkies28.K28Q059.datum266.root
  root1 := Elkies28.K28Q059.datum267.root
  root2 := Elkies28.K28Q059.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41283, by decide⟩ ⟨41284, by decide⟩ ⟨41285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140552) = [(41283, 2), (41284, 2), (41285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum266 (mem206 Elkies28.K28Q059.datum266 hm0) ⟨41283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum267 (mem206 Elkies28.K28Q059.datum267 hm1) ⟨41284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum268 (mem206 Elkies28.K28Q059.datum268 hm2) ⟨41285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140552

namespace Row140553
local instance : Fact (Nat.Prime 497993) := ⟨Elkies28.K28Q059.datum274.prime⟩
noncomputable def split : SplitData 497993 where
  t0 := Elkies28.K28Q059.datum274.translatedRoot
  t1 := Elkies28.K28Q059.datum275.translatedRoot
  t2 := Elkies28.K28Q059.datum276.translatedRoot
  exponent := Elkies28.K28Q059.datum274.exponent
  root0 := Elkies28.K28Q059.datum274.root
  root1 := Elkies28.K28Q059.datum275.root
  root2 := Elkies28.K28Q059.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41291, by decide⟩ ⟨41292, by decide⟩ ⟨41293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140553) = [(41291, 2), (41292, 2), (41293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum274 (mem206 Elkies28.K28Q059.datum274 hm0) ⟨41291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum275 (mem206 Elkies28.K28Q059.datum275 hm1) ⟨41292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum276 (mem206 Elkies28.K28Q059.datum276 hm2) ⟨41293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140553

namespace Row140554
local instance : Fact (Nat.Prime 498163) := ⟨Elkies28.K28Q059.datum281.prime⟩
noncomputable def split : SplitData 498163 where
  t0 := Elkies28.K28Q059.datum281.translatedRoot
  t1 := Elkies28.K28Q059.datum282.translatedRoot
  t2 := Elkies28.K28Q059.datum283.translatedRoot
  exponent := Elkies28.K28Q059.datum281.exponent
  root0 := Elkies28.K28Q059.datum281.root
  root1 := Elkies28.K28Q059.datum282.root
  root2 := Elkies28.K28Q059.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41298, by decide⟩ ⟨41299, by decide⟩ ⟨41300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140554) = [(41298, 2), (41299, 2), (41300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum281 (mem206 Elkies28.K28Q059.datum281 hm0) ⟨41298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum282 (mem206 Elkies28.K28Q059.datum282 hm1) ⟨41299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum283 (mem206 Elkies28.K28Q059.datum283 hm2) ⟨41300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140554

namespace Row140555
local instance : Fact (Nat.Prime 498271) := ⟨Elkies28.K28Q059.datum287.prime⟩
noncomputable def split : SplitData 498271 where
  t0 := Elkies28.K28Q059.datum287.translatedRoot
  t1 := Elkies28.K28Q059.datum288.translatedRoot
  t2 := Elkies28.K28Q059.datum289.translatedRoot
  exponent := Elkies28.K28Q059.datum287.exponent
  root0 := Elkies28.K28Q059.datum287.root
  root1 := Elkies28.K28Q059.datum288.root
  root2 := Elkies28.K28Q059.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41304, by decide⟩ ⟨41305, by decide⟩ ⟨41306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140555) = [(41304, 2), (41305, 2), (41306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum287 (mem206 Elkies28.K28Q059.datum287 hm0) ⟨41304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum288 (mem206 Elkies28.K28Q059.datum288 hm1) ⟨41305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum289 (mem206 Elkies28.K28Q059.datum289 hm2) ⟨41306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140555

namespace Row140556
local instance : Fact (Nat.Prime 498343) := ⟨Elkies28.K28Q059.datum291.prime⟩
noncomputable def split : SplitData 498343 where
  t0 := Elkies28.K28Q059.datum291.translatedRoot
  t1 := Elkies28.K28Q059.datum292.translatedRoot
  t2 := Elkies28.K28Q059.datum293.translatedRoot
  exponent := Elkies28.K28Q059.datum291.exponent
  root0 := Elkies28.K28Q059.datum291.root
  root1 := Elkies28.K28Q059.datum292.root
  root2 := Elkies28.K28Q059.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41308, by decide⟩ ⟨41309, by decide⟩ ⟨41310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140556) = [(41308, 2), (41309, 2), (41310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum291 (mem206 Elkies28.K28Q059.datum291 hm0) ⟨41308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum292 (mem206 Elkies28.K28Q059.datum292 hm1) ⟨41309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum293 (mem206 Elkies28.K28Q059.datum293 hm2) ⟨41310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140556

namespace Row140557
local instance : Fact (Nat.Prime 498391) := ⟨Elkies28.K28Q059.datum295.prime⟩
noncomputable def split : SplitData 498391 where
  t0 := Elkies28.K28Q059.datum295.translatedRoot
  t1 := Elkies28.K28Q059.datum296.translatedRoot
  t2 := Elkies28.K28Q059.datum297.translatedRoot
  exponent := Elkies28.K28Q059.datum295.exponent
  root0 := Elkies28.K28Q059.datum295.root
  root1 := Elkies28.K28Q059.datum296.root
  root2 := Elkies28.K28Q059.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41312, by decide⟩ ⟨41313, by decide⟩ ⟨41314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140557) = [(41312, 2), (41313, 2), (41314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum295 (mem206 Elkies28.K28Q059.datum295 hm0) ⟨41312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum296 (mem206 Elkies28.K28Q059.datum296 hm1) ⟨41313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum297 (mem206 Elkies28.K28Q059.datum297 hm2) ⟨41314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140557

namespace Row140558
local instance : Fact (Nat.Prime 498467) := ⟨Elkies28.K28Q059.datum300.prime⟩
noncomputable def split : SplitData 498467 where
  t0 := Elkies28.K28Q059.datum300.translatedRoot
  t1 := Elkies28.K28Q059.datum301.translatedRoot
  t2 := Elkies28.K28Q059.datum302.translatedRoot
  exponent := Elkies28.K28Q059.datum300.exponent
  root0 := Elkies28.K28Q059.datum300.root
  root1 := Elkies28.K28Q059.datum301.root
  root2 := Elkies28.K28Q059.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41317, by decide⟩ ⟨41318, by decide⟩ ⟨41319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140558) = [(41317, 2), (41318, 2), (41319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum300 (mem206 Elkies28.K28Q059.datum300 hm0) ⟨41317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum301 (mem206 Elkies28.K28Q059.datum301 hm1) ⟨41318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum302 (mem206 Elkies28.K28Q059.datum302 hm2) ⟨41319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140558

namespace Row140559
local instance : Fact (Nat.Prime 498469) := ⟨Elkies28.K28Q059.datum303.prime⟩
noncomputable def split : SplitData 498469 where
  t0 := Elkies28.K28Q059.datum303.translatedRoot
  t1 := Elkies28.K28Q059.datum304.translatedRoot
  t2 := Elkies28.K28Q059.datum305.translatedRoot
  exponent := Elkies28.K28Q059.datum303.exponent
  root0 := Elkies28.K28Q059.datum303.root
  root1 := Elkies28.K28Q059.datum304.root
  root2 := Elkies28.K28Q059.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41320, by decide⟩ ⟨41321, by decide⟩ ⟨41322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140559) = [(41320, 2), (41321, 2), (41322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum303 (mem206 Elkies28.K28Q059.datum303 hm0) ⟨41320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum304 (mem206 Elkies28.K28Q059.datum304 hm1) ⟨41321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum305 (mem206 Elkies28.K28Q059.datum305 hm2) ⟨41322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140559

namespace Row140560
local instance : Fact (Nat.Prime 498653) := ⟨Elkies28.K28Q059.datum312.prime⟩
noncomputable def split : SplitData 498653 where
  t0 := Elkies28.K28Q059.datum312.translatedRoot
  t1 := Elkies28.K28Q059.datum313.translatedRoot
  t2 := Elkies28.K28Q059.datum314.translatedRoot
  exponent := Elkies28.K28Q059.datum312.exponent
  root0 := Elkies28.K28Q059.datum312.root
  root1 := Elkies28.K28Q059.datum313.root
  root2 := Elkies28.K28Q059.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41329, by decide⟩ ⟨41330, by decide⟩ ⟨41331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140560) = [(41329, 2), (41330, 2), (41331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum312 (mem206 Elkies28.K28Q059.datum312 hm0) ⟨41329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum313 (mem206 Elkies28.K28Q059.datum313 hm1) ⟨41330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum314 (mem206 Elkies28.K28Q059.datum314 hm2) ⟨41331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140560

namespace Row140561
local instance : Fact (Nat.Prime 498679) := ⟨Elkies28.K28Q059.datum315.prime⟩
noncomputable def split : SplitData 498679 where
  t0 := Elkies28.K28Q059.datum315.translatedRoot
  t1 := Elkies28.K28Q059.datum316.translatedRoot
  t2 := Elkies28.K28Q059.datum317.translatedRoot
  exponent := Elkies28.K28Q059.datum315.exponent
  root0 := Elkies28.K28Q059.datum315.root
  root1 := Elkies28.K28Q059.datum316.root
  root2 := Elkies28.K28Q059.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41332, by decide⟩ ⟨41333, by decide⟩ ⟨41334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140561) = [(41332, 2), (41333, 2), (41334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum315 (mem206 Elkies28.K28Q059.datum315 hm0) ⟨41332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum316 (mem206 Elkies28.K28Q059.datum316 hm1) ⟨41333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum317 (mem206 Elkies28.K28Q059.datum317 hm2) ⟨41334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140561

namespace Row140562
local instance : Fact (Nat.Prime 498749) := ⟨Elkies28.K28Q059.datum318.prime⟩
noncomputable def split : SplitData 498749 where
  t0 := Elkies28.K28Q059.datum318.translatedRoot
  t1 := Elkies28.K28Q059.datum319.translatedRoot
  t2 := Elkies28.K28Q059.datum320.translatedRoot
  exponent := Elkies28.K28Q059.datum318.exponent
  root0 := Elkies28.K28Q059.datum318.root
  root1 := Elkies28.K28Q059.datum319.root
  root2 := Elkies28.K28Q059.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41335, by decide⟩ ⟨41336, by decide⟩ ⟨41337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140562) = [(41335, 2), (41336, 2), (41337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum318 (mem206 Elkies28.K28Q059.datum318 hm0) ⟨41335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum319 (mem206 Elkies28.K28Q059.datum319 hm1) ⟨41336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum320 (mem206 Elkies28.K28Q059.datum320 hm2) ⟨41337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140562

namespace Row140563
local instance : Fact (Nat.Prime 498833) := ⟨Elkies28.K28Q059.datum325.prime⟩
noncomputable def split : SplitData 498833 where
  t0 := Elkies28.K28Q059.datum325.translatedRoot
  t1 := Elkies28.K28Q059.datum326.translatedRoot
  t2 := Elkies28.K28Q059.datum327.translatedRoot
  exponent := Elkies28.K28Q059.datum325.exponent
  root0 := Elkies28.K28Q059.datum325.root
  root1 := Elkies28.K28Q059.datum326.root
  root2 := Elkies28.K28Q059.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41342, by decide⟩ ⟨41343, by decide⟩ ⟨41344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140563) = [(41342, 2), (41343, 2), (41344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum325 (mem206 Elkies28.K28Q059.datum325 hm0) ⟨41342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum326 (mem206 Elkies28.K28Q059.datum326 hm1) ⟨41343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum327 (mem206 Elkies28.K28Q059.datum327 hm2) ⟨41344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140563

namespace Row140564
local instance : Fact (Nat.Prime 499129) := ⟨Elkies28.K28Q059.datum341.prime⟩
noncomputable def split : SplitData 499129 where
  t0 := Elkies28.K28Q059.datum341.translatedRoot
  t1 := Elkies28.K28Q059.datum342.translatedRoot
  t2 := Elkies28.K28Q059.datum343.translatedRoot
  exponent := Elkies28.K28Q059.datum341.exponent
  root0 := Elkies28.K28Q059.datum341.root
  root1 := Elkies28.K28Q059.datum342.root
  root2 := Elkies28.K28Q059.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41358, by decide⟩ ⟨41359, by decide⟩ ⟨41360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140564) = [(41358, 2), (41359, 2), (41360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum341 (mem206 Elkies28.K28Q059.datum341 hm0) ⟨41358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum342 (mem206 Elkies28.K28Q059.datum342 hm1) ⟨41359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum343 (mem206 Elkies28.K28Q059.datum343 hm2) ⟨41360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140564

namespace Row140565
local instance : Fact (Nat.Prime 499133) := ⟨Elkies28.K28Q059.datum344.prime⟩
noncomputable def split : SplitData 499133 where
  t0 := Elkies28.K28Q059.datum344.translatedRoot
  t1 := Elkies28.K28Q059.datum345.translatedRoot
  t2 := Elkies28.K28Q059.datum346.translatedRoot
  exponent := Elkies28.K28Q059.datum344.exponent
  root0 := Elkies28.K28Q059.datum344.root
  root1 := Elkies28.K28Q059.datum345.root
  root2 := Elkies28.K28Q059.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41361, by decide⟩ ⟨41362, by decide⟩ ⟨41363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140565) = [(41361, 2), (41362, 2), (41363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum344 (mem206 Elkies28.K28Q059.datum344 hm0) ⟨41361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum345 (mem206 Elkies28.K28Q059.datum345 hm1) ⟨41362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum346 (mem206 Elkies28.K28Q059.datum346 hm2) ⟨41363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140565

namespace Row140566
local instance : Fact (Nat.Prime 499139) := ⟨Elkies28.K28Q059.datum347.prime⟩
noncomputable def split : SplitData 499139 where
  t0 := Elkies28.K28Q059.datum347.translatedRoot
  t1 := Elkies28.K28Q059.datum348.translatedRoot
  t2 := Elkies28.K28Q059.datum349.translatedRoot
  exponent := Elkies28.K28Q059.datum347.exponent
  root0 := Elkies28.K28Q059.datum347.root
  root1 := Elkies28.K28Q059.datum348.root
  root2 := Elkies28.K28Q059.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41364, by decide⟩ ⟨41365, by decide⟩ ⟨41366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140566) = [(41364, 2), (41365, 2), (41366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum347 (mem206 Elkies28.K28Q059.datum347 hm0) ⟨41364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum348 (mem206 Elkies28.K28Q059.datum348 hm1) ⟨41365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum349 (mem206 Elkies28.K28Q059.datum349 hm2) ⟨41366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140566

namespace Row140567
local instance : Fact (Nat.Prime 499141) := ⟨Elkies28.K28Q059.datum350.prime⟩
noncomputable def split : SplitData 499141 where
  t0 := Elkies28.K28Q059.datum350.translatedRoot
  t1 := Elkies28.K28Q059.datum351.translatedRoot
  t2 := Elkies28.K28Q059.datum352.translatedRoot
  exponent := Elkies28.K28Q059.datum350.exponent
  root0 := Elkies28.K28Q059.datum350.root
  root1 := Elkies28.K28Q059.datum351.root
  root2 := Elkies28.K28Q059.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41367, by decide⟩ ⟨41368, by decide⟩ ⟨41369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140567) = [(41367, 2), (41368, 2), (41369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum350 (mem206 Elkies28.K28Q059.datum350 hm0) ⟨41367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum351 (mem206 Elkies28.K28Q059.datum351 hm1) ⟨41368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum352 (mem206 Elkies28.K28Q059.datum352 hm2) ⟨41369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140567

namespace Row140568
local instance : Fact (Nat.Prime 499151) := ⟨Elkies28.K28Q059.datum353.prime⟩
noncomputable def split : SplitData 499151 where
  t0 := Elkies28.K28Q059.datum353.translatedRoot
  t1 := Elkies28.K28Q059.datum354.translatedRoot
  t2 := Elkies28.K28Q059.datum355.translatedRoot
  exponent := Elkies28.K28Q059.datum353.exponent
  root0 := Elkies28.K28Q059.datum353.root
  root1 := Elkies28.K28Q059.datum354.root
  root2 := Elkies28.K28Q059.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41370, by decide⟩ ⟨41371, by decide⟩ ⟨41372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140568) = [(41370, 2), (41371, 2), (41372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum353 (mem206 Elkies28.K28Q059.datum353 hm0) ⟨41370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum354 (mem206 Elkies28.K28Q059.datum354 hm1) ⟨41371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum355 (mem206 Elkies28.K28Q059.datum355 hm2) ⟨41372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140568

namespace Row140569
local instance : Fact (Nat.Prime 499229) := ⟨Elkies28.K28Q059.datum358.prime⟩
noncomputable def split : SplitData 499229 where
  t0 := Elkies28.K28Q059.datum358.translatedRoot
  t1 := Elkies28.K28Q059.datum359.translatedRoot
  t2 := Elkies28.K28Q059.datum360.translatedRoot
  exponent := Elkies28.K28Q059.datum358.exponent
  root0 := Elkies28.K28Q059.datum358.root
  root1 := Elkies28.K28Q059.datum359.root
  root2 := Elkies28.K28Q059.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41375, by decide⟩ ⟨41376, by decide⟩ ⟨41377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140569) = [(41375, 2), (41376, 2), (41377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum358 (mem206 Elkies28.K28Q059.datum358 hm0) ⟨41375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum359 (mem206 Elkies28.K28Q059.datum359 hm1) ⟨41376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum360 (mem206 Elkies28.K28Q059.datum360 hm2) ⟨41377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140569

namespace Row140570
local instance : Fact (Nat.Prime 499267) := ⟨Elkies28.K28Q059.datum362.prime⟩
noncomputable def split : SplitData 499267 where
  t0 := Elkies28.K28Q059.datum362.translatedRoot
  t1 := Elkies28.K28Q059.datum363.translatedRoot
  t2 := Elkies28.K28Q059.datum364.translatedRoot
  exponent := Elkies28.K28Q059.datum362.exponent
  root0 := Elkies28.K28Q059.datum362.root
  root1 := Elkies28.K28Q059.datum363.root
  root2 := Elkies28.K28Q059.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41379, by decide⟩ ⟨41380, by decide⟩ ⟨41381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140570) = [(41379, 2), (41380, 2), (41381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum362 (mem206 Elkies28.K28Q059.datum362 hm0) ⟨41379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum363 (mem206 Elkies28.K28Q059.datum363 hm1) ⟨41380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum364 (mem206 Elkies28.K28Q059.datum364 hm2) ⟨41381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140570

namespace Row140571
local instance : Fact (Nat.Prime 499361) := ⟨Elkies28.K28Q059.datum368.prime⟩
noncomputable def split : SplitData 499361 where
  t0 := Elkies28.K28Q059.datum368.translatedRoot
  t1 := Elkies28.K28Q059.datum369.translatedRoot
  t2 := Elkies28.K28Q059.datum370.translatedRoot
  exponent := Elkies28.K28Q059.datum368.exponent
  root0 := Elkies28.K28Q059.datum368.root
  root1 := Elkies28.K28Q059.datum369.root
  root2 := Elkies28.K28Q059.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41385, by decide⟩ ⟨41386, by decide⟩ ⟨41387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140571) = [(41385, 2), (41386, 2), (41387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum368 (mem206 Elkies28.K28Q059.datum368 hm0) ⟨41385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum369 (mem206 Elkies28.K28Q059.datum369 hm1) ⟨41386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum370 (mem206 Elkies28.K28Q059.datum370 hm2) ⟨41387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140571

namespace Row140572
local instance : Fact (Nat.Prime 499571) := ⟨Elkies28.K28Q059.datum383.prime⟩
noncomputable def split : SplitData 499571 where
  t0 := Elkies28.K28Q059.datum383.translatedRoot
  t1 := Elkies28.K28Q059.datum384.translatedRoot
  t2 := Elkies28.K28Q059.datum385.translatedRoot
  exponent := Elkies28.K28Q059.datum383.exponent
  root0 := Elkies28.K28Q059.datum383.root
  root1 := Elkies28.K28Q059.datum384.root
  root2 := Elkies28.K28Q059.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41400, by decide⟩ ⟨41401, by decide⟩ ⟨41402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140572) = [(41400, 2), (41401, 2), (41402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum383 (mem207 Elkies28.K28Q059.datum383 hm0) ⟨41400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum384 (mem207 Elkies28.K28Q059.datum384 hm1) ⟨41401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum385 (mem207 Elkies28.K28Q059.datum385 hm2) ⟨41402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140572

namespace Row140573
local instance : Fact (Nat.Prime 499637) := ⟨Elkies28.K28Q059.datum390.prime⟩
noncomputable def split : SplitData 499637 where
  t0 := Elkies28.K28Q059.datum390.translatedRoot
  t1 := Elkies28.K28Q059.datum391.translatedRoot
  t2 := Elkies28.K28Q059.datum392.translatedRoot
  exponent := Elkies28.K28Q059.datum390.exponent
  root0 := Elkies28.K28Q059.datum390.root
  root1 := Elkies28.K28Q059.datum391.root
  root2 := Elkies28.K28Q059.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41407, by decide⟩ ⟨41408, by decide⟩ ⟨41409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140573) = [(41407, 2), (41408, 2), (41409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum390 (mem207 Elkies28.K28Q059.datum390 hm0) ⟨41407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum391 (mem207 Elkies28.K28Q059.datum391 hm1) ⟨41408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum392 (mem207 Elkies28.K28Q059.datum392 hm2) ⟨41409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140573

namespace Row140574
local instance : Fact (Nat.Prime 499879) := ⟨Elkies28.K28Q060.datum007.prime⟩
noncomputable def split : SplitData 499879 where
  t0 := Elkies28.K28Q060.datum007.translatedRoot
  t1 := Elkies28.K28Q060.datum008.translatedRoot
  t2 := Elkies28.K28Q060.datum009.translatedRoot
  exponent := Elkies28.K28Q060.datum007.exponent
  root0 := Elkies28.K28Q060.datum007.root
  root1 := Elkies28.K28Q060.datum008.root
  root2 := Elkies28.K28Q060.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41424, by decide⟩ ⟨41425, by decide⟩ ⟨41426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140574) = [(41424, 2), (41425, 2), (41426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum007 (mem207 Elkies28.K28Q060.datum007 hm0) ⟨41424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum008 (mem207 Elkies28.K28Q060.datum008 hm1) ⟨41425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum009 (mem207 Elkies28.K28Q060.datum009 hm2) ⟨41426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140574

namespace Row140575
local instance : Fact (Nat.Prime 500209) := ⟨Elkies28.K28Q060.datum023.prime⟩
noncomputable def split : SplitData 500209 where
  t0 := Elkies28.K28Q060.datum023.translatedRoot
  t1 := Elkies28.K28Q060.datum024.translatedRoot
  t2 := Elkies28.K28Q060.datum025.translatedRoot
  exponent := Elkies28.K28Q060.datum023.exponent
  root0 := Elkies28.K28Q060.datum023.root
  root1 := Elkies28.K28Q060.datum024.root
  root2 := Elkies28.K28Q060.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41440, by decide⟩ ⟨41441, by decide⟩ ⟨41442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140575) = [(41440, 2), (41441, 2), (41442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum023 (mem207 Elkies28.K28Q060.datum023 hm0) ⟨41440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum024 (mem207 Elkies28.K28Q060.datum024 hm1) ⟨41441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum025 (mem207 Elkies28.K28Q060.datum025 hm2) ⟨41442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140575

namespace Row140576
local instance : Fact (Nat.Prime 500389) := ⟨Elkies28.K28Q060.datum030.prime⟩
noncomputable def split : SplitData 500389 where
  t0 := Elkies28.K28Q060.datum030.translatedRoot
  t1 := Elkies28.K28Q060.datum031.translatedRoot
  t2 := Elkies28.K28Q060.datum032.translatedRoot
  exponent := Elkies28.K28Q060.datum030.exponent
  root0 := Elkies28.K28Q060.datum030.root
  root1 := Elkies28.K28Q060.datum031.root
  root2 := Elkies28.K28Q060.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41447, by decide⟩ ⟨41448, by decide⟩ ⟨41449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140576) = [(41447, 2), (41448, 2), (41449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum030 (mem207 Elkies28.K28Q060.datum030 hm0) ⟨41447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum031 (mem207 Elkies28.K28Q060.datum031 hm1) ⟨41448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum032 (mem207 Elkies28.K28Q060.datum032 hm2) ⟨41449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140576

namespace Row140577
local instance : Fact (Nat.Prime 500393) := ⟨Elkies28.K28Q060.datum033.prime⟩
noncomputable def split : SplitData 500393 where
  t0 := Elkies28.K28Q060.datum033.translatedRoot
  t1 := Elkies28.K28Q060.datum034.translatedRoot
  t2 := Elkies28.K28Q060.datum035.translatedRoot
  exponent := Elkies28.K28Q060.datum033.exponent
  root0 := Elkies28.K28Q060.datum033.root
  root1 := Elkies28.K28Q060.datum034.root
  root2 := Elkies28.K28Q060.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41450, by decide⟩ ⟨41451, by decide⟩ ⟨41452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140577) = [(41450, 2), (41451, 2), (41452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum033 (mem207 Elkies28.K28Q060.datum033 hm0) ⟨41450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum034 (mem207 Elkies28.K28Q060.datum034 hm1) ⟨41451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum035 (mem207 Elkies28.K28Q060.datum035 hm2) ⟨41452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140577

namespace Row140578
local instance : Fact (Nat.Prime 500431) := ⟨Elkies28.K28Q060.datum038.prime⟩
noncomputable def split : SplitData 500431 where
  t0 := Elkies28.K28Q060.datum038.translatedRoot
  t1 := Elkies28.K28Q060.datum039.translatedRoot
  t2 := Elkies28.K28Q060.datum040.translatedRoot
  exponent := Elkies28.K28Q060.datum038.exponent
  root0 := Elkies28.K28Q060.datum038.root
  root1 := Elkies28.K28Q060.datum039.root
  root2 := Elkies28.K28Q060.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41455, by decide⟩ ⟨41456, by decide⟩ ⟨41457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140578) = [(41455, 2), (41456, 2), (41457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum038 (mem207 Elkies28.K28Q060.datum038 hm0) ⟨41455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum039 (mem207 Elkies28.K28Q060.datum039 hm1) ⟨41456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum040 (mem207 Elkies28.K28Q060.datum040 hm2) ⟨41457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140578

namespace Row140579
local instance : Fact (Nat.Prime 500443) := ⟨Elkies28.K28Q060.datum041.prime⟩
noncomputable def split : SplitData 500443 where
  t0 := Elkies28.K28Q060.datum041.translatedRoot
  t1 := Elkies28.K28Q060.datum042.translatedRoot
  t2 := Elkies28.K28Q060.datum043.translatedRoot
  exponent := Elkies28.K28Q060.datum041.exponent
  root0 := Elkies28.K28Q060.datum041.root
  root1 := Elkies28.K28Q060.datum042.root
  root2 := Elkies28.K28Q060.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41458, by decide⟩ ⟨41459, by decide⟩ ⟨41460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140579) = [(41458, 2), (41459, 2), (41460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum041 (mem207 Elkies28.K28Q060.datum041 hm0) ⟨41458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum042 (mem207 Elkies28.K28Q060.datum042 hm1) ⟨41459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum043 (mem207 Elkies28.K28Q060.datum043 hm2) ⟨41460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140579

namespace Row140580
local instance : Fact (Nat.Prime 500579) := ⟨Elkies28.K28Q060.datum051.prime⟩
noncomputable def split : SplitData 500579 where
  t0 := Elkies28.K28Q060.datum051.translatedRoot
  t1 := Elkies28.K28Q060.datum052.translatedRoot
  t2 := Elkies28.K28Q060.datum053.translatedRoot
  exponent := Elkies28.K28Q060.datum051.exponent
  root0 := Elkies28.K28Q060.datum051.root
  root1 := Elkies28.K28Q060.datum052.root
  root2 := Elkies28.K28Q060.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41468, by decide⟩ ⟨41469, by decide⟩ ⟨41470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140580) = [(41468, 2), (41469, 2), (41470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum051 (mem207 Elkies28.K28Q060.datum051 hm0) ⟨41468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum052 (mem207 Elkies28.K28Q060.datum052 hm1) ⟨41469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum053 (mem207 Elkies28.K28Q060.datum053 hm2) ⟨41470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140580

namespace Row140581
local instance : Fact (Nat.Prime 500587) := ⟨Elkies28.K28Q060.datum054.prime⟩
noncomputable def split : SplitData 500587 where
  t0 := Elkies28.K28Q060.datum054.translatedRoot
  t1 := Elkies28.K28Q060.datum055.translatedRoot
  t2 := Elkies28.K28Q060.datum056.translatedRoot
  exponent := Elkies28.K28Q060.datum054.exponent
  root0 := Elkies28.K28Q060.datum054.root
  root1 := Elkies28.K28Q060.datum055.root
  root2 := Elkies28.K28Q060.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41471, by decide⟩ ⟨41472, by decide⟩ ⟨41473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140581) = [(41471, 2), (41472, 2), (41473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum054 (mem207 Elkies28.K28Q060.datum054 hm0) ⟨41471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum055 (mem207 Elkies28.K28Q060.datum055 hm1) ⟨41472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum056 (mem207 Elkies28.K28Q060.datum056 hm2) ⟨41473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140581

namespace Row140582
local instance : Fact (Nat.Prime 500729) := ⟨Elkies28.K28Q060.datum064.prime⟩
noncomputable def split : SplitData 500729 where
  t0 := Elkies28.K28Q060.datum064.translatedRoot
  t1 := Elkies28.K28Q060.datum065.translatedRoot
  t2 := Elkies28.K28Q060.datum066.translatedRoot
  exponent := Elkies28.K28Q060.datum064.exponent
  root0 := Elkies28.K28Q060.datum064.root
  root1 := Elkies28.K28Q060.datum065.root
  root2 := Elkies28.K28Q060.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41481, by decide⟩ ⟨41482, by decide⟩ ⟨41483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140582) = [(41481, 2), (41482, 2), (41483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum064 (mem207 Elkies28.K28Q060.datum064 hm0) ⟨41481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum065 (mem207 Elkies28.K28Q060.datum065 hm1) ⟨41482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum066 (mem207 Elkies28.K28Q060.datum066 hm2) ⟨41483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140582

namespace Row140583
local instance : Fact (Nat.Prime 500923) := ⟨Elkies28.K28Q060.datum077.prime⟩
noncomputable def split : SplitData 500923 where
  t0 := Elkies28.K28Q060.datum077.translatedRoot
  t1 := Elkies28.K28Q060.datum078.translatedRoot
  t2 := Elkies28.K28Q060.datum079.translatedRoot
  exponent := Elkies28.K28Q060.datum077.exponent
  root0 := Elkies28.K28Q060.datum077.root
  root1 := Elkies28.K28Q060.datum078.root
  root2 := Elkies28.K28Q060.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41494, by decide⟩ ⟨41495, by decide⟩ ⟨41496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140583) = [(41494, 2), (41495, 2), (41496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum077 (mem207 Elkies28.K28Q060.datum077 hm0) ⟨41494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum078 (mem207 Elkies28.K28Q060.datum078 hm1) ⟨41495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum079 (mem207 Elkies28.K28Q060.datum079 hm2) ⟨41496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140583

namespace Row140584
local instance : Fact (Nat.Prime 500947) := ⟨Elkies28.K28Q060.datum081.prime⟩
noncomputable def split : SplitData 500947 where
  t0 := Elkies28.K28Q060.datum081.translatedRoot
  t1 := Elkies28.K28Q060.datum082.translatedRoot
  t2 := Elkies28.K28Q060.datum083.translatedRoot
  exponent := Elkies28.K28Q060.datum081.exponent
  root0 := Elkies28.K28Q060.datum081.root
  root1 := Elkies28.K28Q060.datum082.root
  root2 := Elkies28.K28Q060.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41498, by decide⟩ ⟨41499, by decide⟩ ⟨41500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140584) = [(41498, 2), (41499, 2), (41500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum081 (mem207 Elkies28.K28Q060.datum081 hm0) ⟨41498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum082 (mem207 Elkies28.K28Q060.datum082 hm1) ⟨41499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum083 (mem207 Elkies28.K28Q060.datum083 hm2) ⟨41500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140584

namespace Row140585
local instance : Fact (Nat.Prime 500953) := ⟨Elkies28.K28Q060.datum084.prime⟩
noncomputable def split : SplitData 500953 where
  t0 := Elkies28.K28Q060.datum084.translatedRoot
  t1 := Elkies28.K28Q060.datum085.translatedRoot
  t2 := Elkies28.K28Q060.datum086.translatedRoot
  exponent := Elkies28.K28Q060.datum084.exponent
  root0 := Elkies28.K28Q060.datum084.root
  root1 := Elkies28.K28Q060.datum085.root
  root2 := Elkies28.K28Q060.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41501, by decide⟩ ⟨41502, by decide⟩ ⟨41503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140585) = [(41501, 2), (41502, 2), (41503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum084 (mem207 Elkies28.K28Q060.datum084 hm0) ⟨41501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum085 (mem207 Elkies28.K28Q060.datum085 hm1) ⟨41502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum086 (mem207 Elkies28.K28Q060.datum086 hm2) ⟨41503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140585

namespace Row140586
local instance : Fact (Nat.Prime 501077) := ⟨Elkies28.K28Q060.datum091.prime⟩
noncomputable def split : SplitData 501077 where
  t0 := Elkies28.K28Q060.datum091.translatedRoot
  t1 := Elkies28.K28Q060.datum092.translatedRoot
  t2 := Elkies28.K28Q060.datum093.translatedRoot
  exponent := Elkies28.K28Q060.datum091.exponent
  root0 := Elkies28.K28Q060.datum091.root
  root1 := Elkies28.K28Q060.datum092.root
  root2 := Elkies28.K28Q060.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41508, by decide⟩ ⟨41509, by decide⟩ ⟨41510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140586) = [(41508, 2), (41509, 2), (41510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum091 (mem207 Elkies28.K28Q060.datum091 hm0) ⟨41508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum092 (mem207 Elkies28.K28Q060.datum092 hm1) ⟨41509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum093 (mem207 Elkies28.K28Q060.datum093 hm2) ⟨41510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140586

namespace Row140587
local instance : Fact (Nat.Prime 501089) := ⟨Elkies28.K28Q060.datum094.prime⟩
noncomputable def split : SplitData 501089 where
  t0 := Elkies28.K28Q060.datum094.translatedRoot
  t1 := Elkies28.K28Q060.datum095.translatedRoot
  t2 := Elkies28.K28Q060.datum096.translatedRoot
  exponent := Elkies28.K28Q060.datum094.exponent
  root0 := Elkies28.K28Q060.datum094.root
  root1 := Elkies28.K28Q060.datum095.root
  root2 := Elkies28.K28Q060.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41511, by decide⟩ ⟨41512, by decide⟩ ⟨41513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140587) = [(41511, 2), (41512, 2), (41513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum094 (mem207 Elkies28.K28Q060.datum094 hm0) ⟨41511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum095 (mem207 Elkies28.K28Q060.datum095 hm1) ⟨41512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum096 (mem207 Elkies28.K28Q060.datum096 hm2) ⟨41513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140587

namespace Row140588
local instance : Fact (Nat.Prime 501133) := ⟨Elkies28.K28Q060.datum098.prime⟩
noncomputable def split : SplitData 501133 where
  t0 := Elkies28.K28Q060.datum098.translatedRoot
  t1 := Elkies28.K28Q060.datum099.translatedRoot
  t2 := Elkies28.K28Q060.datum100.translatedRoot
  exponent := Elkies28.K28Q060.datum098.exponent
  root0 := Elkies28.K28Q060.datum098.root
  root1 := Elkies28.K28Q060.datum099.root
  root2 := Elkies28.K28Q060.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41515, by decide⟩ ⟨41516, by decide⟩ ⟨41517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140588) = [(41515, 2), (41516, 2), (41517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum098 (mem207 Elkies28.K28Q060.datum098 hm0) ⟨41515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum099 (mem207 Elkies28.K28Q060.datum099 hm1) ⟨41516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum100 (mem207 Elkies28.K28Q060.datum100 hm2) ⟨41517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140588

namespace Row140589
local instance : Fact (Nat.Prime 501139) := ⟨Elkies28.K28Q060.datum101.prime⟩
noncomputable def split : SplitData 501139 where
  t0 := Elkies28.K28Q060.datum101.translatedRoot
  t1 := Elkies28.K28Q060.datum102.translatedRoot
  t2 := Elkies28.K28Q060.datum103.translatedRoot
  exponent := Elkies28.K28Q060.datum101.exponent
  root0 := Elkies28.K28Q060.datum101.root
  root1 := Elkies28.K28Q060.datum102.root
  root2 := Elkies28.K28Q060.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41518, by decide⟩ ⟨41519, by decide⟩ ⟨41520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140589) = [(41518, 2), (41519, 2), (41520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum101 (mem207 Elkies28.K28Q060.datum101 hm0) ⟨41518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum102 (mem207 Elkies28.K28Q060.datum102 hm1) ⟨41519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum103 (mem207 Elkies28.K28Q060.datum103 hm2) ⟨41520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140589

namespace Row140590
local instance : Fact (Nat.Prime 501257) := ⟨Elkies28.K28Q060.datum110.prime⟩
noncomputable def split : SplitData 501257 where
  t0 := Elkies28.K28Q060.datum110.translatedRoot
  t1 := Elkies28.K28Q060.datum111.translatedRoot
  t2 := Elkies28.K28Q060.datum112.translatedRoot
  exponent := Elkies28.K28Q060.datum110.exponent
  root0 := Elkies28.K28Q060.datum110.root
  root1 := Elkies28.K28Q060.datum111.root
  root2 := Elkies28.K28Q060.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41527, by decide⟩ ⟨41528, by decide⟩ ⟨41529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140590) = [(41527, 2), (41528, 2), (41529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum110 (mem207 Elkies28.K28Q060.datum110 hm0) ⟨41527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum111 (mem207 Elkies28.K28Q060.datum111 hm1) ⟨41528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum112 (mem207 Elkies28.K28Q060.datum112 hm2) ⟨41529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140590

namespace Row140591
local instance : Fact (Nat.Prime 501317) := ⟨Elkies28.K28Q060.datum115.prime⟩
noncomputable def split : SplitData 501317 where
  t0 := Elkies28.K28Q060.datum115.translatedRoot
  t1 := Elkies28.K28Q060.datum116.translatedRoot
  t2 := Elkies28.K28Q060.datum117.translatedRoot
  exponent := Elkies28.K28Q060.datum115.exponent
  root0 := Elkies28.K28Q060.datum115.root
  root1 := Elkies28.K28Q060.datum116.root
  root2 := Elkies28.K28Q060.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41532, by decide⟩ ⟨41533, by decide⟩ ⟨41534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140591) = [(41532, 2), (41533, 2), (41534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum115 (mem207 Elkies28.K28Q060.datum115 hm0) ⟨41532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum116 (mem207 Elkies28.K28Q060.datum116 hm1) ⟨41533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum117 (mem207 Elkies28.K28Q060.datum117 hm2) ⟨41534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140591

namespace Row140592
local instance : Fact (Nat.Prime 501367) := ⟨Elkies28.K28Q060.datum118.prime⟩
noncomputable def split : SplitData 501367 where
  t0 := Elkies28.K28Q060.datum118.translatedRoot
  t1 := Elkies28.K28Q060.datum119.translatedRoot
  t2 := Elkies28.K28Q060.datum120.translatedRoot
  exponent := Elkies28.K28Q060.datum118.exponent
  root0 := Elkies28.K28Q060.datum118.root
  root1 := Elkies28.K28Q060.datum119.root
  root2 := Elkies28.K28Q060.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41535, by decide⟩ ⟨41536, by decide⟩ ⟨41537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140592) = [(41535, 2), (41536, 2), (41537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum118 (mem207 Elkies28.K28Q060.datum118 hm0) ⟨41535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum119 (mem207 Elkies28.K28Q060.datum119 hm1) ⟨41536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum120 (mem207 Elkies28.K28Q060.datum120 hm2) ⟨41537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140592

namespace Row140593
local instance : Fact (Nat.Prime 501383) := ⟨Elkies28.K28Q060.datum121.prime⟩
noncomputable def split : SplitData 501383 where
  t0 := Elkies28.K28Q060.datum121.translatedRoot
  t1 := Elkies28.K28Q060.datum122.translatedRoot
  t2 := Elkies28.K28Q060.datum123.translatedRoot
  exponent := Elkies28.K28Q060.datum121.exponent
  root0 := Elkies28.K28Q060.datum121.root
  root1 := Elkies28.K28Q060.datum122.root
  root2 := Elkies28.K28Q060.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41538, by decide⟩ ⟨41539, by decide⟩ ⟨41540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140593) = [(41538, 2), (41539, 2), (41540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum121 (mem207 Elkies28.K28Q060.datum121 hm0) ⟨41538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum122 (mem207 Elkies28.K28Q060.datum122 hm1) ⟨41539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum123 (mem207 Elkies28.K28Q060.datum123 hm2) ⟨41540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140593

namespace Row140594
local instance : Fact (Nat.Prime 501503) := ⟨Elkies28.K28Q060.datum128.prime⟩
noncomputable def split : SplitData 501503 where
  t0 := Elkies28.K28Q060.datum128.translatedRoot
  t1 := Elkies28.K28Q060.datum129.translatedRoot
  t2 := Elkies28.K28Q060.datum130.translatedRoot
  exponent := Elkies28.K28Q060.datum128.exponent
  root0 := Elkies28.K28Q060.datum128.root
  root1 := Elkies28.K28Q060.datum129.root
  root2 := Elkies28.K28Q060.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41545, by decide⟩ ⟨41546, by decide⟩ ⟨41547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140594) = [(41545, 2), (41546, 2), (41547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum128 (mem207 Elkies28.K28Q060.datum128 hm0) ⟨41545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum129 (mem207 Elkies28.K28Q060.datum129 hm1) ⟨41546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum130 (mem207 Elkies28.K28Q060.datum130 hm2) ⟨41547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140594

namespace Row140595
local instance : Fact (Nat.Prime 501563) := ⟨Elkies28.K28Q060.datum131.prime⟩
noncomputable def split : SplitData 501563 where
  t0 := Elkies28.K28Q060.datum131.translatedRoot
  t1 := Elkies28.K28Q060.datum132.translatedRoot
  t2 := Elkies28.K28Q060.datum133.translatedRoot
  exponent := Elkies28.K28Q060.datum131.exponent
  root0 := Elkies28.K28Q060.datum131.root
  root1 := Elkies28.K28Q060.datum132.root
  root2 := Elkies28.K28Q060.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41548, by decide⟩ ⟨41549, by decide⟩ ⟨41550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140595) = [(41548, 2), (41549, 2), (41550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum131 (mem207 Elkies28.K28Q060.datum131 hm0) ⟨41548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum132 (mem207 Elkies28.K28Q060.datum132 hm1) ⟨41549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum133 (mem207 Elkies28.K28Q060.datum133 hm2) ⟨41550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140595

namespace Row140596
local instance : Fact (Nat.Prime 501577) := ⟨Elkies28.K28Q060.datum134.prime⟩
noncomputable def split : SplitData 501577 where
  t0 := Elkies28.K28Q060.datum134.translatedRoot
  t1 := Elkies28.K28Q060.datum135.translatedRoot
  t2 := Elkies28.K28Q060.datum136.translatedRoot
  exponent := Elkies28.K28Q060.datum134.exponent
  root0 := Elkies28.K28Q060.datum134.root
  root1 := Elkies28.K28Q060.datum135.root
  root2 := Elkies28.K28Q060.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41551, by decide⟩ ⟨41552, by decide⟩ ⟨41553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140596) = [(41551, 2), (41552, 2), (41553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum134 (mem207 Elkies28.K28Q060.datum134 hm0) ⟨41551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum135 (mem207 Elkies28.K28Q060.datum135 hm1) ⟨41552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum136 (mem207 Elkies28.K28Q060.datum136 hm2) ⟨41553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140596

namespace Row140597
local instance : Fact (Nat.Prime 501617) := ⟨Elkies28.K28Q060.datum138.prime⟩
noncomputable def split : SplitData 501617 where
  t0 := Elkies28.K28Q060.datum138.translatedRoot
  t1 := Elkies28.K28Q060.datum139.translatedRoot
  t2 := Elkies28.K28Q060.datum140.translatedRoot
  exponent := Elkies28.K28Q060.datum138.exponent
  root0 := Elkies28.K28Q060.datum138.root
  root1 := Elkies28.K28Q060.datum139.root
  root2 := Elkies28.K28Q060.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41555, by decide⟩ ⟨41556, by decide⟩ ⟨41557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140597) = [(41555, 2), (41556, 2), (41557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum138 (mem207 Elkies28.K28Q060.datum138 hm0) ⟨41555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum139 (mem207 Elkies28.K28Q060.datum139 hm1) ⟨41556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum140 (mem207 Elkies28.K28Q060.datum140 hm2) ⟨41557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140597

namespace Row140598
local instance : Fact (Nat.Prime 501769) := ⟨Elkies28.K28Q060.datum148.prime⟩
noncomputable def split : SplitData 501769 where
  t0 := Elkies28.K28Q060.datum148.translatedRoot
  t1 := Elkies28.K28Q060.datum149.translatedRoot
  t2 := Elkies28.K28Q060.datum150.translatedRoot
  exponent := Elkies28.K28Q060.datum148.exponent
  root0 := Elkies28.K28Q060.datum148.root
  root1 := Elkies28.K28Q060.datum149.root
  root2 := Elkies28.K28Q060.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41565, by decide⟩ ⟨41566, by decide⟩ ⟨41567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140598) = [(41565, 2), (41566, 2), (41567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum148 (mem207 Elkies28.K28Q060.datum148 hm0) ⟨41565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum149 (mem207 Elkies28.K28Q060.datum149 hm1) ⟨41566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum150 (mem207 Elkies28.K28Q060.datum150 hm2) ⟨41567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140598

namespace Row140599
local instance : Fact (Nat.Prime 501803) := ⟨Elkies28.K28Q060.datum151.prime⟩
noncomputable def split : SplitData 501803 where
  t0 := Elkies28.K28Q060.datum151.translatedRoot
  t1 := Elkies28.K28Q060.datum152.translatedRoot
  t2 := Elkies28.K28Q060.datum153.translatedRoot
  exponent := Elkies28.K28Q060.datum151.exponent
  root0 := Elkies28.K28Q060.datum151.root
  root1 := Elkies28.K28Q060.datum152.root
  root2 := Elkies28.K28Q060.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41568, by decide⟩ ⟨41569, by decide⟩ ⟨41570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140599) = [(41568, 2), (41569, 2), (41570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum151 (mem207 Elkies28.K28Q060.datum151 hm0) ⟨41568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum152 (mem207 Elkies28.K28Q060.datum152 hm1) ⟨41569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum153 (mem207 Elkies28.K28Q060.datum153 hm2) ⟨41570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140599

namespace Row140600
local instance : Fact (Nat.Prime 501817) := ⟨Elkies28.K28Q060.datum154.prime⟩
noncomputable def split : SplitData 501817 where
  t0 := Elkies28.K28Q060.datum154.translatedRoot
  t1 := Elkies28.K28Q060.datum155.translatedRoot
  t2 := Elkies28.K28Q060.datum156.translatedRoot
  exponent := Elkies28.K28Q060.datum154.exponent
  root0 := Elkies28.K28Q060.datum154.root
  root1 := Elkies28.K28Q060.datum155.root
  root2 := Elkies28.K28Q060.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41571, by decide⟩ ⟨41572, by decide⟩ ⟨41573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140600) = [(41571, 2), (41572, 2), (41573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum154 (mem207 Elkies28.K28Q060.datum154 hm0) ⟨41571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum155 (mem207 Elkies28.K28Q060.datum155 hm1) ⟨41572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum156 (mem207 Elkies28.K28Q060.datum156 hm2) ⟨41573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140600

namespace Row140601
local instance : Fact (Nat.Prime 501931) := ⟨Elkies28.K28Q060.datum161.prime⟩
noncomputable def split : SplitData 501931 where
  t0 := Elkies28.K28Q060.datum161.translatedRoot
  t1 := Elkies28.K28Q060.datum162.translatedRoot
  t2 := Elkies28.K28Q060.datum163.translatedRoot
  exponent := Elkies28.K28Q060.datum161.exponent
  root0 := Elkies28.K28Q060.datum161.root
  root1 := Elkies28.K28Q060.datum162.root
  root2 := Elkies28.K28Q060.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41578, by decide⟩ ⟨41579, by decide⟩ ⟨41580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140601) = [(41578, 2), (41579, 2), (41580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum161 (mem207 Elkies28.K28Q060.datum161 hm0) ⟨41578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum162 (mem207 Elkies28.K28Q060.datum162 hm1) ⟨41579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum163 (mem207 Elkies28.K28Q060.datum163 hm2) ⟨41580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140601

namespace Row140602
local instance : Fact (Nat.Prime 501947) := ⟨Elkies28.K28Q060.datum164.prime⟩
noncomputable def split : SplitData 501947 where
  t0 := Elkies28.K28Q060.datum164.translatedRoot
  t1 := Elkies28.K28Q060.datum165.translatedRoot
  t2 := Elkies28.K28Q060.datum166.translatedRoot
  exponent := Elkies28.K28Q060.datum164.exponent
  root0 := Elkies28.K28Q060.datum164.root
  root1 := Elkies28.K28Q060.datum165.root
  root2 := Elkies28.K28Q060.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41581, by decide⟩ ⟨41582, by decide⟩ ⟨41583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140602) = [(41581, 2), (41582, 2), (41583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum164 (mem207 Elkies28.K28Q060.datum164 hm0) ⟨41581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum165 (mem207 Elkies28.K28Q060.datum165 hm1) ⟨41582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum166 (mem207 Elkies28.K28Q060.datum166 hm2) ⟨41583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140602

namespace Row140603
local instance : Fact (Nat.Prime 502057) := ⟨Elkies28.K28Q060.datum173.prime⟩
noncomputable def split : SplitData 502057 where
  t0 := Elkies28.K28Q060.datum173.translatedRoot
  t1 := Elkies28.K28Q060.datum174.translatedRoot
  t2 := Elkies28.K28Q060.datum175.translatedRoot
  exponent := Elkies28.K28Q060.datum173.exponent
  root0 := Elkies28.K28Q060.datum173.root
  root1 := Elkies28.K28Q060.datum174.root
  root2 := Elkies28.K28Q060.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41590, by decide⟩ ⟨41591, by decide⟩ ⟨41592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140603) = [(41590, 2), (41591, 2), (41592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum173 (mem207 Elkies28.K28Q060.datum173 hm0) ⟨41590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum174 (mem207 Elkies28.K28Q060.datum174 hm1) ⟨41591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum175 (mem207 Elkies28.K28Q060.datum175 hm2) ⟨41592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140603

namespace Row140604
local instance : Fact (Nat.Prime 502087) := ⟨Elkies28.K28Q060.datum178.prime⟩
noncomputable def split : SplitData 502087 where
  t0 := Elkies28.K28Q060.datum178.translatedRoot
  t1 := Elkies28.K28Q060.datum179.translatedRoot
  t2 := Elkies28.K28Q060.datum180.translatedRoot
  exponent := Elkies28.K28Q060.datum178.exponent
  root0 := Elkies28.K28Q060.datum178.root
  root1 := Elkies28.K28Q060.datum179.root
  root2 := Elkies28.K28Q060.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41595, by decide⟩ ⟨41596, by decide⟩ ⟨41597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140604) = [(41595, 2), (41596, 2), (41597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum178 (mem207 Elkies28.K28Q060.datum178 hm0) ⟨41595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum179 (mem207 Elkies28.K28Q060.datum179 hm1) ⟨41596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum180 (mem207 Elkies28.K28Q060.datum180 hm2) ⟨41597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140604

namespace Row140605
local instance : Fact (Nat.Prime 502093) := ⟨Elkies28.K28Q060.datum181.prime⟩
noncomputable def split : SplitData 502093 where
  t0 := Elkies28.K28Q060.datum181.translatedRoot
  t1 := Elkies28.K28Q060.datum182.translatedRoot
  t2 := Elkies28.K28Q060.datum183.translatedRoot
  exponent := Elkies28.K28Q060.datum181.exponent
  root0 := Elkies28.K28Q060.datum181.root
  root1 := Elkies28.K28Q060.datum182.root
  root2 := Elkies28.K28Q060.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41598, by decide⟩ ⟨41599, by decide⟩ ⟨41600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140605) = [(41598, 2), (41599, 2), (41600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ Elkies28.K28C207.rawData := by simp [Elkies28.K28C207.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum181 (mem207 Elkies28.K28Q060.datum181 hm0) ⟨41598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum182 (mem207 Elkies28.K28Q060.datum182 hm1) ⟨41599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum183 (mem208 Elkies28.K28Q060.datum183 hm2) ⟨41600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140605

namespace Row140606
local instance : Fact (Nat.Prime 502217) := ⟨Elkies28.K28Q060.datum186.prime⟩
noncomputable def split : SplitData 502217 where
  t0 := Elkies28.K28Q060.datum186.translatedRoot
  t1 := Elkies28.K28Q060.datum187.translatedRoot
  t2 := Elkies28.K28Q060.datum188.translatedRoot
  exponent := Elkies28.K28Q060.datum186.exponent
  root0 := Elkies28.K28Q060.datum186.root
  root1 := Elkies28.K28Q060.datum187.root
  root2 := Elkies28.K28Q060.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41603, by decide⟩ ⟨41604, by decide⟩ ⟨41605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140606) = [(41603, 2), (41604, 2), (41605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum186 (mem208 Elkies28.K28Q060.datum186 hm0) ⟨41603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum187 (mem208 Elkies28.K28Q060.datum187 hm1) ⟨41604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum188 (mem208 Elkies28.K28Q060.datum188 hm2) ⟨41605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140606

namespace Row140607
local instance : Fact (Nat.Prime 502261) := ⟨Elkies28.K28Q060.datum191.prime⟩
noncomputable def split : SplitData 502261 where
  t0 := Elkies28.K28Q060.datum191.translatedRoot
  t1 := Elkies28.K28Q060.datum192.translatedRoot
  t2 := Elkies28.K28Q060.datum193.translatedRoot
  exponent := Elkies28.K28Q060.datum191.exponent
  root0 := Elkies28.K28Q060.datum191.root
  root1 := Elkies28.K28Q060.datum192.root
  root2 := Elkies28.K28Q060.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41608, by decide⟩ ⟨41609, by decide⟩ ⟨41610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140607) = [(41608, 2), (41609, 2), (41610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum191 (mem208 Elkies28.K28Q060.datum191 hm0) ⟨41608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum192 (mem208 Elkies28.K28Q060.datum192 hm1) ⟨41609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum193 (mem208 Elkies28.K28Q060.datum193 hm2) ⟨41610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140607

namespace Row140608
local instance : Fact (Nat.Prime 502591) := ⟨Elkies28.K28Q060.datum204.prime⟩
noncomputable def split : SplitData 502591 where
  t0 := Elkies28.K28Q060.datum204.translatedRoot
  t1 := Elkies28.K28Q060.datum205.translatedRoot
  t2 := Elkies28.K28Q060.datum206.translatedRoot
  exponent := Elkies28.K28Q060.datum204.exponent
  root0 := Elkies28.K28Q060.datum204.root
  root1 := Elkies28.K28Q060.datum205.root
  root2 := Elkies28.K28Q060.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41621, by decide⟩ ⟨41622, by decide⟩ ⟨41623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140608) = [(41621, 2), (41622, 2), (41623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum204 (mem208 Elkies28.K28Q060.datum204 hm0) ⟨41621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum205 (mem208 Elkies28.K28Q060.datum205 hm1) ⟨41622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum206 (mem208 Elkies28.K28Q060.datum206 hm2) ⟨41623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140608

namespace Row140609
local instance : Fact (Nat.Prime 502703) := ⟨Elkies28.K28Q060.datum214.prime⟩
noncomputable def split : SplitData 502703 where
  t0 := Elkies28.K28Q060.datum214.translatedRoot
  t1 := Elkies28.K28Q060.datum215.translatedRoot
  t2 := Elkies28.K28Q060.datum216.translatedRoot
  exponent := Elkies28.K28Q060.datum214.exponent
  root0 := Elkies28.K28Q060.datum214.root
  root1 := Elkies28.K28Q060.datum215.root
  root2 := Elkies28.K28Q060.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41631, by decide⟩ ⟨41632, by decide⟩ ⟨41633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140609) = [(41631, 2), (41632, 2), (41633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum214 (mem208 Elkies28.K28Q060.datum214 hm0) ⟨41631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum215 (mem208 Elkies28.K28Q060.datum215 hm1) ⟨41632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum216 (mem208 Elkies28.K28Q060.datum216 hm2) ⟨41633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140609

namespace Row140610
local instance : Fact (Nat.Prime 502861) := ⟨Elkies28.K28Q060.datum223.prime⟩
noncomputable def split : SplitData 502861 where
  t0 := Elkies28.K28Q060.datum223.translatedRoot
  t1 := Elkies28.K28Q060.datum224.translatedRoot
  t2 := Elkies28.K28Q060.datum225.translatedRoot
  exponent := Elkies28.K28Q060.datum223.exponent
  root0 := Elkies28.K28Q060.datum223.root
  root1 := Elkies28.K28Q060.datum224.root
  root2 := Elkies28.K28Q060.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41640, by decide⟩ ⟨41641, by decide⟩ ⟨41642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140610) = [(41640, 2), (41641, 2), (41642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum223 (mem208 Elkies28.K28Q060.datum223 hm0) ⟨41640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum224 (mem208 Elkies28.K28Q060.datum224 hm1) ⟨41641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum225 (mem208 Elkies28.K28Q060.datum225 hm2) ⟨41642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140610

namespace Row140611
local instance : Fact (Nat.Prime 502883) := ⟨Elkies28.K28Q060.datum226.prime⟩
noncomputable def split : SplitData 502883 where
  t0 := Elkies28.K28Q060.datum226.translatedRoot
  t1 := Elkies28.K28Q060.datum227.translatedRoot
  t2 := Elkies28.K28Q060.datum228.translatedRoot
  exponent := Elkies28.K28Q060.datum226.exponent
  root0 := Elkies28.K28Q060.datum226.root
  root1 := Elkies28.K28Q060.datum227.root
  root2 := Elkies28.K28Q060.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41643, by decide⟩ ⟨41644, by decide⟩ ⟨41645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140611) = [(41643, 2), (41644, 2), (41645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum226 (mem208 Elkies28.K28Q060.datum226 hm0) ⟨41643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum227 (mem208 Elkies28.K28Q060.datum227 hm1) ⟨41644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum228 (mem208 Elkies28.K28Q060.datum228 hm2) ⟨41645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140611

namespace Row140612
local instance : Fact (Nat.Prime 503017) := ⟨Elkies28.K28Q060.datum232.prime⟩
noncomputable def split : SplitData 503017 where
  t0 := Elkies28.K28Q060.datum232.translatedRoot
  t1 := Elkies28.K28Q060.datum233.translatedRoot
  t2 := Elkies28.K28Q060.datum234.translatedRoot
  exponent := Elkies28.K28Q060.datum232.exponent
  root0 := Elkies28.K28Q060.datum232.root
  root1 := Elkies28.K28Q060.datum233.root
  root2 := Elkies28.K28Q060.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41649, by decide⟩ ⟨41650, by decide⟩ ⟨41651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140612) = [(41649, 2), (41650, 2), (41651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum232 (mem208 Elkies28.K28Q060.datum232 hm0) ⟨41649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum233 (mem208 Elkies28.K28Q060.datum233 hm1) ⟨41650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum234 (mem208 Elkies28.K28Q060.datum234 hm2) ⟨41651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140612

namespace Row140613
local instance : Fact (Nat.Prime 503197) := ⟨Elkies28.K28Q060.datum239.prime⟩
noncomputable def split : SplitData 503197 where
  t0 := Elkies28.K28Q060.datum239.translatedRoot
  t1 := Elkies28.K28Q060.datum240.translatedRoot
  t2 := Elkies28.K28Q060.datum241.translatedRoot
  exponent := Elkies28.K28Q060.datum239.exponent
  root0 := Elkies28.K28Q060.datum239.root
  root1 := Elkies28.K28Q060.datum240.root
  root2 := Elkies28.K28Q060.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41656, by decide⟩ ⟨41657, by decide⟩ ⟨41658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140613) = [(41656, 2), (41657, 2), (41658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum239 (mem208 Elkies28.K28Q060.datum239 hm0) ⟨41656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum240 (mem208 Elkies28.K28Q060.datum240 hm1) ⟨41657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum241 (mem208 Elkies28.K28Q060.datum241 hm2) ⟨41658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140613

namespace Row140614
local instance : Fact (Nat.Prime 503287) := ⟨Elkies28.K28Q060.datum247.prime⟩
noncomputable def split : SplitData 503287 where
  t0 := Elkies28.K28Q060.datum247.translatedRoot
  t1 := Elkies28.K28Q060.datum248.translatedRoot
  t2 := Elkies28.K28Q060.datum249.translatedRoot
  exponent := Elkies28.K28Q060.datum247.exponent
  root0 := Elkies28.K28Q060.datum247.root
  root1 := Elkies28.K28Q060.datum248.root
  root2 := Elkies28.K28Q060.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41664, by decide⟩ ⟨41665, by decide⟩ ⟨41666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140614) = [(41664, 2), (41665, 2), (41666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum247 (mem208 Elkies28.K28Q060.datum247 hm0) ⟨41664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum248 (mem208 Elkies28.K28Q060.datum248 hm1) ⟨41665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum249 (mem208 Elkies28.K28Q060.datum249 hm2) ⟨41666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140614

namespace Row140615
local instance : Fact (Nat.Prime 503339) := ⟨Elkies28.K28Q060.datum252.prime⟩
noncomputable def split : SplitData 503339 where
  t0 := Elkies28.K28Q060.datum252.translatedRoot
  t1 := Elkies28.K28Q060.datum253.translatedRoot
  t2 := Elkies28.K28Q060.datum254.translatedRoot
  exponent := Elkies28.K28Q060.datum252.exponent
  root0 := Elkies28.K28Q060.datum252.root
  root1 := Elkies28.K28Q060.datum253.root
  root2 := Elkies28.K28Q060.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41669, by decide⟩ ⟨41670, by decide⟩ ⟨41671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140615) = [(41669, 2), (41670, 2), (41671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum252 (mem208 Elkies28.K28Q060.datum252 hm0) ⟨41669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum253 (mem208 Elkies28.K28Q060.datum253 hm1) ⟨41670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum254 (mem208 Elkies28.K28Q060.datum254 hm2) ⟨41671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140615

namespace Row140616
local instance : Fact (Nat.Prime 503407) := ⟨Elkies28.K28Q060.datum257.prime⟩
noncomputable def split : SplitData 503407 where
  t0 := Elkies28.K28Q060.datum257.translatedRoot
  t1 := Elkies28.K28Q060.datum258.translatedRoot
  t2 := Elkies28.K28Q060.datum259.translatedRoot
  exponent := Elkies28.K28Q060.datum257.exponent
  root0 := Elkies28.K28Q060.datum257.root
  root1 := Elkies28.K28Q060.datum258.root
  root2 := Elkies28.K28Q060.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41674, by decide⟩ ⟨41675, by decide⟩ ⟨41676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140616) = [(41674, 2), (41675, 2), (41676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum257 (mem208 Elkies28.K28Q060.datum257 hm0) ⟨41674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum258 (mem208 Elkies28.K28Q060.datum258 hm1) ⟨41675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum259 (mem208 Elkies28.K28Q060.datum259 hm2) ⟨41676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140616

namespace Row140617
local instance : Fact (Nat.Prime 503413) := ⟨Elkies28.K28Q060.datum260.prime⟩
noncomputable def split : SplitData 503413 where
  t0 := Elkies28.K28Q060.datum260.translatedRoot
  t1 := Elkies28.K28Q060.datum261.translatedRoot
  t2 := Elkies28.K28Q060.datum262.translatedRoot
  exponent := Elkies28.K28Q060.datum260.exponent
  root0 := Elkies28.K28Q060.datum260.root
  root1 := Elkies28.K28Q060.datum261.root
  root2 := Elkies28.K28Q060.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41677, by decide⟩ ⟨41678, by decide⟩ ⟨41679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140617) = [(41677, 2), (41678, 2), (41679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum260 (mem208 Elkies28.K28Q060.datum260 hm0) ⟨41677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum261 (mem208 Elkies28.K28Q060.datum261 hm1) ⟨41678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum262 (mem208 Elkies28.K28Q060.datum262 hm2) ⟨41679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140617

namespace Row140618
local instance : Fact (Nat.Prime 503431) := ⟨Elkies28.K28Q060.datum264.prime⟩
noncomputable def split : SplitData 503431 where
  t0 := Elkies28.K28Q060.datum264.translatedRoot
  t1 := Elkies28.K28Q060.datum265.translatedRoot
  t2 := Elkies28.K28Q060.datum266.translatedRoot
  exponent := Elkies28.K28Q060.datum264.exponent
  root0 := Elkies28.K28Q060.datum264.root
  root1 := Elkies28.K28Q060.datum265.root
  root2 := Elkies28.K28Q060.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41681, by decide⟩ ⟨41682, by decide⟩ ⟨41683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140618) = [(41681, 2), (41682, 2), (41683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum264 (mem208 Elkies28.K28Q060.datum264 hm0) ⟨41681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum265 (mem208 Elkies28.K28Q060.datum265 hm1) ⟨41682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum266 (mem208 Elkies28.K28Q060.datum266 hm2) ⟨41683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140618

namespace Row140619
local instance : Fact (Nat.Prime 503653) := ⟨Elkies28.K28Q060.datum273.prime⟩
noncomputable def split : SplitData 503653 where
  t0 := Elkies28.K28Q060.datum273.translatedRoot
  t1 := Elkies28.K28Q060.datum274.translatedRoot
  t2 := Elkies28.K28Q060.datum275.translatedRoot
  exponent := Elkies28.K28Q060.datum273.exponent
  root0 := Elkies28.K28Q060.datum273.root
  root1 := Elkies28.K28Q060.datum274.root
  root2 := Elkies28.K28Q060.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41690, by decide⟩ ⟨41691, by decide⟩ ⟨41692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140619) = [(41690, 2), (41691, 2), (41692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum273 (mem208 Elkies28.K28Q060.datum273 hm0) ⟨41690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum274 (mem208 Elkies28.K28Q060.datum274 hm1) ⟨41691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum275 (mem208 Elkies28.K28Q060.datum275 hm2) ⟨41692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140619

namespace Row140620
local instance : Fact (Nat.Prime 503753) := ⟨Elkies28.K28Q060.datum278.prime⟩
noncomputable def split : SplitData 503753 where
  t0 := Elkies28.K28Q060.datum278.translatedRoot
  t1 := Elkies28.K28Q060.datum279.translatedRoot
  t2 := Elkies28.K28Q060.datum280.translatedRoot
  exponent := Elkies28.K28Q060.datum278.exponent
  root0 := Elkies28.K28Q060.datum278.root
  root1 := Elkies28.K28Q060.datum279.root
  root2 := Elkies28.K28Q060.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41695, by decide⟩ ⟨41696, by decide⟩ ⟨41697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140620) = [(41695, 2), (41696, 2), (41697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum278 (mem208 Elkies28.K28Q060.datum278 hm0) ⟨41695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum279 (mem208 Elkies28.K28Q060.datum279 hm1) ⟨41696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum280 (mem208 Elkies28.K28Q060.datum280 hm2) ⟨41697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140620

namespace Row140621
local instance : Fact (Nat.Prime 503777) := ⟨Elkies28.K28Q060.datum282.prime⟩
noncomputable def split : SplitData 503777 where
  t0 := Elkies28.K28Q060.datum282.translatedRoot
  t1 := Elkies28.K28Q060.datum283.translatedRoot
  t2 := Elkies28.K28Q060.datum284.translatedRoot
  exponent := Elkies28.K28Q060.datum282.exponent
  root0 := Elkies28.K28Q060.datum282.root
  root1 := Elkies28.K28Q060.datum283.root
  root2 := Elkies28.K28Q060.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41699, by decide⟩ ⟨41700, by decide⟩ ⟨41701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140621) = [(41699, 2), (41700, 2), (41701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum282 (mem208 Elkies28.K28Q060.datum282 hm0) ⟨41699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum283 (mem208 Elkies28.K28Q060.datum283 hm1) ⟨41700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum284 (mem208 Elkies28.K28Q060.datum284 hm2) ⟨41701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140621

namespace Row140622
local instance : Fact (Nat.Prime 503851) := ⟨Elkies28.K28Q060.datum288.prime⟩
noncomputable def split : SplitData 503851 where
  t0 := Elkies28.K28Q060.datum288.translatedRoot
  t1 := Elkies28.K28Q060.datum289.translatedRoot
  t2 := Elkies28.K28Q060.datum290.translatedRoot
  exponent := Elkies28.K28Q060.datum288.exponent
  root0 := Elkies28.K28Q060.datum288.root
  root1 := Elkies28.K28Q060.datum289.root
  root2 := Elkies28.K28Q060.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41705, by decide⟩ ⟨41706, by decide⟩ ⟨41707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140622) = [(41705, 2), (41706, 2), (41707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum288 (mem208 Elkies28.K28Q060.datum288 hm0) ⟨41705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum289 (mem208 Elkies28.K28Q060.datum289 hm1) ⟨41706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum290 (mem208 Elkies28.K28Q060.datum290 hm2) ⟨41707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140622

namespace Row140623
local instance : Fact (Nat.Prime 503879) := ⟨Elkies28.K28Q060.datum292.prime⟩
noncomputable def split : SplitData 503879 where
  t0 := Elkies28.K28Q060.datum292.translatedRoot
  t1 := Elkies28.K28Q060.datum293.translatedRoot
  t2 := Elkies28.K28Q060.datum294.translatedRoot
  exponent := Elkies28.K28Q060.datum292.exponent
  root0 := Elkies28.K28Q060.datum292.root
  root1 := Elkies28.K28Q060.datum293.root
  root2 := Elkies28.K28Q060.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41709, by decide⟩ ⟨41710, by decide⟩ ⟨41711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140623) = [(41709, 2), (41710, 2), (41711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum292 (mem208 Elkies28.K28Q060.datum292 hm0) ⟨41709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum293 (mem208 Elkies28.K28Q060.datum293 hm1) ⟨41710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum294 (mem208 Elkies28.K28Q060.datum294 hm2) ⟨41711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140623

namespace Row140624
local instance : Fact (Nat.Prime 503983) := ⟨Elkies28.K28Q060.datum301.prime⟩
noncomputable def split : SplitData 503983 where
  t0 := Elkies28.K28Q060.datum301.translatedRoot
  t1 := Elkies28.K28Q060.datum302.translatedRoot
  t2 := Elkies28.K28Q060.datum303.translatedRoot
  exponent := Elkies28.K28Q060.datum301.exponent
  root0 := Elkies28.K28Q060.datum301.root
  root1 := Elkies28.K28Q060.datum302.root
  root2 := Elkies28.K28Q060.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41718, by decide⟩ ⟨41719, by decide⟩ ⟨41720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140624) = [(41718, 2), (41719, 2), (41720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum301 (mem208 Elkies28.K28Q060.datum301 hm0) ⟨41718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum302 (mem208 Elkies28.K28Q060.datum302 hm1) ⟨41719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum303 (mem208 Elkies28.K28Q060.datum303 hm2) ⟨41720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140624

namespace Row140625
local instance : Fact (Nat.Prime 504061) := ⟨Elkies28.K28Q060.datum308.prime⟩
noncomputable def split : SplitData 504061 where
  t0 := Elkies28.K28Q060.datum308.translatedRoot
  t1 := Elkies28.K28Q060.datum309.translatedRoot
  t2 := Elkies28.K28Q060.datum310.translatedRoot
  exponent := Elkies28.K28Q060.datum308.exponent
  root0 := Elkies28.K28Q060.datum308.root
  root1 := Elkies28.K28Q060.datum309.root
  root2 := Elkies28.K28Q060.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41725, by decide⟩ ⟨41726, by decide⟩ ⟨41727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140625) = [(41725, 2), (41726, 2), (41727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum308 (mem208 Elkies28.K28Q060.datum308 hm0) ⟨41725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum309 (mem208 Elkies28.K28Q060.datum309 hm1) ⟨41726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum310 (mem208 Elkies28.K28Q060.datum310 hm2) ⟨41727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140625

namespace Row140626
local instance : Fact (Nat.Prime 504197) := ⟨Elkies28.K28Q060.datum316.prime⟩
noncomputable def split : SplitData 504197 where
  t0 := Elkies28.K28Q060.datum316.translatedRoot
  t1 := Elkies28.K28Q060.datum317.translatedRoot
  t2 := Elkies28.K28Q060.datum318.translatedRoot
  exponent := Elkies28.K28Q060.datum316.exponent
  root0 := Elkies28.K28Q060.datum316.root
  root1 := Elkies28.K28Q060.datum317.root
  root2 := Elkies28.K28Q060.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41733, by decide⟩ ⟨41734, by decide⟩ ⟨41735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140626) = [(41733, 2), (41734, 2), (41735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum316 (mem208 Elkies28.K28Q060.datum316 hm0) ⟨41733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum317 (mem208 Elkies28.K28Q060.datum317 hm1) ⟨41734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum318 (mem208 Elkies28.K28Q060.datum318 hm2) ⟨41735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140626

namespace Row140627
local instance : Fact (Nat.Prime 504209) := ⟨Elkies28.K28Q060.datum319.prime⟩
noncomputable def split : SplitData 504209 where
  t0 := Elkies28.K28Q060.datum319.translatedRoot
  t1 := Elkies28.K28Q060.datum320.translatedRoot
  t2 := Elkies28.K28Q060.datum321.translatedRoot
  exponent := Elkies28.K28Q060.datum319.exponent
  root0 := Elkies28.K28Q060.datum319.root
  root1 := Elkies28.K28Q060.datum320.root
  root2 := Elkies28.K28Q060.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41736, by decide⟩ ⟨41737, by decide⟩ ⟨41738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140627) = [(41736, 2), (41737, 2), (41738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum319 (mem208 Elkies28.K28Q060.datum319 hm0) ⟨41736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum320 (mem208 Elkies28.K28Q060.datum320 hm1) ⟨41737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum321 (mem208 Elkies28.K28Q060.datum321 hm2) ⟨41738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140627

namespace Row140628
local instance : Fact (Nat.Prime 504311) := ⟨Elkies28.K28Q060.datum326.prime⟩
noncomputable def split : SplitData 504311 where
  t0 := Elkies28.K28Q060.datum326.translatedRoot
  t1 := Elkies28.K28Q060.datum327.translatedRoot
  t2 := Elkies28.K28Q060.datum328.translatedRoot
  exponent := Elkies28.K28Q060.datum326.exponent
  root0 := Elkies28.K28Q060.datum326.root
  root1 := Elkies28.K28Q060.datum327.root
  root2 := Elkies28.K28Q060.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41743, by decide⟩ ⟨41744, by decide⟩ ⟨41745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140628) = [(41743, 2), (41744, 2), (41745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum326 (mem208 Elkies28.K28Q060.datum326 hm0) ⟨41743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum327 (mem208 Elkies28.K28Q060.datum327 hm1) ⟨41744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum328 (mem208 Elkies28.K28Q060.datum328 hm2) ⟨41745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140628

namespace Row140629
local instance : Fact (Nat.Prime 504359) := ⟨Elkies28.K28Q060.datum330.prime⟩
noncomputable def split : SplitData 504359 where
  t0 := Elkies28.K28Q060.datum330.translatedRoot
  t1 := Elkies28.K28Q060.datum331.translatedRoot
  t2 := Elkies28.K28Q060.datum332.translatedRoot
  exponent := Elkies28.K28Q060.datum330.exponent
  root0 := Elkies28.K28Q060.datum330.root
  root1 := Elkies28.K28Q060.datum331.root
  root2 := Elkies28.K28Q060.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41747, by decide⟩ ⟨41748, by decide⟩ ⟨41749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140629) = [(41747, 2), (41748, 2), (41749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum330 (mem208 Elkies28.K28Q060.datum330 hm0) ⟨41747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum331 (mem208 Elkies28.K28Q060.datum331 hm1) ⟨41748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum332 (mem208 Elkies28.K28Q060.datum332 hm2) ⟨41749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140629

namespace Row140630
local instance : Fact (Nat.Prime 504479) := ⟨Elkies28.K28Q060.datum338.prime⟩
noncomputable def split : SplitData 504479 where
  t0 := Elkies28.K28Q060.datum338.translatedRoot
  t1 := Elkies28.K28Q060.datum339.translatedRoot
  t2 := Elkies28.K28Q060.datum340.translatedRoot
  exponent := Elkies28.K28Q060.datum338.exponent
  root0 := Elkies28.K28Q060.datum338.root
  root1 := Elkies28.K28Q060.datum339.root
  root2 := Elkies28.K28Q060.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41755, by decide⟩ ⟨41756, by decide⟩ ⟨41757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140630) = [(41755, 2), (41756, 2), (41757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum338 (mem208 Elkies28.K28Q060.datum338 hm0) ⟨41755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum339 (mem208 Elkies28.K28Q060.datum339 hm1) ⟨41756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum340 (mem208 Elkies28.K28Q060.datum340 hm2) ⟨41757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140630

namespace Row140631
local instance : Fact (Nat.Prime 504521) := ⟨Elkies28.K28Q060.datum341.prime⟩
noncomputable def split : SplitData 504521 where
  t0 := Elkies28.K28Q060.datum341.translatedRoot
  t1 := Elkies28.K28Q060.datum342.translatedRoot
  t2 := Elkies28.K28Q060.datum343.translatedRoot
  exponent := Elkies28.K28Q060.datum341.exponent
  root0 := Elkies28.K28Q060.datum341.root
  root1 := Elkies28.K28Q060.datum342.root
  root2 := Elkies28.K28Q060.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41758, by decide⟩ ⟨41759, by decide⟩ ⟨41760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140631) = [(41758, 2), (41759, 2), (41760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum341 (mem208 Elkies28.K28Q060.datum341 hm0) ⟨41758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum342 (mem208 Elkies28.K28Q060.datum342 hm1) ⟨41759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum343 (mem208 Elkies28.K28Q060.datum343 hm2) ⟨41760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140631

namespace Row140632
local instance : Fact (Nat.Prime 504619) := ⟨Elkies28.K28Q060.datum349.prime⟩
noncomputable def split : SplitData 504619 where
  t0 := Elkies28.K28Q060.datum349.translatedRoot
  t1 := Elkies28.K28Q060.datum350.translatedRoot
  t2 := Elkies28.K28Q060.datum351.translatedRoot
  exponent := Elkies28.K28Q060.datum349.exponent
  root0 := Elkies28.K28Q060.datum349.root
  root1 := Elkies28.K28Q060.datum350.root
  root2 := Elkies28.K28Q060.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41766, by decide⟩ ⟨41767, by decide⟩ ⟨41768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140632) = [(41766, 2), (41767, 2), (41768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum349 (mem208 Elkies28.K28Q060.datum349 hm0) ⟨41766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum350 (mem208 Elkies28.K28Q060.datum350 hm1) ⟨41767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum351 (mem208 Elkies28.K28Q060.datum351 hm2) ⟨41768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140632

namespace Row140633
local instance : Fact (Nat.Prime 504667) := ⟨Elkies28.K28Q060.datum354.prime⟩
noncomputable def split : SplitData 504667 where
  t0 := Elkies28.K28Q060.datum354.translatedRoot
  t1 := Elkies28.K28Q060.datum355.translatedRoot
  t2 := Elkies28.K28Q060.datum356.translatedRoot
  exponent := Elkies28.K28Q060.datum354.exponent
  root0 := Elkies28.K28Q060.datum354.root
  root1 := Elkies28.K28Q060.datum355.root
  root2 := Elkies28.K28Q060.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41771, by decide⟩ ⟨41772, by decide⟩ ⟨41773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140633) = [(41771, 2), (41772, 2), (41773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum354 (mem208 Elkies28.K28Q060.datum354 hm0) ⟨41771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum355 (mem208 Elkies28.K28Q060.datum355 hm1) ⟨41772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum356 (mem208 Elkies28.K28Q060.datum356 hm2) ⟨41773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140633

namespace Row140634
local instance : Fact (Nat.Prime 504787) := ⟨Elkies28.K28Q060.datum361.prime⟩
noncomputable def split : SplitData 504787 where
  t0 := Elkies28.K28Q060.datum361.translatedRoot
  t1 := Elkies28.K28Q060.datum362.translatedRoot
  t2 := Elkies28.K28Q060.datum363.translatedRoot
  exponent := Elkies28.K28Q060.datum361.exponent
  root0 := Elkies28.K28Q060.datum361.root
  root1 := Elkies28.K28Q060.datum362.root
  root2 := Elkies28.K28Q060.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41778, by decide⟩ ⟨41779, by decide⟩ ⟨41780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140634) = [(41778, 2), (41779, 2), (41780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum361 (mem208 Elkies28.K28Q060.datum361 hm0) ⟨41778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum362 (mem208 Elkies28.K28Q060.datum362 hm1) ⟨41779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum363 (mem208 Elkies28.K28Q060.datum363 hm2) ⟨41780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140634

namespace Row140635
local instance : Fact (Nat.Prime 504851) := ⟨Elkies28.K28Q060.datum367.prime⟩
noncomputable def split : SplitData 504851 where
  t0 := Elkies28.K28Q060.datum367.translatedRoot
  t1 := Elkies28.K28Q060.datum368.translatedRoot
  t2 := Elkies28.K28Q060.datum369.translatedRoot
  exponent := Elkies28.K28Q060.datum367.exponent
  root0 := Elkies28.K28Q060.datum367.root
  root1 := Elkies28.K28Q060.datum368.root
  root2 := Elkies28.K28Q060.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41784, by decide⟩ ⟨41785, by decide⟩ ⟨41786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140635) = [(41784, 2), (41785, 2), (41786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum367 (mem208 Elkies28.K28Q060.datum367 hm0) ⟨41784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum368 (mem208 Elkies28.K28Q060.datum368 hm1) ⟨41785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum369 (mem208 Elkies28.K28Q060.datum369 hm2) ⟨41786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140635

namespace Row140636
local instance : Fact (Nat.Prime 504871) := ⟨Elkies28.K28Q060.datum371.prime⟩
noncomputable def split : SplitData 504871 where
  t0 := Elkies28.K28Q060.datum371.translatedRoot
  t1 := Elkies28.K28Q060.datum372.translatedRoot
  t2 := Elkies28.K28Q060.datum373.translatedRoot
  exponent := Elkies28.K28Q060.datum371.exponent
  root0 := Elkies28.K28Q060.datum371.root
  root1 := Elkies28.K28Q060.datum372.root
  root2 := Elkies28.K28Q060.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41788, by decide⟩ ⟨41789, by decide⟩ ⟨41790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140636) = [(41788, 2), (41789, 2), (41790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum371 (mem208 Elkies28.K28Q060.datum371 hm0) ⟨41788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum372 (mem208 Elkies28.K28Q060.datum372 hm1) ⟨41789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum373 (mem208 Elkies28.K28Q060.datum373 hm2) ⟨41790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140636

namespace Row140637
local instance : Fact (Nat.Prime 504983) := ⟨Elkies28.K28Q060.datum379.prime⟩
noncomputable def split : SplitData 504983 where
  t0 := Elkies28.K28Q060.datum379.translatedRoot
  t1 := Elkies28.K28Q060.datum380.translatedRoot
  t2 := Elkies28.K28Q060.datum381.translatedRoot
  exponent := Elkies28.K28Q060.datum379.exponent
  root0 := Elkies28.K28Q060.datum379.root
  root1 := Elkies28.K28Q060.datum380.root
  root2 := Elkies28.K28Q060.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41796, by decide⟩ ⟨41797, by decide⟩ ⟨41798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140637) = [(41796, 2), (41797, 2), (41798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ Elkies28.K28C208.rawData := by simp [Elkies28.K28C208.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum379 (mem208 Elkies28.K28Q060.datum379 hm0) ⟨41796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum380 (mem208 Elkies28.K28Q060.datum380 hm1) ⟨41797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum381 (mem208 Elkies28.K28Q060.datum381 hm2) ⟨41798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140637

namespace Row140638
local instance : Fact (Nat.Prime 504991) := ⟨Elkies28.K28Q060.datum383.prime⟩
noncomputable def split : SplitData 504991 where
  t0 := Elkies28.K28Q060.datum383.translatedRoot
  t1 := Elkies28.K28Q060.datum384.translatedRoot
  t2 := Elkies28.K28Q060.datum385.translatedRoot
  exponent := Elkies28.K28Q060.datum383.exponent
  root0 := Elkies28.K28Q060.datum383.root
  root1 := Elkies28.K28Q060.datum384.root
  root2 := Elkies28.K28Q060.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41800, by decide⟩ ⟨41801, by decide⟩ ⟨41802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140638) = [(41800, 2), (41801, 2), (41802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum383 (mem209 Elkies28.K28Q060.datum383 hm0) ⟨41800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum384 (mem209 Elkies28.K28Q060.datum384 hm1) ⟨41801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum385 (mem209 Elkies28.K28Q060.datum385 hm2) ⟨41802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140638

namespace Row140639
local instance : Fact (Nat.Prime 505061) := ⟨Elkies28.K28Q060.datum389.prime⟩
noncomputable def split : SplitData 505061 where
  t0 := Elkies28.K28Q060.datum389.translatedRoot
  t1 := Elkies28.K28Q060.datum390.translatedRoot
  t2 := Elkies28.K28Q060.datum391.translatedRoot
  exponent := Elkies28.K28Q060.datum389.exponent
  root0 := Elkies28.K28Q060.datum389.root
  root1 := Elkies28.K28Q060.datum390.root
  root2 := Elkies28.K28Q060.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41806, by decide⟩ ⟨41807, by decide⟩ ⟨41808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140639) = [(41806, 2), (41807, 2), (41808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum389 (mem209 Elkies28.K28Q060.datum389 hm0) ⟨41806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum390 (mem209 Elkies28.K28Q060.datum390 hm1) ⟨41807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum391 (mem209 Elkies28.K28Q060.datum391 hm2) ⟨41808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140639

namespace Row140640
local instance : Fact (Nat.Prime 505111) := ⟨Elkies28.K28Q060.datum394.prime⟩
noncomputable def split : SplitData 505111 where
  t0 := Elkies28.K28Q060.datum394.translatedRoot
  t1 := Elkies28.K28Q060.datum395.translatedRoot
  t2 := Elkies28.K28Q060.datum396.translatedRoot
  exponent := Elkies28.K28Q060.datum394.exponent
  root0 := Elkies28.K28Q060.datum394.root
  root1 := Elkies28.K28Q060.datum395.root
  root2 := Elkies28.K28Q060.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41811, by decide⟩ ⟨41812, by decide⟩ ⟨41813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140640) = [(41811, 2), (41812, 2), (41813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum394 (mem209 Elkies28.K28Q060.datum394 hm0) ⟨41811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum395 (mem209 Elkies28.K28Q060.datum395 hm1) ⟨41812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum396 (mem209 Elkies28.K28Q060.datum396 hm2) ⟨41813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140640

namespace Row140641
local instance : Fact (Nat.Prime 505117) := ⟨Elkies28.K28Q060.datum397.prime⟩
noncomputable def split : SplitData 505117 where
  t0 := Elkies28.K28Q060.datum397.translatedRoot
  t1 := Elkies28.K28Q060.datum398.translatedRoot
  t2 := Elkies28.K28Q060.datum399.translatedRoot
  exponent := Elkies28.K28Q060.datum397.exponent
  root0 := Elkies28.K28Q060.datum397.root
  root1 := Elkies28.K28Q060.datum398.root
  root2 := Elkies28.K28Q060.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41814, by decide⟩ ⟨41815, by decide⟩ ⟨41816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140641) = [(41814, 2), (41815, 2), (41816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q060.datum397 (mem209 Elkies28.K28Q060.datum397 hm0) ⟨41814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum398 (mem209 Elkies28.K28Q060.datum398 hm1) ⟨41815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q060.datum399 (mem209 Elkies28.K28Q060.datum399 hm2) ⟨41816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140641

namespace Row140642
local instance : Fact (Nat.Prime 505159) := ⟨Elkies28.K28Q061.datum002.prime⟩
noncomputable def split : SplitData 505159 where
  t0 := Elkies28.K28Q061.datum002.translatedRoot
  t1 := Elkies28.K28Q061.datum003.translatedRoot
  t2 := Elkies28.K28Q061.datum004.translatedRoot
  exponent := Elkies28.K28Q061.datum002.exponent
  root0 := Elkies28.K28Q061.datum002.root
  root1 := Elkies28.K28Q061.datum003.root
  root2 := Elkies28.K28Q061.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41819, by decide⟩ ⟨41820, by decide⟩ ⟨41821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140642) = [(41819, 2), (41820, 2), (41821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum002 (mem209 Elkies28.K28Q061.datum002 hm0) ⟨41819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum003 (mem209 Elkies28.K28Q061.datum003 hm1) ⟨41820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum004 (mem209 Elkies28.K28Q061.datum004 hm2) ⟨41821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140642

namespace Row140643
local instance : Fact (Nat.Prime 505321) := ⟨Elkies28.K28Q061.datum012.prime⟩
noncomputable def split : SplitData 505321 where
  t0 := Elkies28.K28Q061.datum012.translatedRoot
  t1 := Elkies28.K28Q061.datum013.translatedRoot
  t2 := Elkies28.K28Q061.datum014.translatedRoot
  exponent := Elkies28.K28Q061.datum012.exponent
  root0 := Elkies28.K28Q061.datum012.root
  root1 := Elkies28.K28Q061.datum013.root
  root2 := Elkies28.K28Q061.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41829, by decide⟩ ⟨41830, by decide⟩ ⟨41831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140643) = [(41829, 2), (41830, 2), (41831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum012 (mem209 Elkies28.K28Q061.datum012 hm0) ⟨41829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum013 (mem209 Elkies28.K28Q061.datum013 hm1) ⟨41830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum014 (mem209 Elkies28.K28Q061.datum014 hm2) ⟨41831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140643

namespace Row140644
local instance : Fact (Nat.Prime 505357) := ⟨Elkies28.K28Q061.datum016.prime⟩
noncomputable def split : SplitData 505357 where
  t0 := Elkies28.K28Q061.datum016.translatedRoot
  t1 := Elkies28.K28Q061.datum017.translatedRoot
  t2 := Elkies28.K28Q061.datum018.translatedRoot
  exponent := Elkies28.K28Q061.datum016.exponent
  root0 := Elkies28.K28Q061.datum016.root
  root1 := Elkies28.K28Q061.datum017.root
  root2 := Elkies28.K28Q061.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41833, by decide⟩ ⟨41834, by decide⟩ ⟨41835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140644) = [(41833, 2), (41834, 2), (41835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum016 (mem209 Elkies28.K28Q061.datum016 hm0) ⟨41833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum017 (mem209 Elkies28.K28Q061.datum017 hm1) ⟨41834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum018 (mem209 Elkies28.K28Q061.datum018 hm2) ⟨41835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140644

namespace Row140645
local instance : Fact (Nat.Prime 505469) := ⟨Elkies28.K28Q061.datum023.prime⟩
noncomputable def split : SplitData 505469 where
  t0 := Elkies28.K28Q061.datum023.translatedRoot
  t1 := Elkies28.K28Q061.datum024.translatedRoot
  t2 := Elkies28.K28Q061.datum025.translatedRoot
  exponent := Elkies28.K28Q061.datum023.exponent
  root0 := Elkies28.K28Q061.datum023.root
  root1 := Elkies28.K28Q061.datum024.root
  root2 := Elkies28.K28Q061.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41840, by decide⟩ ⟨41841, by decide⟩ ⟨41842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140645) = [(41840, 2), (41841, 2), (41842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum023 (mem209 Elkies28.K28Q061.datum023 hm0) ⟨41840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum024 (mem209 Elkies28.K28Q061.datum024 hm1) ⟨41841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum025 (mem209 Elkies28.K28Q061.datum025 hm2) ⟨41842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140645

namespace Row140646
local instance : Fact (Nat.Prime 505481) := ⟨Elkies28.K28Q061.datum026.prime⟩
noncomputable def split : SplitData 505481 where
  t0 := Elkies28.K28Q061.datum026.translatedRoot
  t1 := Elkies28.K28Q061.datum027.translatedRoot
  t2 := Elkies28.K28Q061.datum028.translatedRoot
  exponent := Elkies28.K28Q061.datum026.exponent
  root0 := Elkies28.K28Q061.datum026.root
  root1 := Elkies28.K28Q061.datum027.root
  root2 := Elkies28.K28Q061.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41843, by decide⟩ ⟨41844, by decide⟩ ⟨41845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140646) = [(41843, 2), (41844, 2), (41845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum026 (mem209 Elkies28.K28Q061.datum026 hm0) ⟨41843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum027 (mem209 Elkies28.K28Q061.datum027 hm1) ⟨41844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum028 (mem209 Elkies28.K28Q061.datum028 hm2) ⟨41845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140646

namespace Row140647
local instance : Fact (Nat.Prime 505523) := ⟨Elkies28.K28Q061.datum031.prime⟩
noncomputable def split : SplitData 505523 where
  t0 := Elkies28.K28Q061.datum031.translatedRoot
  t1 := Elkies28.K28Q061.datum032.translatedRoot
  t2 := Elkies28.K28Q061.datum033.translatedRoot
  exponent := Elkies28.K28Q061.datum031.exponent
  root0 := Elkies28.K28Q061.datum031.root
  root1 := Elkies28.K28Q061.datum032.root
  root2 := Elkies28.K28Q061.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41848, by decide⟩ ⟨41849, by decide⟩ ⟨41850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140647) = [(41848, 2), (41849, 2), (41850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ Elkies28.K28C209.rawData := by simp [Elkies28.K28C209.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q061.datum031 (mem209 Elkies28.K28Q061.datum031 hm0) ⟨41848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum032 (mem209 Elkies28.K28Q061.datum032 hm1) ⟨41849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q061.datum033 (mem209 Elkies28.K28Q061.datum033 hm2) ⟨41850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140647

def part000 : List (Fin 149155) := [rowFin 140548, rowFin 140549, rowFin 140550, rowFin 140551, rowFin 140552, rowFin 140553, rowFin 140554, rowFin 140555, rowFin 140556, rowFin 140557]

def part001 : List (Fin 149155) := [rowFin 140558, rowFin 140559, rowFin 140560, rowFin 140561, rowFin 140562, rowFin 140563, rowFin 140564, rowFin 140565, rowFin 140566, rowFin 140567]

def part002 : List (Fin 149155) := [rowFin 140568, rowFin 140569, rowFin 140570, rowFin 140571, rowFin 140572, rowFin 140573, rowFin 140574, rowFin 140575, rowFin 140576, rowFin 140577]

def part003 : List (Fin 149155) := [rowFin 140578, rowFin 140579, rowFin 140580, rowFin 140581, rowFin 140582, rowFin 140583, rowFin 140584, rowFin 140585, rowFin 140586, rowFin 140587]

def part004 : List (Fin 149155) := [rowFin 140588, rowFin 140589, rowFin 140590, rowFin 140591, rowFin 140592, rowFin 140593, rowFin 140594, rowFin 140595, rowFin 140596, rowFin 140597]

def part005 : List (Fin 149155) := [rowFin 140598, rowFin 140599, rowFin 140600, rowFin 140601, rowFin 140602, rowFin 140603, rowFin 140604, rowFin 140605, rowFin 140606, rowFin 140607]

def part006 : List (Fin 149155) := [rowFin 140608, rowFin 140609, rowFin 140610, rowFin 140611, rowFin 140612, rowFin 140613, rowFin 140614, rowFin 140615, rowFin 140616, rowFin 140617]

def part007 : List (Fin 149155) := [rowFin 140618, rowFin 140619, rowFin 140620, rowFin 140621, rowFin 140622, rowFin 140623, rowFin 140624, rowFin 140625, rowFin 140626, rowFin 140627]

def part008 : List (Fin 149155) := [rowFin 140628, rowFin 140629, rowFin 140630, rowFin 140631, rowFin 140632, rowFin 140633, rowFin 140634, rowFin 140635, rowFin 140636, rowFin 140637]

def part009 : List (Fin 149155) := [rowFin 140638, rowFin 140639, rowFin 140640, rowFin 140641, rowFin 140642, rowFin 140643, rowFin 140644, rowFin 140645, rowFin 140646, rowFin 140647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140548.done (And.intro Row140549.done (And.intro Row140550.done (And.intro Row140551.done (And.intro Row140552.done (And.intro Row140553.done (And.intro Row140554.done (And.intro Row140555.done (And.intro Row140556.done (Row140557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140558.done (And.intro Row140559.done (And.intro Row140560.done (And.intro Row140561.done (And.intro Row140562.done (And.intro Row140563.done (And.intro Row140564.done (And.intro Row140565.done (And.intro Row140566.done (Row140567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140568.done (And.intro Row140569.done (And.intro Row140570.done (And.intro Row140571.done (And.intro Row140572.done (And.intro Row140573.done (And.intro Row140574.done (And.intro Row140575.done (And.intro Row140576.done (Row140577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140578.done (And.intro Row140579.done (And.intro Row140580.done (And.intro Row140581.done (And.intro Row140582.done (And.intro Row140583.done (And.intro Row140584.done (And.intro Row140585.done (And.intro Row140586.done (Row140587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140588.done (And.intro Row140589.done (And.intro Row140590.done (And.intro Row140591.done (And.intro Row140592.done (And.intro Row140593.done (And.intro Row140594.done (And.intro Row140595.done (And.intro Row140596.done (Row140597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140598.done (And.intro Row140599.done (And.intro Row140600.done (And.intro Row140601.done (And.intro Row140602.done (And.intro Row140603.done (And.intro Row140604.done (And.intro Row140605.done (And.intro Row140606.done (Row140607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140608.done (And.intro Row140609.done (And.intro Row140610.done (And.intro Row140611.done (And.intro Row140612.done (And.intro Row140613.done (And.intro Row140614.done (And.intro Row140615.done (And.intro Row140616.done (Row140617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140618.done (And.intro Row140619.done (And.intro Row140620.done (And.intro Row140621.done (And.intro Row140622.done (And.intro Row140623.done (And.intro Row140624.done (And.intro Row140625.done (And.intro Row140626.done (Row140627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140628.done (And.intro Row140629.done (And.intro Row140630.done (And.intro Row140631.done (And.intro Row140632.done (And.intro Row140633.done (And.intro Row140634.done (And.intro Row140635.done (And.intro Row140636.done (Row140637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140638.done (And.intro Row140639.done (And.intro Row140640.done (And.intro Row140641.done (And.intro Row140642.done (And.intro Row140643.done (And.intro Row140644.done (And.intro Row140645.done (And.intro Row140646.done (Row140647.done)))))))))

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
end Elkies28.ScalarShards.G070
