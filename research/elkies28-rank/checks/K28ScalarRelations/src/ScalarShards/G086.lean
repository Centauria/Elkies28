import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z003
import roots.K28Z004

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G086
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem254 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C254.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem255 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C255.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))

private lemma mem256 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C256.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem257 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C257.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row142148
local instance : Fact (Nat.Prime 626623) := ⟨Elkies28.K28Z003.datum542.prime⟩
noncomputable def split : SplitData 626623 where
  t0 := Elkies28.K28Z003.datum542.translatedRoot
  t1 := Elkies28.K28Z003.datum543.translatedRoot
  t2 := Elkies28.K28Z003.datum544.translatedRoot
  exponent := Elkies28.K28Z003.datum542.exponent
  root0 := Elkies28.K28Z003.datum542.root
  root1 := Elkies28.K28Z003.datum543.root
  root2 := Elkies28.K28Z003.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50959, by decide⟩ ⟨50960, by decide⟩ ⟨50961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142148) = [(50959, 2), (50960, 2), (50961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum542 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum543 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum544 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum542 (mem254 Elkies28.K28Z003.datum542 hm0) ⟨50959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum543 (mem254 Elkies28.K28Z003.datum543 hm1) ⟨50960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum544 (mem254 Elkies28.K28Z003.datum544 hm2) ⟨50961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142148

namespace Row142149
local instance : Fact (Nat.Prime 626663) := ⟨Elkies28.K28Z003.datum547.prime⟩
noncomputable def split : SplitData 626663 where
  t0 := Elkies28.K28Z003.datum547.translatedRoot
  t1 := Elkies28.K28Z003.datum548.translatedRoot
  t2 := Elkies28.K28Z003.datum549.translatedRoot
  exponent := Elkies28.K28Z003.datum547.exponent
  root0 := Elkies28.K28Z003.datum547.root
  root1 := Elkies28.K28Z003.datum548.root
  root2 := Elkies28.K28Z003.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50964, by decide⟩ ⟨50965, by decide⟩ ⟨50966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142149) = [(50964, 2), (50965, 2), (50966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum547 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum548 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum549 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum547 (mem254 Elkies28.K28Z003.datum547 hm0) ⟨50964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum548 (mem254 Elkies28.K28Z003.datum548 hm1) ⟨50965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum549 (mem254 Elkies28.K28Z003.datum549 hm2) ⟨50966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142149

namespace Row142150
local instance : Fact (Nat.Prime 626701) := ⟨Elkies28.K28Z003.datum552.prime⟩
noncomputable def split : SplitData 626701 where
  t0 := Elkies28.K28Z003.datum552.translatedRoot
  t1 := Elkies28.K28Z003.datum553.translatedRoot
  t2 := Elkies28.K28Z003.datum554.translatedRoot
  exponent := Elkies28.K28Z003.datum552.exponent
  root0 := Elkies28.K28Z003.datum552.root
  root1 := Elkies28.K28Z003.datum553.root
  root2 := Elkies28.K28Z003.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50969, by decide⟩ ⟨50970, by decide⟩ ⟨50971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142150) = [(50969, 2), (50970, 2), (50971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum552 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum553 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum554 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum552 (mem254 Elkies28.K28Z003.datum552 hm0) ⟨50969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum553 (mem254 Elkies28.K28Z003.datum553 hm1) ⟨50970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum554 (mem254 Elkies28.K28Z003.datum554 hm2) ⟨50971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142150

namespace Row142151
local instance : Fact (Nat.Prime 626723) := ⟨Elkies28.K28Z003.datum557.prime⟩
noncomputable def split : SplitData 626723 where
  t0 := Elkies28.K28Z003.datum557.translatedRoot
  t1 := Elkies28.K28Z003.datum558.translatedRoot
  t2 := Elkies28.K28Z003.datum559.translatedRoot
  exponent := Elkies28.K28Z003.datum557.exponent
  root0 := Elkies28.K28Z003.datum557.root
  root1 := Elkies28.K28Z003.datum558.root
  root2 := Elkies28.K28Z003.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50974, by decide⟩ ⟨50975, by decide⟩ ⟨50976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142151) = [(50974, 2), (50975, 2), (50976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum557 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum558 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum559 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum557 (mem254 Elkies28.K28Z003.datum557 hm0) ⟨50974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum558 (mem254 Elkies28.K28Z003.datum558 hm1) ⟨50975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum559 (mem254 Elkies28.K28Z003.datum559 hm2) ⟨50976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142151

namespace Row142152
local instance : Fact (Nat.Prime 626761) := ⟨Elkies28.K28Z003.datum562.prime⟩
noncomputable def split : SplitData 626761 where
  t0 := Elkies28.K28Z003.datum562.translatedRoot
  t1 := Elkies28.K28Z003.datum563.translatedRoot
  t2 := Elkies28.K28Z003.datum564.translatedRoot
  exponent := Elkies28.K28Z003.datum562.exponent
  root0 := Elkies28.K28Z003.datum562.root
  root1 := Elkies28.K28Z003.datum563.root
  root2 := Elkies28.K28Z003.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50979, by decide⟩ ⟨50980, by decide⟩ ⟨50981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142152) = [(50979, 2), (50980, 2), (50981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum562 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum563 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum564 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum562 (mem254 Elkies28.K28Z003.datum562 hm0) ⟨50979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum563 (mem254 Elkies28.K28Z003.datum563 hm1) ⟨50980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum564 (mem254 Elkies28.K28Z003.datum564 hm2) ⟨50981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142152

namespace Row142153
local instance : Fact (Nat.Prime 626837) := ⟨Elkies28.K28Z003.datum567.prime⟩
noncomputable def split : SplitData 626837 where
  t0 := Elkies28.K28Z003.datum567.translatedRoot
  t1 := Elkies28.K28Z003.datum568.translatedRoot
  t2 := Elkies28.K28Z003.datum569.translatedRoot
  exponent := Elkies28.K28Z003.datum567.exponent
  root0 := Elkies28.K28Z003.datum567.root
  root1 := Elkies28.K28Z003.datum568.root
  root2 := Elkies28.K28Z003.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50984, by decide⟩ ⟨50985, by decide⟩ ⟨50986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142153) = [(50984, 2), (50985, 2), (50986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum567 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum568 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum569 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum567 (mem254 Elkies28.K28Z003.datum567 hm0) ⟨50984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum568 (mem254 Elkies28.K28Z003.datum568 hm1) ⟨50985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum569 (mem254 Elkies28.K28Z003.datum569 hm2) ⟨50986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142153

namespace Row142154
local instance : Fact (Nat.Prime 627017) := ⟨Elkies28.K28Z003.datum573.prime⟩
noncomputable def split : SplitData 627017 where
  t0 := Elkies28.K28Z003.datum573.translatedRoot
  t1 := Elkies28.K28Z003.datum574.translatedRoot
  t2 := Elkies28.K28Z003.datum575.translatedRoot
  exponent := Elkies28.K28Z003.datum573.exponent
  root0 := Elkies28.K28Z003.datum573.root
  root1 := Elkies28.K28Z003.datum574.root
  root2 := Elkies28.K28Z003.datum575.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50990, by decide⟩ ⟨50991, by decide⟩ ⟨50992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142154) = [(50990, 2), (50991, 2), (50992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum573 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum574 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum575 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum573 (mem254 Elkies28.K28Z003.datum573 hm0) ⟨50990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum574 (mem254 Elkies28.K28Z003.datum574 hm1) ⟨50991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum575 (mem254 Elkies28.K28Z003.datum575 hm2) ⟨50992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142154

namespace Row142155
local instance : Fact (Nat.Prime 627091) := ⟨Elkies28.K28Z003.datum581.prime⟩
noncomputable def split : SplitData 627091 where
  t0 := Elkies28.K28Z003.datum581.translatedRoot
  t1 := Elkies28.K28Z003.datum582.translatedRoot
  t2 := Elkies28.K28Z003.datum583.translatedRoot
  exponent := Elkies28.K28Z003.datum581.exponent
  root0 := Elkies28.K28Z003.datum581.root
  root1 := Elkies28.K28Z003.datum582.root
  root2 := Elkies28.K28Z003.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50998, by decide⟩ ⟨50999, by decide⟩ ⟨51000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142155) = [(50998, 2), (50999, 2), (51000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum581 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum582 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum583 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum581 (mem254 Elkies28.K28Z003.datum581 hm0) ⟨50998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum582 (mem254 Elkies28.K28Z003.datum582 hm1) ⟨50999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum583 (mem255 Elkies28.K28Z003.datum583 hm2) ⟨51000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142155

namespace Row142156
local instance : Fact (Nat.Prime 627271) := ⟨Elkies28.K28Z003.datum594.prime⟩
noncomputable def split : SplitData 627271 where
  t0 := Elkies28.K28Z003.datum594.translatedRoot
  t1 := Elkies28.K28Z003.datum595.translatedRoot
  t2 := Elkies28.K28Z003.datum596.translatedRoot
  exponent := Elkies28.K28Z003.datum594.exponent
  root0 := Elkies28.K28Z003.datum594.root
  root1 := Elkies28.K28Z003.datum595.root
  root2 := Elkies28.K28Z003.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51011, by decide⟩ ⟨51012, by decide⟩ ⟨51013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142156) = [(51011, 2), (51012, 2), (51013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum594 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum595 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum596 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum594 (mem255 Elkies28.K28Z003.datum594 hm0) ⟨51011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum595 (mem255 Elkies28.K28Z003.datum595 hm1) ⟨51012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum596 (mem255 Elkies28.K28Z003.datum596 hm2) ⟨51013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142156

namespace Row142157
local instance : Fact (Nat.Prime 627379) := ⟨Elkies28.K28Z003.datum599.prime⟩
noncomputable def split : SplitData 627379 where
  t0 := Elkies28.K28Z003.datum599.translatedRoot
  t1 := Elkies28.K28Z003.datum600.translatedRoot
  t2 := Elkies28.K28Z003.datum601.translatedRoot
  exponent := Elkies28.K28Z003.datum599.exponent
  root0 := Elkies28.K28Z003.datum599.root
  root1 := Elkies28.K28Z003.datum600.root
  root2 := Elkies28.K28Z003.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51016, by decide⟩ ⟨51017, by decide⟩ ⟨51018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142157) = [(51016, 2), (51017, 2), (51018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum599 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum600 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum601 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum599 (mem255 Elkies28.K28Z003.datum599 hm0) ⟨51016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum600 (mem255 Elkies28.K28Z003.datum600 hm1) ⟨51017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum601 (mem255 Elkies28.K28Z003.datum601 hm2) ⟨51018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142157

namespace Row142158
local instance : Fact (Nat.Prime 627383) := ⟨Elkies28.K28Z003.datum602.prime⟩
noncomputable def split : SplitData 627383 where
  t0 := Elkies28.K28Z003.datum602.translatedRoot
  t1 := Elkies28.K28Z003.datum603.translatedRoot
  t2 := Elkies28.K28Z003.datum604.translatedRoot
  exponent := Elkies28.K28Z003.datum602.exponent
  root0 := Elkies28.K28Z003.datum602.root
  root1 := Elkies28.K28Z003.datum603.root
  root2 := Elkies28.K28Z003.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51019, by decide⟩ ⟨51020, by decide⟩ ⟨51021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142158) = [(51019, 2), (51020, 2), (51021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum602 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum603 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum604 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum602 (mem255 Elkies28.K28Z003.datum602 hm0) ⟨51019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum603 (mem255 Elkies28.K28Z003.datum603 hm1) ⟨51020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum604 (mem255 Elkies28.K28Z003.datum604 hm2) ⟨51021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142158

namespace Row142159
local instance : Fact (Nat.Prime 627491) := ⟨Elkies28.K28Z003.datum609.prime⟩
noncomputable def split : SplitData 627491 where
  t0 := Elkies28.K28Z003.datum609.translatedRoot
  t1 := Elkies28.K28Z003.datum610.translatedRoot
  t2 := Elkies28.K28Z003.datum611.translatedRoot
  exponent := Elkies28.K28Z003.datum609.exponent
  root0 := Elkies28.K28Z003.datum609.root
  root1 := Elkies28.K28Z003.datum610.root
  root2 := Elkies28.K28Z003.datum611.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51026, by decide⟩ ⟨51027, by decide⟩ ⟨51028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142159) = [(51026, 2), (51027, 2), (51028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum609 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum610 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum611 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum609 (mem255 Elkies28.K28Z003.datum609 hm0) ⟨51026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum610 (mem255 Elkies28.K28Z003.datum610 hm1) ⟨51027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum611 (mem255 Elkies28.K28Z003.datum611 hm2) ⟨51028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142159

namespace Row142160
local instance : Fact (Nat.Prime 627659) := ⟨Elkies28.K28Z003.datum615.prime⟩
noncomputable def split : SplitData 627659 where
  t0 := Elkies28.K28Z003.datum615.translatedRoot
  t1 := Elkies28.K28Z003.datum616.translatedRoot
  t2 := Elkies28.K28Z003.datum617.translatedRoot
  exponent := Elkies28.K28Z003.datum615.exponent
  root0 := Elkies28.K28Z003.datum615.root
  root1 := Elkies28.K28Z003.datum616.root
  root2 := Elkies28.K28Z003.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51032, by decide⟩ ⟨51033, by decide⟩ ⟨51034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142160) = [(51032, 2), (51033, 2), (51034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum615 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum616 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum617 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum615 (mem255 Elkies28.K28Z003.datum615 hm0) ⟨51032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum616 (mem255 Elkies28.K28Z003.datum616 hm1) ⟨51033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum617 (mem255 Elkies28.K28Z003.datum617 hm2) ⟨51034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142160

namespace Row142161
local instance : Fact (Nat.Prime 627787) := ⟨Elkies28.K28Z003.datum624.prime⟩
noncomputable def split : SplitData 627787 where
  t0 := Elkies28.K28Z003.datum624.translatedRoot
  t1 := Elkies28.K28Z003.datum625.translatedRoot
  t2 := Elkies28.K28Z003.datum626.translatedRoot
  exponent := Elkies28.K28Z003.datum624.exponent
  root0 := Elkies28.K28Z003.datum624.root
  root1 := Elkies28.K28Z003.datum625.root
  root2 := Elkies28.K28Z003.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51041, by decide⟩ ⟨51042, by decide⟩ ⟨51043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142161) = [(51041, 2), (51042, 2), (51043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum624 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum625 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum626 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum624 (mem255 Elkies28.K28Z003.datum624 hm0) ⟨51041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum625 (mem255 Elkies28.K28Z003.datum625 hm1) ⟨51042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum626 (mem255 Elkies28.K28Z003.datum626 hm2) ⟨51043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142161

namespace Row142162
local instance : Fact (Nat.Prime 627901) := ⟨Elkies28.K28Z003.datum630.prime⟩
noncomputable def split : SplitData 627901 where
  t0 := Elkies28.K28Z003.datum630.translatedRoot
  t1 := Elkies28.K28Z003.datum631.translatedRoot
  t2 := Elkies28.K28Z003.datum632.translatedRoot
  exponent := Elkies28.K28Z003.datum630.exponent
  root0 := Elkies28.K28Z003.datum630.root
  root1 := Elkies28.K28Z003.datum631.root
  root2 := Elkies28.K28Z003.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51047, by decide⟩ ⟨51048, by decide⟩ ⟨51049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142162) = [(51047, 2), (51048, 2), (51049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum630 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum631 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum632 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum630 (mem255 Elkies28.K28Z003.datum630 hm0) ⟨51047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum631 (mem255 Elkies28.K28Z003.datum631 hm1) ⟨51048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum632 (mem255 Elkies28.K28Z003.datum632 hm2) ⟨51049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142162

namespace Row142163
local instance : Fact (Nat.Prime 627911) := ⟨Elkies28.K28Z003.datum633.prime⟩
noncomputable def split : SplitData 627911 where
  t0 := Elkies28.K28Z003.datum633.translatedRoot
  t1 := Elkies28.K28Z003.datum634.translatedRoot
  t2 := Elkies28.K28Z003.datum635.translatedRoot
  exponent := Elkies28.K28Z003.datum633.exponent
  root0 := Elkies28.K28Z003.datum633.root
  root1 := Elkies28.K28Z003.datum634.root
  root2 := Elkies28.K28Z003.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51050, by decide⟩ ⟨51051, by decide⟩ ⟨51052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142163) = [(51050, 2), (51051, 2), (51052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum633 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum634 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum635 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum633 (mem255 Elkies28.K28Z003.datum633 hm0) ⟨51050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum634 (mem255 Elkies28.K28Z003.datum634 hm1) ⟨51051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum635 (mem255 Elkies28.K28Z003.datum635 hm2) ⟨51052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142163

namespace Row142164
local instance : Fact (Nat.Prime 628021) := ⟨Elkies28.K28Z003.datum639.prime⟩
noncomputable def split : SplitData 628021 where
  t0 := Elkies28.K28Z003.datum639.translatedRoot
  t1 := Elkies28.K28Z003.datum640.translatedRoot
  t2 := Elkies28.K28Z003.datum641.translatedRoot
  exponent := Elkies28.K28Z003.datum639.exponent
  root0 := Elkies28.K28Z003.datum639.root
  root1 := Elkies28.K28Z003.datum640.root
  root2 := Elkies28.K28Z003.datum641.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51056, by decide⟩ ⟨51057, by decide⟩ ⟨51058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142164) = [(51056, 2), (51057, 2), (51058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum639 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum640 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum641 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum639 (mem255 Elkies28.K28Z003.datum639 hm0) ⟨51056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum640 (mem255 Elkies28.K28Z003.datum640 hm1) ⟨51057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum641 (mem255 Elkies28.K28Z003.datum641 hm2) ⟨51058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142164

namespace Row142165
local instance : Fact (Nat.Prime 628049) := ⟨Elkies28.K28Z003.datum643.prime⟩
noncomputable def split : SplitData 628049 where
  t0 := Elkies28.K28Z003.datum643.translatedRoot
  t1 := Elkies28.K28Z003.datum644.translatedRoot
  t2 := Elkies28.K28Z003.datum645.translatedRoot
  exponent := Elkies28.K28Z003.datum643.exponent
  root0 := Elkies28.K28Z003.datum643.root
  root1 := Elkies28.K28Z003.datum644.root
  root2 := Elkies28.K28Z003.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51060, by decide⟩ ⟨51061, by decide⟩ ⟨51062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142165) = [(51060, 2), (51061, 2), (51062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum643 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum644 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum645 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum643 (mem255 Elkies28.K28Z003.datum643 hm0) ⟨51060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum644 (mem255 Elkies28.K28Z003.datum644 hm1) ⟨51061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum645 (mem255 Elkies28.K28Z003.datum645 hm2) ⟨51062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142165

namespace Row142166
local instance : Fact (Nat.Prime 628057) := ⟨Elkies28.K28Z003.datum647.prime⟩
noncomputable def split : SplitData 628057 where
  t0 := Elkies28.K28Z003.datum647.translatedRoot
  t1 := Elkies28.K28Z003.datum648.translatedRoot
  t2 := Elkies28.K28Z003.datum649.translatedRoot
  exponent := Elkies28.K28Z003.datum647.exponent
  root0 := Elkies28.K28Z003.datum647.root
  root1 := Elkies28.K28Z003.datum648.root
  root2 := Elkies28.K28Z003.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51064, by decide⟩ ⟨51065, by decide⟩ ⟨51066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142166) = [(51064, 2), (51065, 2), (51066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum647 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum648 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum649 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum647 (mem255 Elkies28.K28Z003.datum647 hm0) ⟨51064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum648 (mem255 Elkies28.K28Z003.datum648 hm1) ⟨51065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum649 (mem255 Elkies28.K28Z003.datum649 hm2) ⟨51066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142166

namespace Row142167
local instance : Fact (Nat.Prime 628139) := ⟨Elkies28.K28Z003.datum653.prime⟩
noncomputable def split : SplitData 628139 where
  t0 := Elkies28.K28Z003.datum653.translatedRoot
  t1 := Elkies28.K28Z003.datum654.translatedRoot
  t2 := Elkies28.K28Z003.datum655.translatedRoot
  exponent := Elkies28.K28Z003.datum653.exponent
  root0 := Elkies28.K28Z003.datum653.root
  root1 := Elkies28.K28Z003.datum654.root
  root2 := Elkies28.K28Z003.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51070, by decide⟩ ⟨51071, by decide⟩ ⟨51072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142167) = [(51070, 2), (51071, 2), (51072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum653 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum654 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum655 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum653 (mem255 Elkies28.K28Z003.datum653 hm0) ⟨51070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum654 (mem255 Elkies28.K28Z003.datum654 hm1) ⟨51071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum655 (mem255 Elkies28.K28Z003.datum655 hm2) ⟨51072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142167

namespace Row142168
local instance : Fact (Nat.Prime 628217) := ⟨Elkies28.K28Z003.datum658.prime⟩
noncomputable def split : SplitData 628217 where
  t0 := Elkies28.K28Z003.datum658.translatedRoot
  t1 := Elkies28.K28Z003.datum659.translatedRoot
  t2 := Elkies28.K28Z003.datum660.translatedRoot
  exponent := Elkies28.K28Z003.datum658.exponent
  root0 := Elkies28.K28Z003.datum658.root
  root1 := Elkies28.K28Z003.datum659.root
  root2 := Elkies28.K28Z003.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51075, by decide⟩ ⟨51076, by decide⟩ ⟨51077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142168) = [(51075, 2), (51076, 2), (51077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum658 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum659 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum660 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum658 (mem255 Elkies28.K28Z003.datum658 hm0) ⟨51075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum659 (mem255 Elkies28.K28Z003.datum659 hm1) ⟨51076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum660 (mem255 Elkies28.K28Z003.datum660 hm2) ⟨51077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142168

namespace Row142169
local instance : Fact (Nat.Prime 628301) := ⟨Elkies28.K28Z003.datum664.prime⟩
noncomputable def split : SplitData 628301 where
  t0 := Elkies28.K28Z003.datum664.translatedRoot
  t1 := Elkies28.K28Z003.datum665.translatedRoot
  t2 := Elkies28.K28Z003.datum666.translatedRoot
  exponent := Elkies28.K28Z003.datum664.exponent
  root0 := Elkies28.K28Z003.datum664.root
  root1 := Elkies28.K28Z003.datum665.root
  root2 := Elkies28.K28Z003.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51081, by decide⟩ ⟨51082, by decide⟩ ⟨51083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142169) = [(51081, 2), (51082, 2), (51083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum664 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum665 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum666 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum664 (mem255 Elkies28.K28Z003.datum664 hm0) ⟨51081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum665 (mem255 Elkies28.K28Z003.datum665 hm1) ⟨51082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum666 (mem255 Elkies28.K28Z003.datum666 hm2) ⟨51083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142169

namespace Row142170
local instance : Fact (Nat.Prime 628319) := ⟨Elkies28.K28Z003.datum667.prime⟩
noncomputable def split : SplitData 628319 where
  t0 := Elkies28.K28Z003.datum667.translatedRoot
  t1 := Elkies28.K28Z003.datum668.translatedRoot
  t2 := Elkies28.K28Z003.datum669.translatedRoot
  exponent := Elkies28.K28Z003.datum667.exponent
  root0 := Elkies28.K28Z003.datum667.root
  root1 := Elkies28.K28Z003.datum668.root
  root2 := Elkies28.K28Z003.datum669.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51084, by decide⟩ ⟨51085, by decide⟩ ⟨51086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142170) = [(51084, 2), (51085, 2), (51086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum667 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum668 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum669 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum667 (mem255 Elkies28.K28Z003.datum667 hm0) ⟨51084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum668 (mem255 Elkies28.K28Z003.datum668 hm1) ⟨51085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum669 (mem255 Elkies28.K28Z003.datum669 hm2) ⟨51086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142170

namespace Row142171
local instance : Fact (Nat.Prime 628357) := ⟨Elkies28.K28Z003.datum670.prime⟩
noncomputable def split : SplitData 628357 where
  t0 := Elkies28.K28Z003.datum670.translatedRoot
  t1 := Elkies28.K28Z003.datum671.translatedRoot
  t2 := Elkies28.K28Z003.datum672.translatedRoot
  exponent := Elkies28.K28Z003.datum670.exponent
  root0 := Elkies28.K28Z003.datum670.root
  root1 := Elkies28.K28Z003.datum671.root
  root2 := Elkies28.K28Z003.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51087, by decide⟩ ⟨51088, by decide⟩ ⟨51089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142171) = [(51087, 2), (51088, 2), (51089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum670 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum671 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum672 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum670 (mem255 Elkies28.K28Z003.datum670 hm0) ⟨51087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum671 (mem255 Elkies28.K28Z003.datum671 hm1) ⟨51088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum672 (mem255 Elkies28.K28Z003.datum672 hm2) ⟨51089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142171

namespace Row142172
local instance : Fact (Nat.Prime 628363) := ⟨Elkies28.K28Z003.datum673.prime⟩
noncomputable def split : SplitData 628363 where
  t0 := Elkies28.K28Z003.datum673.translatedRoot
  t1 := Elkies28.K28Z003.datum674.translatedRoot
  t2 := Elkies28.K28Z003.datum675.translatedRoot
  exponent := Elkies28.K28Z003.datum673.exponent
  root0 := Elkies28.K28Z003.datum673.root
  root1 := Elkies28.K28Z003.datum674.root
  root2 := Elkies28.K28Z003.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51090, by decide⟩ ⟨51091, by decide⟩ ⟨51092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142172) = [(51090, 2), (51091, 2), (51092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum673 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum674 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum675 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum673 (mem255 Elkies28.K28Z003.datum673 hm0) ⟨51090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum674 (mem255 Elkies28.K28Z003.datum674 hm1) ⟨51091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum675 (mem255 Elkies28.K28Z003.datum675 hm2) ⟨51092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142172

namespace Row142173
local instance : Fact (Nat.Prime 628373) := ⟨Elkies28.K28Z003.datum676.prime⟩
noncomputable def split : SplitData 628373 where
  t0 := Elkies28.K28Z003.datum676.translatedRoot
  t1 := Elkies28.K28Z003.datum677.translatedRoot
  t2 := Elkies28.K28Z003.datum678.translatedRoot
  exponent := Elkies28.K28Z003.datum676.exponent
  root0 := Elkies28.K28Z003.datum676.root
  root1 := Elkies28.K28Z003.datum677.root
  root2 := Elkies28.K28Z003.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51093, by decide⟩ ⟨51094, by decide⟩ ⟨51095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142173) = [(51093, 2), (51094, 2), (51095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum676 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum677 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum678 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum676 (mem255 Elkies28.K28Z003.datum676 hm0) ⟨51093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum677 (mem255 Elkies28.K28Z003.datum677 hm1) ⟨51094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum678 (mem255 Elkies28.K28Z003.datum678 hm2) ⟨51095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142173

namespace Row142174
local instance : Fact (Nat.Prime 628391) := ⟨Elkies28.K28Z003.datum680.prime⟩
noncomputable def split : SplitData 628391 where
  t0 := Elkies28.K28Z003.datum680.translatedRoot
  t1 := Elkies28.K28Z003.datum681.translatedRoot
  t2 := Elkies28.K28Z003.datum682.translatedRoot
  exponent := Elkies28.K28Z003.datum680.exponent
  root0 := Elkies28.K28Z003.datum680.root
  root1 := Elkies28.K28Z003.datum681.root
  root2 := Elkies28.K28Z003.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51097, by decide⟩ ⟨51098, by decide⟩ ⟨51099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142174) = [(51097, 2), (51098, 2), (51099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum680 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum681 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum682 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum680 (mem255 Elkies28.K28Z003.datum680 hm0) ⟨51097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum681 (mem255 Elkies28.K28Z003.datum681 hm1) ⟨51098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum682 (mem255 Elkies28.K28Z003.datum682 hm2) ⟨51099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142174

namespace Row142175
local instance : Fact (Nat.Prime 628651) := ⟨Elkies28.K28Z003.datum692.prime⟩
noncomputable def split : SplitData 628651 where
  t0 := Elkies28.K28Z003.datum692.translatedRoot
  t1 := Elkies28.K28Z003.datum693.translatedRoot
  t2 := Elkies28.K28Z003.datum694.translatedRoot
  exponent := Elkies28.K28Z003.datum692.exponent
  root0 := Elkies28.K28Z003.datum692.root
  root1 := Elkies28.K28Z003.datum693.root
  root2 := Elkies28.K28Z003.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51109, by decide⟩ ⟨51110, by decide⟩ ⟨51111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142175) = [(51109, 2), (51110, 2), (51111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum692 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum693 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum694 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum692 (mem255 Elkies28.K28Z003.datum692 hm0) ⟨51109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum693 (mem255 Elkies28.K28Z003.datum693 hm1) ⟨51110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum694 (mem255 Elkies28.K28Z003.datum694 hm2) ⟨51111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142175

namespace Row142176
local instance : Fact (Nat.Prime 628673) := ⟨Elkies28.K28Z003.datum695.prime⟩
noncomputable def split : SplitData 628673 where
  t0 := Elkies28.K28Z003.datum695.translatedRoot
  t1 := Elkies28.K28Z003.datum696.translatedRoot
  t2 := Elkies28.K28Z003.datum697.translatedRoot
  exponent := Elkies28.K28Z003.datum695.exponent
  root0 := Elkies28.K28Z003.datum695.root
  root1 := Elkies28.K28Z003.datum696.root
  root2 := Elkies28.K28Z003.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51112, by decide⟩ ⟨51113, by decide⟩ ⟨51114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142176) = [(51112, 2), (51113, 2), (51114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum695 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum696 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum697 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum695 (mem255 Elkies28.K28Z003.datum695 hm0) ⟨51112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum696 (mem255 Elkies28.K28Z003.datum696 hm1) ⟨51113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum697 (mem255 Elkies28.K28Z003.datum697 hm2) ⟨51114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142176

namespace Row142177
local instance : Fact (Nat.Prime 628679) := ⟨Elkies28.K28Z003.datum698.prime⟩
noncomputable def split : SplitData 628679 where
  t0 := Elkies28.K28Z003.datum698.translatedRoot
  t1 := Elkies28.K28Z003.datum699.translatedRoot
  t2 := Elkies28.K28Z003.datum700.translatedRoot
  exponent := Elkies28.K28Z003.datum698.exponent
  root0 := Elkies28.K28Z003.datum698.root
  root1 := Elkies28.K28Z003.datum699.root
  root2 := Elkies28.K28Z003.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51115, by decide⟩ ⟨51116, by decide⟩ ⟨51117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142177) = [(51115, 2), (51116, 2), (51117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum698 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum699 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum700 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum698 (mem255 Elkies28.K28Z003.datum698 hm0) ⟨51115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum699 (mem255 Elkies28.K28Z003.datum699 hm1) ⟨51116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum700 (mem255 Elkies28.K28Z003.datum700 hm2) ⟨51117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142177

namespace Row142178
local instance : Fact (Nat.Prime 628861) := ⟨Elkies28.K28Z003.datum711.prime⟩
noncomputable def split : SplitData 628861 where
  t0 := Elkies28.K28Z003.datum711.translatedRoot
  t1 := Elkies28.K28Z003.datum712.translatedRoot
  t2 := Elkies28.K28Z003.datum713.translatedRoot
  exponent := Elkies28.K28Z003.datum711.exponent
  root0 := Elkies28.K28Z003.datum711.root
  root1 := Elkies28.K28Z003.datum712.root
  root2 := Elkies28.K28Z003.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51128, by decide⟩ ⟨51129, by decide⟩ ⟨51130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142178) = [(51128, 2), (51129, 2), (51130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum711 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum712 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum713 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum711 (mem255 Elkies28.K28Z003.datum711 hm0) ⟨51128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum712 (mem255 Elkies28.K28Z003.datum712 hm1) ⟨51129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum713 (mem255 Elkies28.K28Z003.datum713 hm2) ⟨51130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142178

namespace Row142179
local instance : Fact (Nat.Prime 629113) := ⟨Elkies28.K28Z003.datum728.prime⟩
noncomputable def split : SplitData 629113 where
  t0 := Elkies28.K28Z003.datum728.translatedRoot
  t1 := Elkies28.K28Z003.datum729.translatedRoot
  t2 := Elkies28.K28Z003.datum730.translatedRoot
  exponent := Elkies28.K28Z003.datum728.exponent
  root0 := Elkies28.K28Z003.datum728.root
  root1 := Elkies28.K28Z003.datum729.root
  root2 := Elkies28.K28Z003.datum730.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51145, by decide⟩ ⟨51146, by decide⟩ ⟨51147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142179) = [(51145, 2), (51146, 2), (51147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum728 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum729 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum730 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum728 (mem255 Elkies28.K28Z003.datum728 hm0) ⟨51145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum729 (mem255 Elkies28.K28Z003.datum729 hm1) ⟨51146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum730 (mem255 Elkies28.K28Z003.datum730 hm2) ⟨51147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142179

namespace Row142180
local instance : Fact (Nat.Prime 629137) := ⟨Elkies28.K28Z003.datum731.prime⟩
noncomputable def split : SplitData 629137 where
  t0 := Elkies28.K28Z003.datum731.translatedRoot
  t1 := Elkies28.K28Z003.datum732.translatedRoot
  t2 := Elkies28.K28Z003.datum733.translatedRoot
  exponent := Elkies28.K28Z003.datum731.exponent
  root0 := Elkies28.K28Z003.datum731.root
  root1 := Elkies28.K28Z003.datum732.root
  root2 := Elkies28.K28Z003.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51148, by decide⟩ ⟨51149, by decide⟩ ⟨51150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142180) = [(51148, 2), (51149, 2), (51150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum731 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum732 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum733 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum731 (mem255 Elkies28.K28Z003.datum731 hm0) ⟨51148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum732 (mem255 Elkies28.K28Z003.datum732 hm1) ⟨51149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum733 (mem255 Elkies28.K28Z003.datum733 hm2) ⟨51150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142180

namespace Row142181
local instance : Fact (Nat.Prime 629371) := ⟨Elkies28.K28Z003.datum737.prime⟩
noncomputable def split : SplitData 629371 where
  t0 := Elkies28.K28Z003.datum737.translatedRoot
  t1 := Elkies28.K28Z003.datum738.translatedRoot
  t2 := Elkies28.K28Z003.datum739.translatedRoot
  exponent := Elkies28.K28Z003.datum737.exponent
  root0 := Elkies28.K28Z003.datum737.root
  root1 := Elkies28.K28Z003.datum738.root
  root2 := Elkies28.K28Z003.datum739.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51154, by decide⟩ ⟨51155, by decide⟩ ⟨51156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142181) = [(51154, 2), (51155, 2), (51156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum737 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum738 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum739 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum737 (mem255 Elkies28.K28Z003.datum737 hm0) ⟨51154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum738 (mem255 Elkies28.K28Z003.datum738 hm1) ⟨51155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum739 (mem255 Elkies28.K28Z003.datum739 hm2) ⟨51156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142181

namespace Row142182
local instance : Fact (Nat.Prime 629383) := ⟨Elkies28.K28Z003.datum741.prime⟩
noncomputable def split : SplitData 629383 where
  t0 := Elkies28.K28Z003.datum741.translatedRoot
  t1 := Elkies28.K28Z003.datum742.translatedRoot
  t2 := Elkies28.K28Z003.datum743.translatedRoot
  exponent := Elkies28.K28Z003.datum741.exponent
  root0 := Elkies28.K28Z003.datum741.root
  root1 := Elkies28.K28Z003.datum742.root
  root2 := Elkies28.K28Z003.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51158, by decide⟩ ⟨51159, by decide⟩ ⟨51160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142182) = [(51158, 2), (51159, 2), (51160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum741 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum742 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum743 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum741 (mem255 Elkies28.K28Z003.datum741 hm0) ⟨51158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum742 (mem255 Elkies28.K28Z003.datum742 hm1) ⟨51159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum743 (mem255 Elkies28.K28Z003.datum743 hm2) ⟨51160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142182

namespace Row142183
local instance : Fact (Nat.Prime 629537) := ⟨Elkies28.K28Z003.datum750.prime⟩
noncomputable def split : SplitData 629537 where
  t0 := Elkies28.K28Z003.datum750.translatedRoot
  t1 := Elkies28.K28Z003.datum751.translatedRoot
  t2 := Elkies28.K28Z003.datum752.translatedRoot
  exponent := Elkies28.K28Z003.datum750.exponent
  root0 := Elkies28.K28Z003.datum750.root
  root1 := Elkies28.K28Z003.datum751.root
  root2 := Elkies28.K28Z003.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51167, by decide⟩ ⟨51168, by decide⟩ ⟨51169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142183) = [(51167, 2), (51168, 2), (51169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum750 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum751 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum752 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum750 (mem255 Elkies28.K28Z003.datum750 hm0) ⟨51167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum751 (mem255 Elkies28.K28Z003.datum751 hm1) ⟨51168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum752 (mem255 Elkies28.K28Z003.datum752 hm2) ⟨51169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142183

namespace Row142184
local instance : Fact (Nat.Prime 629567) := ⟨Elkies28.K28Z003.datum753.prime⟩
noncomputable def split : SplitData 629567 where
  t0 := Elkies28.K28Z003.datum753.translatedRoot
  t1 := Elkies28.K28Z003.datum754.translatedRoot
  t2 := Elkies28.K28Z003.datum755.translatedRoot
  exponent := Elkies28.K28Z003.datum753.exponent
  root0 := Elkies28.K28Z003.datum753.root
  root1 := Elkies28.K28Z003.datum754.root
  root2 := Elkies28.K28Z003.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51170, by decide⟩ ⟨51171, by decide⟩ ⟨51172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142184) = [(51170, 2), (51171, 2), (51172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum753 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum754 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum755 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum753 (mem255 Elkies28.K28Z003.datum753 hm0) ⟨51170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum754 (mem255 Elkies28.K28Z003.datum754 hm1) ⟨51171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum755 (mem255 Elkies28.K28Z003.datum755 hm2) ⟨51172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142184

namespace Row142185
local instance : Fact (Nat.Prime 629653) := ⟨Elkies28.K28Z003.datum761.prime⟩
noncomputable def split : SplitData 629653 where
  t0 := Elkies28.K28Z003.datum761.translatedRoot
  t1 := Elkies28.K28Z003.datum762.translatedRoot
  t2 := Elkies28.K28Z003.datum763.translatedRoot
  exponent := Elkies28.K28Z003.datum761.exponent
  root0 := Elkies28.K28Z003.datum761.root
  root1 := Elkies28.K28Z003.datum762.root
  root2 := Elkies28.K28Z003.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51178, by decide⟩ ⟨51179, by decide⟩ ⟨51180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142185) = [(51178, 2), (51179, 2), (51180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum761 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum762 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum763 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum761 (mem255 Elkies28.K28Z003.datum761 hm0) ⟨51178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum762 (mem255 Elkies28.K28Z003.datum762 hm1) ⟨51179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum763 (mem255 Elkies28.K28Z003.datum763 hm2) ⟨51180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142185

namespace Row142186
local instance : Fact (Nat.Prime 629743) := ⟨Elkies28.K28Z003.datum768.prime⟩
noncomputable def split : SplitData 629743 where
  t0 := Elkies28.K28Z003.datum768.translatedRoot
  t1 := Elkies28.K28Z003.datum769.translatedRoot
  t2 := Elkies28.K28Z003.datum770.translatedRoot
  exponent := Elkies28.K28Z003.datum768.exponent
  root0 := Elkies28.K28Z003.datum768.root
  root1 := Elkies28.K28Z003.datum769.root
  root2 := Elkies28.K28Z003.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51185, by decide⟩ ⟨51186, by decide⟩ ⟨51187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142186) = [(51185, 2), (51186, 2), (51187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum768 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum769 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum770 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum768 (mem255 Elkies28.K28Z003.datum768 hm0) ⟨51185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum769 (mem255 Elkies28.K28Z003.datum769 hm1) ⟨51186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum770 (mem255 Elkies28.K28Z003.datum770 hm2) ⟨51187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142186

namespace Row142187
local instance : Fact (Nat.Prime 629747) := ⟨Elkies28.K28Z003.datum771.prime⟩
noncomputable def split : SplitData 629747 where
  t0 := Elkies28.K28Z003.datum771.translatedRoot
  t1 := Elkies28.K28Z003.datum772.translatedRoot
  t2 := Elkies28.K28Z003.datum773.translatedRoot
  exponent := Elkies28.K28Z003.datum771.exponent
  root0 := Elkies28.K28Z003.datum771.root
  root1 := Elkies28.K28Z003.datum772.root
  root2 := Elkies28.K28Z003.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51188, by decide⟩ ⟨51189, by decide⟩ ⟨51190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142187) = [(51188, 2), (51189, 2), (51190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum771 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum772 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum773 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum771 (mem255 Elkies28.K28Z003.datum771 hm0) ⟨51188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum772 (mem255 Elkies28.K28Z003.datum772 hm1) ⟨51189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum773 (mem255 Elkies28.K28Z003.datum773 hm2) ⟨51190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142187

namespace Row142188
local instance : Fact (Nat.Prime 629767) := ⟨Elkies28.K28Z003.datum774.prime⟩
noncomputable def split : SplitData 629767 where
  t0 := Elkies28.K28Z003.datum774.translatedRoot
  t1 := Elkies28.K28Z003.datum775.translatedRoot
  t2 := Elkies28.K28Z003.datum776.translatedRoot
  exponent := Elkies28.K28Z003.datum774.exponent
  root0 := Elkies28.K28Z003.datum774.root
  root1 := Elkies28.K28Z003.datum775.root
  root2 := Elkies28.K28Z003.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51191, by decide⟩ ⟨51192, by decide⟩ ⟨51193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142188) = [(51191, 2), (51192, 2), (51193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum774 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum775 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum776 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum774 (mem255 Elkies28.K28Z003.datum774 hm0) ⟨51191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum775 (mem255 Elkies28.K28Z003.datum775 hm1) ⟨51192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum776 (mem255 Elkies28.K28Z003.datum776 hm2) ⟨51193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142188

namespace Row142189
local instance : Fact (Nat.Prime 629773) := ⟨Elkies28.K28Z003.datum777.prime⟩
noncomputable def split : SplitData 629773 where
  t0 := Elkies28.K28Z003.datum777.translatedRoot
  t1 := Elkies28.K28Z003.datum778.translatedRoot
  t2 := Elkies28.K28Z003.datum779.translatedRoot
  exponent := Elkies28.K28Z003.datum777.exponent
  root0 := Elkies28.K28Z003.datum777.root
  root1 := Elkies28.K28Z003.datum778.root
  root2 := Elkies28.K28Z003.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51194, by decide⟩ ⟨51195, by decide⟩ ⟨51196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142189) = [(51194, 2), (51195, 2), (51196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum777 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum778 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum779 ∈ Elkies28.K28C255.rawData := by simp [Elkies28.K28C255.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum777 (mem255 Elkies28.K28Z003.datum777 hm0) ⟨51194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum778 (mem255 Elkies28.K28Z003.datum778 hm1) ⟨51195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum779 (mem255 Elkies28.K28Z003.datum779 hm2) ⟨51196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142189

namespace Row142190
local instance : Fact (Nat.Prime 629873) := ⟨Elkies28.K28Z003.datum783.prime⟩
noncomputable def split : SplitData 629873 where
  t0 := Elkies28.K28Z003.datum783.translatedRoot
  t1 := Elkies28.K28Z003.datum784.translatedRoot
  t2 := Elkies28.K28Z003.datum785.translatedRoot
  exponent := Elkies28.K28Z003.datum783.exponent
  root0 := Elkies28.K28Z003.datum783.root
  root1 := Elkies28.K28Z003.datum784.root
  root2 := Elkies28.K28Z003.datum785.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51200, by decide⟩ ⟨51201, by decide⟩ ⟨51202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142190) = [(51200, 2), (51201, 2), (51202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum783 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum784 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum785 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum783 (mem256 Elkies28.K28Z003.datum783 hm0) ⟨51200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum784 (mem256 Elkies28.K28Z003.datum784 hm1) ⟨51201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum785 (mem256 Elkies28.K28Z003.datum785 hm2) ⟨51202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142190

namespace Row142191
local instance : Fact (Nat.Prime 629897) := ⟨Elkies28.K28Z003.datum786.prime⟩
noncomputable def split : SplitData 629897 where
  t0 := Elkies28.K28Z003.datum786.translatedRoot
  t1 := Elkies28.K28Z003.datum787.translatedRoot
  t2 := Elkies28.K28Z003.datum788.translatedRoot
  exponent := Elkies28.K28Z003.datum786.exponent
  root0 := Elkies28.K28Z003.datum786.root
  root1 := Elkies28.K28Z003.datum787.root
  root2 := Elkies28.K28Z003.datum788.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51203, by decide⟩ ⟨51204, by decide⟩ ⟨51205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142191) = [(51203, 2), (51204, 2), (51205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum786 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum787 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum788 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum786 (mem256 Elkies28.K28Z003.datum786 hm0) ⟨51203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum787 (mem256 Elkies28.K28Z003.datum787 hm1) ⟨51204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum788 (mem256 Elkies28.K28Z003.datum788 hm2) ⟨51205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142191

namespace Row142192
local instance : Fact (Nat.Prime 629963) := ⟨Elkies28.K28Z003.datum791.prime⟩
noncomputable def split : SplitData 629963 where
  t0 := Elkies28.K28Z003.datum791.translatedRoot
  t1 := Elkies28.K28Z003.datum792.translatedRoot
  t2 := Elkies28.K28Z003.datum793.translatedRoot
  exponent := Elkies28.K28Z003.datum791.exponent
  root0 := Elkies28.K28Z003.datum791.root
  root1 := Elkies28.K28Z003.datum792.root
  root2 := Elkies28.K28Z003.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51208, by decide⟩ ⟨51209, by decide⟩ ⟨51210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142192) = [(51208, 2), (51209, 2), (51210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum791 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum792 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum793 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum791 (mem256 Elkies28.K28Z003.datum791 hm0) ⟨51208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum792 (mem256 Elkies28.K28Z003.datum792 hm1) ⟨51209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum793 (mem256 Elkies28.K28Z003.datum793 hm2) ⟨51210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142192

namespace Row142193
local instance : Fact (Nat.Prime 629977) := ⟨Elkies28.K28Z003.datum794.prime⟩
noncomputable def split : SplitData 629977 where
  t0 := Elkies28.K28Z003.datum794.translatedRoot
  t1 := Elkies28.K28Z003.datum795.translatedRoot
  t2 := Elkies28.K28Z003.datum796.translatedRoot
  exponent := Elkies28.K28Z003.datum794.exponent
  root0 := Elkies28.K28Z003.datum794.root
  root1 := Elkies28.K28Z003.datum795.root
  root2 := Elkies28.K28Z003.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51211, by decide⟩ ⟨51212, by decide⟩ ⟨51213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142193) = [(51211, 2), (51212, 2), (51213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum794 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum795 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum796 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum794 (mem256 Elkies28.K28Z003.datum794 hm0) ⟨51211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum795 (mem256 Elkies28.K28Z003.datum795 hm1) ⟨51212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum796 (mem256 Elkies28.K28Z003.datum796 hm2) ⟨51213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142193

namespace Row142194
local instance : Fact (Nat.Prime 630101) := ⟨Elkies28.K28Z003.datum804.prime⟩
noncomputable def split : SplitData 630101 where
  t0 := Elkies28.K28Z003.datum804.translatedRoot
  t1 := Elkies28.K28Z003.datum805.translatedRoot
  t2 := Elkies28.K28Z003.datum806.translatedRoot
  exponent := Elkies28.K28Z003.datum804.exponent
  root0 := Elkies28.K28Z003.datum804.root
  root1 := Elkies28.K28Z003.datum805.root
  root2 := Elkies28.K28Z003.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51221, by decide⟩ ⟨51222, by decide⟩ ⟨51223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142194) = [(51221, 2), (51222, 2), (51223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum804 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum805 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum806 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum804 (mem256 Elkies28.K28Z003.datum804 hm0) ⟨51221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum805 (mem256 Elkies28.K28Z003.datum805 hm1) ⟨51222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum806 (mem256 Elkies28.K28Z003.datum806 hm2) ⟨51223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142194

namespace Row142195
local instance : Fact (Nat.Prime 630467) := ⟨Elkies28.K28Z003.datum821.prime⟩
noncomputable def split : SplitData 630467 where
  t0 := Elkies28.K28Z003.datum821.translatedRoot
  t1 := Elkies28.K28Z003.datum822.translatedRoot
  t2 := Elkies28.K28Z003.datum823.translatedRoot
  exponent := Elkies28.K28Z003.datum821.exponent
  root0 := Elkies28.K28Z003.datum821.root
  root1 := Elkies28.K28Z003.datum822.root
  root2 := Elkies28.K28Z003.datum823.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51238, by decide⟩ ⟨51239, by decide⟩ ⟨51240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142195) = [(51238, 2), (51239, 2), (51240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum821 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum822 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum823 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum821 (mem256 Elkies28.K28Z003.datum821 hm0) ⟨51238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum822 (mem256 Elkies28.K28Z003.datum822 hm1) ⟨51239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum823 (mem256 Elkies28.K28Z003.datum823 hm2) ⟨51240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142195

namespace Row142196
local instance : Fact (Nat.Prime 630493) := ⟨Elkies28.K28Z003.datum824.prime⟩
noncomputable def split : SplitData 630493 where
  t0 := Elkies28.K28Z003.datum824.translatedRoot
  t1 := Elkies28.K28Z003.datum825.translatedRoot
  t2 := Elkies28.K28Z003.datum826.translatedRoot
  exponent := Elkies28.K28Z003.datum824.exponent
  root0 := Elkies28.K28Z003.datum824.root
  root1 := Elkies28.K28Z003.datum825.root
  root2 := Elkies28.K28Z003.datum826.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51241, by decide⟩ ⟨51242, by decide⟩ ⟨51243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142196) = [(51241, 2), (51242, 2), (51243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum824 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum825 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum824 (mem256 Elkies28.K28Z003.datum824 hm0) ⟨51241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum825 (mem256 Elkies28.K28Z003.datum825 hm1) ⟨51242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum826 (mem256 Elkies28.K28Z003.datum826 hm2) ⟨51243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142196

namespace Row142197
local instance : Fact (Nat.Prime 630523) := ⟨Elkies28.K28Z003.datum827.prime⟩
noncomputable def split : SplitData 630523 where
  t0 := Elkies28.K28Z003.datum827.translatedRoot
  t1 := Elkies28.K28Z003.datum828.translatedRoot
  t2 := Elkies28.K28Z003.datum829.translatedRoot
  exponent := Elkies28.K28Z003.datum827.exponent
  root0 := Elkies28.K28Z003.datum827.root
  root1 := Elkies28.K28Z003.datum828.root
  root2 := Elkies28.K28Z003.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51244, by decide⟩ ⟨51245, by decide⟩ ⟨51246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142197) = [(51244, 2), (51245, 2), (51246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum827 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum828 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum829 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum827 (mem256 Elkies28.K28Z003.datum827 hm0) ⟨51244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum828 (mem256 Elkies28.K28Z003.datum828 hm1) ⟨51245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum829 (mem256 Elkies28.K28Z003.datum829 hm2) ⟨51246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142197

namespace Row142198
local instance : Fact (Nat.Prime 630677) := ⟨Elkies28.K28Z003.datum834.prime⟩
noncomputable def split : SplitData 630677 where
  t0 := Elkies28.K28Z003.datum834.translatedRoot
  t1 := Elkies28.K28Z003.datum835.translatedRoot
  t2 := Elkies28.K28Z003.datum836.translatedRoot
  exponent := Elkies28.K28Z003.datum834.exponent
  root0 := Elkies28.K28Z003.datum834.root
  root1 := Elkies28.K28Z003.datum835.root
  root2 := Elkies28.K28Z003.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51251, by decide⟩ ⟨51252, by decide⟩ ⟨51253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142198) = [(51251, 2), (51252, 2), (51253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum834 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum835 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum836 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum834 (mem256 Elkies28.K28Z003.datum834 hm0) ⟨51251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum835 (mem256 Elkies28.K28Z003.datum835 hm1) ⟨51252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum836 (mem256 Elkies28.K28Z003.datum836 hm2) ⟨51253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142198

namespace Row142199
local instance : Fact (Nat.Prime 630701) := ⟨Elkies28.K28Z003.datum837.prime⟩
noncomputable def split : SplitData 630701 where
  t0 := Elkies28.K28Z003.datum837.translatedRoot
  t1 := Elkies28.K28Z003.datum838.translatedRoot
  t2 := Elkies28.K28Z003.datum839.translatedRoot
  exponent := Elkies28.K28Z003.datum837.exponent
  root0 := Elkies28.K28Z003.datum837.root
  root1 := Elkies28.K28Z003.datum838.root
  root2 := Elkies28.K28Z003.datum839.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51254, by decide⟩ ⟨51255, by decide⟩ ⟨51256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142199) = [(51254, 2), (51255, 2), (51256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum837 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum838 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum839 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum837 (mem256 Elkies28.K28Z003.datum837 hm0) ⟨51254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum838 (mem256 Elkies28.K28Z003.datum838 hm1) ⟨51255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum839 (mem256 Elkies28.K28Z003.datum839 hm2) ⟨51256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142199

namespace Row142200
local instance : Fact (Nat.Prime 630823) := ⟨Elkies28.K28Z003.datum845.prime⟩
noncomputable def split : SplitData 630823 where
  t0 := Elkies28.K28Z003.datum845.translatedRoot
  t1 := Elkies28.K28Z003.datum846.translatedRoot
  t2 := Elkies28.K28Z003.datum847.translatedRoot
  exponent := Elkies28.K28Z003.datum845.exponent
  root0 := Elkies28.K28Z003.datum845.root
  root1 := Elkies28.K28Z003.datum846.root
  root2 := Elkies28.K28Z003.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51262, by decide⟩ ⟨51263, by decide⟩ ⟨51264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142200) = [(51262, 2), (51263, 2), (51264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum845 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum846 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum847 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum845 (mem256 Elkies28.K28Z003.datum845 hm0) ⟨51262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum846 (mem256 Elkies28.K28Z003.datum846 hm1) ⟨51263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum847 (mem256 Elkies28.K28Z003.datum847 hm2) ⟨51264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142200

namespace Row142201
local instance : Fact (Nat.Prime 630871) := ⟨Elkies28.K28Z003.datum849.prime⟩
noncomputable def split : SplitData 630871 where
  t0 := Elkies28.K28Z003.datum849.translatedRoot
  t1 := Elkies28.K28Z003.datum850.translatedRoot
  t2 := Elkies28.K28Z003.datum851.translatedRoot
  exponent := Elkies28.K28Z003.datum849.exponent
  root0 := Elkies28.K28Z003.datum849.root
  root1 := Elkies28.K28Z003.datum850.root
  root2 := Elkies28.K28Z003.datum851.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51266, by decide⟩ ⟨51267, by decide⟩ ⟨51268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142201) = [(51266, 2), (51267, 2), (51268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum849 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum850 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum851 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum849 (mem256 Elkies28.K28Z003.datum849 hm0) ⟨51266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum850 (mem256 Elkies28.K28Z003.datum850 hm1) ⟨51267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum851 (mem256 Elkies28.K28Z003.datum851 hm2) ⟨51268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142201

namespace Row142202
local instance : Fact (Nat.Prime 630907) := ⟨Elkies28.K28Z003.datum853.prime⟩
noncomputable def split : SplitData 630907 where
  t0 := Elkies28.K28Z003.datum853.translatedRoot
  t1 := Elkies28.K28Z003.datum854.translatedRoot
  t2 := Elkies28.K28Z003.datum855.translatedRoot
  exponent := Elkies28.K28Z003.datum853.exponent
  root0 := Elkies28.K28Z003.datum853.root
  root1 := Elkies28.K28Z003.datum854.root
  root2 := Elkies28.K28Z003.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51270, by decide⟩ ⟨51271, by decide⟩ ⟨51272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142202) = [(51270, 2), (51271, 2), (51272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum853 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum854 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum855 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum853 (mem256 Elkies28.K28Z003.datum853 hm0) ⟨51270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum854 (mem256 Elkies28.K28Z003.datum854 hm1) ⟨51271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum855 (mem256 Elkies28.K28Z003.datum855 hm2) ⟨51272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142202

namespace Row142203
local instance : Fact (Nat.Prime 630919) := ⟨Elkies28.K28Z003.datum856.prime⟩
noncomputable def split : SplitData 630919 where
  t0 := Elkies28.K28Z003.datum856.translatedRoot
  t1 := Elkies28.K28Z003.datum857.translatedRoot
  t2 := Elkies28.K28Z003.datum858.translatedRoot
  exponent := Elkies28.K28Z003.datum856.exponent
  root0 := Elkies28.K28Z003.datum856.root
  root1 := Elkies28.K28Z003.datum857.root
  root2 := Elkies28.K28Z003.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51273, by decide⟩ ⟨51274, by decide⟩ ⟨51275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142203) = [(51273, 2), (51274, 2), (51275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum856 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum857 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum858 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum856 (mem256 Elkies28.K28Z003.datum856 hm0) ⟨51273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum857 (mem256 Elkies28.K28Z003.datum857 hm1) ⟨51274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum858 (mem256 Elkies28.K28Z003.datum858 hm2) ⟨51275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142203

namespace Row142204
local instance : Fact (Nat.Prime 631013) := ⟨Elkies28.K28Z003.datum861.prime⟩
noncomputable def split : SplitData 631013 where
  t0 := Elkies28.K28Z003.datum861.translatedRoot
  t1 := Elkies28.K28Z003.datum862.translatedRoot
  t2 := Elkies28.K28Z003.datum863.translatedRoot
  exponent := Elkies28.K28Z003.datum861.exponent
  root0 := Elkies28.K28Z003.datum861.root
  root1 := Elkies28.K28Z003.datum862.root
  root2 := Elkies28.K28Z003.datum863.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51278, by decide⟩ ⟨51279, by decide⟩ ⟨51280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142204) = [(51278, 2), (51279, 2), (51280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum861 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum862 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum863 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum861 (mem256 Elkies28.K28Z003.datum861 hm0) ⟨51278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum862 (mem256 Elkies28.K28Z003.datum862 hm1) ⟨51279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum863 (mem256 Elkies28.K28Z003.datum863 hm2) ⟨51280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142204

namespace Row142205
local instance : Fact (Nat.Prime 631039) := ⟨Elkies28.K28Z003.datum864.prime⟩
noncomputable def split : SplitData 631039 where
  t0 := Elkies28.K28Z003.datum864.translatedRoot
  t1 := Elkies28.K28Z003.datum865.translatedRoot
  t2 := Elkies28.K28Z003.datum866.translatedRoot
  exponent := Elkies28.K28Z003.datum864.exponent
  root0 := Elkies28.K28Z003.datum864.root
  root1 := Elkies28.K28Z003.datum865.root
  root2 := Elkies28.K28Z003.datum866.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51281, by decide⟩ ⟨51282, by decide⟩ ⟨51283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142205) = [(51281, 2), (51282, 2), (51283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum864 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum865 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum866 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum864 (mem256 Elkies28.K28Z003.datum864 hm0) ⟨51281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum865 (mem256 Elkies28.K28Z003.datum865 hm1) ⟨51282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum866 (mem256 Elkies28.K28Z003.datum866 hm2) ⟨51283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142205

namespace Row142206
local instance : Fact (Nat.Prime 631249) := ⟨Elkies28.K28Z003.datum877.prime⟩
noncomputable def split : SplitData 631249 where
  t0 := Elkies28.K28Z003.datum877.translatedRoot
  t1 := Elkies28.K28Z003.datum878.translatedRoot
  t2 := Elkies28.K28Z003.datum879.translatedRoot
  exponent := Elkies28.K28Z003.datum877.exponent
  root0 := Elkies28.K28Z003.datum877.root
  root1 := Elkies28.K28Z003.datum878.root
  root2 := Elkies28.K28Z003.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51294, by decide⟩ ⟨51295, by decide⟩ ⟨51296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142206) = [(51294, 2), (51295, 2), (51296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum877 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum878 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum879 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum877 (mem256 Elkies28.K28Z003.datum877 hm0) ⟨51294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum878 (mem256 Elkies28.K28Z003.datum878 hm1) ⟨51295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum879 (mem256 Elkies28.K28Z003.datum879 hm2) ⟨51296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142206

namespace Row142207
local instance : Fact (Nat.Prime 631307) := ⟨Elkies28.K28Z003.datum882.prime⟩
noncomputable def split : SplitData 631307 where
  t0 := Elkies28.K28Z003.datum882.translatedRoot
  t1 := Elkies28.K28Z003.datum883.translatedRoot
  t2 := Elkies28.K28Z003.datum884.translatedRoot
  exponent := Elkies28.K28Z003.datum882.exponent
  root0 := Elkies28.K28Z003.datum882.root
  root1 := Elkies28.K28Z003.datum883.root
  root2 := Elkies28.K28Z003.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51299, by decide⟩ ⟨51300, by decide⟩ ⟨51301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142207) = [(51299, 2), (51300, 2), (51301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum882 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum883 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum884 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum882 (mem256 Elkies28.K28Z003.datum882 hm0) ⟨51299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum883 (mem256 Elkies28.K28Z003.datum883 hm1) ⟨51300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum884 (mem256 Elkies28.K28Z003.datum884 hm2) ⟨51301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142207

namespace Row142208
local instance : Fact (Nat.Prime 631339) := ⟨Elkies28.K28Z003.datum885.prime⟩
noncomputable def split : SplitData 631339 where
  t0 := Elkies28.K28Z003.datum885.translatedRoot
  t1 := Elkies28.K28Z003.datum886.translatedRoot
  t2 := Elkies28.K28Z003.datum887.translatedRoot
  exponent := Elkies28.K28Z003.datum885.exponent
  root0 := Elkies28.K28Z003.datum885.root
  root1 := Elkies28.K28Z003.datum886.root
  root2 := Elkies28.K28Z003.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51302, by decide⟩ ⟨51303, by decide⟩ ⟨51304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142208) = [(51302, 2), (51303, 2), (51304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum885 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum886 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum887 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum885 (mem256 Elkies28.K28Z003.datum885 hm0) ⟨51302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum886 (mem256 Elkies28.K28Z003.datum886 hm1) ⟨51303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum887 (mem256 Elkies28.K28Z003.datum887 hm2) ⟨51304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142208

namespace Row142209
local instance : Fact (Nat.Prime 631409) := ⟨Elkies28.K28Z003.datum891.prime⟩
noncomputable def split : SplitData 631409 where
  t0 := Elkies28.K28Z003.datum891.translatedRoot
  t1 := Elkies28.K28Z003.datum892.translatedRoot
  t2 := Elkies28.K28Z003.datum893.translatedRoot
  exponent := Elkies28.K28Z003.datum891.exponent
  root0 := Elkies28.K28Z003.datum891.root
  root1 := Elkies28.K28Z003.datum892.root
  root2 := Elkies28.K28Z003.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51308, by decide⟩ ⟨51309, by decide⟩ ⟨51310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142209) = [(51308, 2), (51309, 2), (51310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum891 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum893 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum891 (mem256 Elkies28.K28Z003.datum891 hm0) ⟨51308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum892 (mem256 Elkies28.K28Z003.datum892 hm1) ⟨51309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum893 (mem256 Elkies28.K28Z003.datum893 hm2) ⟨51310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142209

namespace Row142210
local instance : Fact (Nat.Prime 631483) := ⟨Elkies28.K28Z003.datum898.prime⟩
noncomputable def split : SplitData 631483 where
  t0 := Elkies28.K28Z003.datum898.translatedRoot
  t1 := Elkies28.K28Z003.datum899.translatedRoot
  t2 := Elkies28.K28Z003.datum900.translatedRoot
  exponent := Elkies28.K28Z003.datum898.exponent
  root0 := Elkies28.K28Z003.datum898.root
  root1 := Elkies28.K28Z003.datum899.root
  root2 := Elkies28.K28Z003.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51315, by decide⟩ ⟨51316, by decide⟩ ⟨51317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142210) = [(51315, 2), (51316, 2), (51317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum898 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum899 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum900 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum898 (mem256 Elkies28.K28Z003.datum898 hm0) ⟨51315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum899 (mem256 Elkies28.K28Z003.datum899 hm1) ⟨51316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum900 (mem256 Elkies28.K28Z003.datum900 hm2) ⟨51317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142210

namespace Row142211
local instance : Fact (Nat.Prime 631507) := ⟨Elkies28.K28Z003.datum902.prime⟩
noncomputable def split : SplitData 631507 where
  t0 := Elkies28.K28Z003.datum902.translatedRoot
  t1 := Elkies28.K28Z003.datum903.translatedRoot
  t2 := Elkies28.K28Z003.datum904.translatedRoot
  exponent := Elkies28.K28Z003.datum902.exponent
  root0 := Elkies28.K28Z003.datum902.root
  root1 := Elkies28.K28Z003.datum903.root
  root2 := Elkies28.K28Z003.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51319, by decide⟩ ⟨51320, by decide⟩ ⟨51321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142211) = [(51319, 2), (51320, 2), (51321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum902 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum903 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum904 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum902 (mem256 Elkies28.K28Z003.datum902 hm0) ⟨51319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum903 (mem256 Elkies28.K28Z003.datum903 hm1) ⟨51320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum904 (mem256 Elkies28.K28Z003.datum904 hm2) ⟨51321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142211

namespace Row142212
local instance : Fact (Nat.Prime 631597) := ⟨Elkies28.K28Z003.datum910.prime⟩
noncomputable def split : SplitData 631597 where
  t0 := Elkies28.K28Z003.datum910.translatedRoot
  t1 := Elkies28.K28Z003.datum911.translatedRoot
  t2 := Elkies28.K28Z003.datum912.translatedRoot
  exponent := Elkies28.K28Z003.datum910.exponent
  root0 := Elkies28.K28Z003.datum910.root
  root1 := Elkies28.K28Z003.datum911.root
  root2 := Elkies28.K28Z003.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51327, by decide⟩ ⟨51328, by decide⟩ ⟨51329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142212) = [(51327, 2), (51328, 2), (51329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum910 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum911 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum912 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum910 (mem256 Elkies28.K28Z003.datum910 hm0) ⟨51327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum911 (mem256 Elkies28.K28Z003.datum911 hm1) ⟨51328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum912 (mem256 Elkies28.K28Z003.datum912 hm2) ⟨51329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142212

namespace Row142213
local instance : Fact (Nat.Prime 631643) := ⟨Elkies28.K28Z003.datum914.prime⟩
noncomputable def split : SplitData 631643 where
  t0 := Elkies28.K28Z003.datum914.translatedRoot
  t1 := Elkies28.K28Z003.datum915.translatedRoot
  t2 := Elkies28.K28Z003.datum916.translatedRoot
  exponent := Elkies28.K28Z003.datum914.exponent
  root0 := Elkies28.K28Z003.datum914.root
  root1 := Elkies28.K28Z003.datum915.root
  root2 := Elkies28.K28Z003.datum916.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51331, by decide⟩ ⟨51332, by decide⟩ ⟨51333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142213) = [(51331, 2), (51332, 2), (51333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum914 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum915 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum916 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum914 (mem256 Elkies28.K28Z003.datum914 hm0) ⟨51331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum915 (mem256 Elkies28.K28Z003.datum915 hm1) ⟨51332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum916 (mem256 Elkies28.K28Z003.datum916 hm2) ⟨51333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142213

namespace Row142214
local instance : Fact (Nat.Prime 631681) := ⟨Elkies28.K28Z003.datum918.prime⟩
noncomputable def split : SplitData 631681 where
  t0 := Elkies28.K28Z003.datum918.translatedRoot
  t1 := Elkies28.K28Z003.datum919.translatedRoot
  t2 := Elkies28.K28Z003.datum920.translatedRoot
  exponent := Elkies28.K28Z003.datum918.exponent
  root0 := Elkies28.K28Z003.datum918.root
  root1 := Elkies28.K28Z003.datum919.root
  root2 := Elkies28.K28Z003.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51335, by decide⟩ ⟨51336, by decide⟩ ⟨51337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142214) = [(51335, 2), (51336, 2), (51337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum918 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum919 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum920 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum918 (mem256 Elkies28.K28Z003.datum918 hm0) ⟨51335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum919 (mem256 Elkies28.K28Z003.datum919 hm1) ⟨51336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum920 (mem256 Elkies28.K28Z003.datum920 hm2) ⟨51337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142214

namespace Row142215
local instance : Fact (Nat.Prime 631711) := ⟨Elkies28.K28Z003.datum921.prime⟩
noncomputable def split : SplitData 631711 where
  t0 := Elkies28.K28Z003.datum921.translatedRoot
  t1 := Elkies28.K28Z003.datum922.translatedRoot
  t2 := Elkies28.K28Z003.datum923.translatedRoot
  exponent := Elkies28.K28Z003.datum921.exponent
  root0 := Elkies28.K28Z003.datum921.root
  root1 := Elkies28.K28Z003.datum922.root
  root2 := Elkies28.K28Z003.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51338, by decide⟩ ⟨51339, by decide⟩ ⟨51340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142215) = [(51338, 2), (51339, 2), (51340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum921 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum922 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum923 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum921 (mem256 Elkies28.K28Z003.datum921 hm0) ⟨51338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum922 (mem256 Elkies28.K28Z003.datum922 hm1) ⟨51339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum923 (mem256 Elkies28.K28Z003.datum923 hm2) ⟨51340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142215

namespace Row142216
local instance : Fact (Nat.Prime 631723) := ⟨Elkies28.K28Z003.datum924.prime⟩
noncomputable def split : SplitData 631723 where
  t0 := Elkies28.K28Z003.datum924.translatedRoot
  t1 := Elkies28.K28Z003.datum925.translatedRoot
  t2 := Elkies28.K28Z003.datum926.translatedRoot
  exponent := Elkies28.K28Z003.datum924.exponent
  root0 := Elkies28.K28Z003.datum924.root
  root1 := Elkies28.K28Z003.datum925.root
  root2 := Elkies28.K28Z003.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51341, by decide⟩ ⟨51342, by decide⟩ ⟨51343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142216) = [(51341, 2), (51342, 2), (51343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum924 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum925 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum926 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum924 (mem256 Elkies28.K28Z003.datum924 hm0) ⟨51341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum925 (mem256 Elkies28.K28Z003.datum925 hm1) ⟨51342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum926 (mem256 Elkies28.K28Z003.datum926 hm2) ⟨51343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142216

namespace Row142217
local instance : Fact (Nat.Prime 631739) := ⟨Elkies28.K28Z003.datum928.prime⟩
noncomputable def split : SplitData 631739 where
  t0 := Elkies28.K28Z003.datum928.translatedRoot
  t1 := Elkies28.K28Z003.datum929.translatedRoot
  t2 := Elkies28.K28Z003.datum930.translatedRoot
  exponent := Elkies28.K28Z003.datum928.exponent
  root0 := Elkies28.K28Z003.datum928.root
  root1 := Elkies28.K28Z003.datum929.root
  root2 := Elkies28.K28Z003.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51345, by decide⟩ ⟨51346, by decide⟩ ⟨51347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142217) = [(51345, 2), (51346, 2), (51347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum928 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum929 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum930 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum928 (mem256 Elkies28.K28Z003.datum928 hm0) ⟨51345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum929 (mem256 Elkies28.K28Z003.datum929 hm1) ⟨51346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum930 (mem256 Elkies28.K28Z003.datum930 hm2) ⟨51347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142217

namespace Row142218
local instance : Fact (Nat.Prime 631853) := ⟨Elkies28.K28Z003.datum936.prime⟩
noncomputable def split : SplitData 631853 where
  t0 := Elkies28.K28Z003.datum936.translatedRoot
  t1 := Elkies28.K28Z003.datum937.translatedRoot
  t2 := Elkies28.K28Z003.datum938.translatedRoot
  exponent := Elkies28.K28Z003.datum936.exponent
  root0 := Elkies28.K28Z003.datum936.root
  root1 := Elkies28.K28Z003.datum937.root
  root2 := Elkies28.K28Z003.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51353, by decide⟩ ⟨51354, by decide⟩ ⟨51355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142218) = [(51353, 2), (51354, 2), (51355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum936 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum937 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum938 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum936 (mem256 Elkies28.K28Z003.datum936 hm0) ⟨51353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum937 (mem256 Elkies28.K28Z003.datum937 hm1) ⟨51354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum938 (mem256 Elkies28.K28Z003.datum938 hm2) ⟨51355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142218

namespace Row142219
local instance : Fact (Nat.Prime 631931) := ⟨Elkies28.K28Z003.datum943.prime⟩
noncomputable def split : SplitData 631931 where
  t0 := Elkies28.K28Z003.datum943.translatedRoot
  t1 := Elkies28.K28Z003.datum944.translatedRoot
  t2 := Elkies28.K28Z003.datum945.translatedRoot
  exponent := Elkies28.K28Z003.datum943.exponent
  root0 := Elkies28.K28Z003.datum943.root
  root1 := Elkies28.K28Z003.datum944.root
  root2 := Elkies28.K28Z003.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51360, by decide⟩ ⟨51361, by decide⟩ ⟨51362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142219) = [(51360, 2), (51361, 2), (51362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum943 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum944 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum945 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum943 (mem256 Elkies28.K28Z003.datum943 hm0) ⟨51360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum944 (mem256 Elkies28.K28Z003.datum944 hm1) ⟨51361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum945 (mem256 Elkies28.K28Z003.datum945 hm2) ⟨51362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142219

namespace Row142220
local instance : Fact (Nat.Prime 631979) := ⟨Elkies28.K28Z003.datum947.prime⟩
noncomputable def split : SplitData 631979 where
  t0 := Elkies28.K28Z003.datum947.translatedRoot
  t1 := Elkies28.K28Z003.datum948.translatedRoot
  t2 := Elkies28.K28Z003.datum949.translatedRoot
  exponent := Elkies28.K28Z003.datum947.exponent
  root0 := Elkies28.K28Z003.datum947.root
  root1 := Elkies28.K28Z003.datum948.root
  root2 := Elkies28.K28Z003.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51364, by decide⟩ ⟨51365, by decide⟩ ⟨51366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142220) = [(51364, 2), (51365, 2), (51366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum947 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum948 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum949 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum947 (mem256 Elkies28.K28Z003.datum947 hm0) ⟨51364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum948 (mem256 Elkies28.K28Z003.datum948 hm1) ⟨51365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum949 (mem256 Elkies28.K28Z003.datum949 hm2) ⟨51366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142220

namespace Row142221
local instance : Fact (Nat.Prime 632029) := ⟨Elkies28.K28Z003.datum953.prime⟩
noncomputable def split : SplitData 632029 where
  t0 := Elkies28.K28Z003.datum953.translatedRoot
  t1 := Elkies28.K28Z003.datum954.translatedRoot
  t2 := Elkies28.K28Z003.datum955.translatedRoot
  exponent := Elkies28.K28Z003.datum953.exponent
  root0 := Elkies28.K28Z003.datum953.root
  root1 := Elkies28.K28Z003.datum954.root
  root2 := Elkies28.K28Z003.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51370, by decide⟩ ⟨51371, by decide⟩ ⟨51372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142221) = [(51370, 2), (51371, 2), (51372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum953 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum954 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum955 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum953 (mem256 Elkies28.K28Z003.datum953 hm0) ⟨51370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum954 (mem256 Elkies28.K28Z003.datum954 hm1) ⟨51371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum955 (mem256 Elkies28.K28Z003.datum955 hm2) ⟨51372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142221

namespace Row142222
local instance : Fact (Nat.Prime 632041) := ⟨Elkies28.K28Z003.datum956.prime⟩
noncomputable def split : SplitData 632041 where
  t0 := Elkies28.K28Z003.datum956.translatedRoot
  t1 := Elkies28.K28Z003.datum957.translatedRoot
  t2 := Elkies28.K28Z003.datum958.translatedRoot
  exponent := Elkies28.K28Z003.datum956.exponent
  root0 := Elkies28.K28Z003.datum956.root
  root1 := Elkies28.K28Z003.datum957.root
  root2 := Elkies28.K28Z003.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51373, by decide⟩ ⟨51374, by decide⟩ ⟨51375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142222) = [(51373, 2), (51374, 2), (51375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum956 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum957 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum958 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum956 (mem256 Elkies28.K28Z003.datum956 hm0) ⟨51373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum957 (mem256 Elkies28.K28Z003.datum957 hm1) ⟨51374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum958 (mem256 Elkies28.K28Z003.datum958 hm2) ⟨51375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142222

namespace Row142223
local instance : Fact (Nat.Prime 632141) := ⟨Elkies28.K28Z003.datum961.prime⟩
noncomputable def split : SplitData 632141 where
  t0 := Elkies28.K28Z003.datum961.translatedRoot
  t1 := Elkies28.K28Z003.datum962.translatedRoot
  t2 := Elkies28.K28Z003.datum963.translatedRoot
  exponent := Elkies28.K28Z003.datum961.exponent
  root0 := Elkies28.K28Z003.datum961.root
  root1 := Elkies28.K28Z003.datum962.root
  root2 := Elkies28.K28Z003.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51378, by decide⟩ ⟨51379, by decide⟩ ⟨51380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142223) = [(51378, 2), (51379, 2), (51380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum961 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum962 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum963 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum961 (mem256 Elkies28.K28Z003.datum961 hm0) ⟨51378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum962 (mem256 Elkies28.K28Z003.datum962 hm1) ⟨51379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum963 (mem256 Elkies28.K28Z003.datum963 hm2) ⟨51380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142223

namespace Row142224
local instance : Fact (Nat.Prime 632251) := ⟨Elkies28.K28Z003.datum970.prime⟩
noncomputable def split : SplitData 632251 where
  t0 := Elkies28.K28Z003.datum970.translatedRoot
  t1 := Elkies28.K28Z003.datum971.translatedRoot
  t2 := Elkies28.K28Z003.datum972.translatedRoot
  exponent := Elkies28.K28Z003.datum970.exponent
  root0 := Elkies28.K28Z003.datum970.root
  root1 := Elkies28.K28Z003.datum971.root
  root2 := Elkies28.K28Z003.datum972.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51387, by decide⟩ ⟨51388, by decide⟩ ⟨51389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142224) = [(51387, 2), (51388, 2), (51389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum970 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum971 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum972 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum970 (mem256 Elkies28.K28Z003.datum970 hm0) ⟨51387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum971 (mem256 Elkies28.K28Z003.datum971 hm1) ⟨51388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum972 (mem256 Elkies28.K28Z003.datum972 hm2) ⟨51389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142224

namespace Row142225
local instance : Fact (Nat.Prime 632323) := ⟨Elkies28.K28Z003.datum973.prime⟩
noncomputable def split : SplitData 632323 where
  t0 := Elkies28.K28Z003.datum973.translatedRoot
  t1 := Elkies28.K28Z003.datum974.translatedRoot
  t2 := Elkies28.K28Z003.datum975.translatedRoot
  exponent := Elkies28.K28Z003.datum973.exponent
  root0 := Elkies28.K28Z003.datum973.root
  root1 := Elkies28.K28Z003.datum974.root
  root2 := Elkies28.K28Z003.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51390, by decide⟩ ⟨51391, by decide⟩ ⟨51392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142225) = [(51390, 2), (51391, 2), (51392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum973 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum974 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum975 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum973 (mem256 Elkies28.K28Z003.datum973 hm0) ⟨51390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum974 (mem256 Elkies28.K28Z003.datum974 hm1) ⟨51391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum975 (mem256 Elkies28.K28Z003.datum975 hm2) ⟨51392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142225

namespace Row142226
local instance : Fact (Nat.Prime 632329) := ⟨Elkies28.K28Z003.datum977.prime⟩
noncomputable def split : SplitData 632329 where
  t0 := Elkies28.K28Z003.datum977.translatedRoot
  t1 := Elkies28.K28Z003.datum978.translatedRoot
  t2 := Elkies28.K28Z003.datum979.translatedRoot
  exponent := Elkies28.K28Z003.datum977.exponent
  root0 := Elkies28.K28Z003.datum977.root
  root1 := Elkies28.K28Z003.datum978.root
  root2 := Elkies28.K28Z003.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51394, by decide⟩ ⟨51395, by decide⟩ ⟨51396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142226) = [(51394, 2), (51395, 2), (51396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum977 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum978 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum979 ∈ Elkies28.K28C256.rawData := by simp [Elkies28.K28C256.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum977 (mem256 Elkies28.K28Z003.datum977 hm0) ⟨51394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum978 (mem256 Elkies28.K28Z003.datum978 hm1) ⟨51395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum979 (mem256 Elkies28.K28Z003.datum979 hm2) ⟨51396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142226

namespace Row142227
local instance : Fact (Nat.Prime 632393) := ⟨Elkies28.K28Z003.datum984.prime⟩
noncomputable def split : SplitData 632393 where
  t0 := Elkies28.K28Z003.datum984.translatedRoot
  t1 := Elkies28.K28Z003.datum985.translatedRoot
  t2 := Elkies28.K28Z003.datum986.translatedRoot
  exponent := Elkies28.K28Z003.datum984.exponent
  root0 := Elkies28.K28Z003.datum984.root
  root1 := Elkies28.K28Z003.datum985.root
  root2 := Elkies28.K28Z003.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51401, by decide⟩ ⟨51402, by decide⟩ ⟨51403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142227) = [(51401, 2), (51402, 2), (51403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum984 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum985 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum986 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum984 (mem257 Elkies28.K28Z003.datum984 hm0) ⟨51401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum985 (mem257 Elkies28.K28Z003.datum985 hm1) ⟨51402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum986 (mem257 Elkies28.K28Z003.datum986 hm2) ⟨51403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142227

namespace Row142228
local instance : Fact (Nat.Prime 632591) := ⟨Elkies28.K28Z003.datum993.prime⟩
noncomputable def split : SplitData 632591 where
  t0 := Elkies28.K28Z003.datum993.translatedRoot
  t1 := Elkies28.K28Z003.datum994.translatedRoot
  t2 := Elkies28.K28Z003.datum995.translatedRoot
  exponent := Elkies28.K28Z003.datum993.exponent
  root0 := Elkies28.K28Z003.datum993.root
  root1 := Elkies28.K28Z003.datum994.root
  root2 := Elkies28.K28Z003.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51410, by decide⟩ ⟨51411, by decide⟩ ⟨51412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142228) = [(51410, 2), (51411, 2), (51412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum993 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum994 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum995 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum993 (mem257 Elkies28.K28Z003.datum993 hm0) ⟨51410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum994 (mem257 Elkies28.K28Z003.datum994 hm1) ⟨51411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum995 (mem257 Elkies28.K28Z003.datum995 hm2) ⟨51412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142228

namespace Row142229
local instance : Fact (Nat.Prime 632669) := ⟨Elkies28.K28Z003.datum999.prime⟩
noncomputable def split : SplitData 632669 where
  t0 := Elkies28.K28Z003.datum999.translatedRoot
  t1 := Elkies28.K28Z004.datum000.translatedRoot
  t2 := Elkies28.K28Z004.datum001.translatedRoot
  exponent := Elkies28.K28Z003.datum999.exponent
  root0 := Elkies28.K28Z003.datum999.root
  root1 := Elkies28.K28Z004.datum000.root
  root2 := Elkies28.K28Z004.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51416, by decide⟩ ⟨51417, by decide⟩ ⟨51418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142229) = [(51416, 2), (51417, 2), (51418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum999 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum000 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum001 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum999 (mem257 Elkies28.K28Z003.datum999 hm0) ⟨51416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum000 (mem257 Elkies28.K28Z004.datum000 hm1) ⟨51417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum001 (mem257 Elkies28.K28Z004.datum001 hm2) ⟨51418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142229

namespace Row142230
local instance : Fact (Nat.Prime 632699) := ⟨Elkies28.K28Z004.datum002.prime⟩
noncomputable def split : SplitData 632699 where
  t0 := Elkies28.K28Z004.datum002.translatedRoot
  t1 := Elkies28.K28Z004.datum003.translatedRoot
  t2 := Elkies28.K28Z004.datum004.translatedRoot
  exponent := Elkies28.K28Z004.datum002.exponent
  root0 := Elkies28.K28Z004.datum002.root
  root1 := Elkies28.K28Z004.datum003.root
  root2 := Elkies28.K28Z004.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51419, by decide⟩ ⟨51420, by decide⟩ ⟨51421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142230) = [(51419, 2), (51420, 2), (51421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum002 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum003 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum004 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum002 (mem257 Elkies28.K28Z004.datum002 hm0) ⟨51419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum003 (mem257 Elkies28.K28Z004.datum003 hm1) ⟨51420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum004 (mem257 Elkies28.K28Z004.datum004 hm2) ⟨51421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142230

namespace Row142231
local instance : Fact (Nat.Prime 632717) := ⟨Elkies28.K28Z004.datum006.prime⟩
noncomputable def split : SplitData 632717 where
  t0 := Elkies28.K28Z004.datum006.translatedRoot
  t1 := Elkies28.K28Z004.datum007.translatedRoot
  t2 := Elkies28.K28Z004.datum008.translatedRoot
  exponent := Elkies28.K28Z004.datum006.exponent
  root0 := Elkies28.K28Z004.datum006.root
  root1 := Elkies28.K28Z004.datum007.root
  root2 := Elkies28.K28Z004.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51423, by decide⟩ ⟨51424, by decide⟩ ⟨51425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142231) = [(51423, 2), (51424, 2), (51425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum006 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum007 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum008 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum006 (mem257 Elkies28.K28Z004.datum006 hm0) ⟨51423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum007 (mem257 Elkies28.K28Z004.datum007 hm1) ⟨51424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum008 (mem257 Elkies28.K28Z004.datum008 hm2) ⟨51425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142231

namespace Row142232
local instance : Fact (Nat.Prime 632743) := ⟨Elkies28.K28Z004.datum009.prime⟩
noncomputable def split : SplitData 632743 where
  t0 := Elkies28.K28Z004.datum009.translatedRoot
  t1 := Elkies28.K28Z004.datum010.translatedRoot
  t2 := Elkies28.K28Z004.datum011.translatedRoot
  exponent := Elkies28.K28Z004.datum009.exponent
  root0 := Elkies28.K28Z004.datum009.root
  root1 := Elkies28.K28Z004.datum010.root
  root2 := Elkies28.K28Z004.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51426, by decide⟩ ⟨51427, by decide⟩ ⟨51428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142232) = [(51426, 2), (51427, 2), (51428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum009 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum010 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum011 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum009 (mem257 Elkies28.K28Z004.datum009 hm0) ⟨51426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum010 (mem257 Elkies28.K28Z004.datum010 hm1) ⟨51427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum011 (mem257 Elkies28.K28Z004.datum011 hm2) ⟨51428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142232

namespace Row142233
local instance : Fact (Nat.Prime 632843) := ⟨Elkies28.K28Z004.datum013.prime⟩
noncomputable def split : SplitData 632843 where
  t0 := Elkies28.K28Z004.datum013.translatedRoot
  t1 := Elkies28.K28Z004.datum014.translatedRoot
  t2 := Elkies28.K28Z004.datum015.translatedRoot
  exponent := Elkies28.K28Z004.datum013.exponent
  root0 := Elkies28.K28Z004.datum013.root
  root1 := Elkies28.K28Z004.datum014.root
  root2 := Elkies28.K28Z004.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51430, by decide⟩ ⟨51431, by decide⟩ ⟨51432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142233) = [(51430, 2), (51431, 2), (51432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum013 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum014 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum015 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum013 (mem257 Elkies28.K28Z004.datum013 hm0) ⟨51430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum014 (mem257 Elkies28.K28Z004.datum014 hm1) ⟨51431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum015 (mem257 Elkies28.K28Z004.datum015 hm2) ⟨51432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142233

namespace Row142234
local instance : Fact (Nat.Prime 633037) := ⟨Elkies28.K28Z004.datum024.prime⟩
noncomputable def split : SplitData 633037 where
  t0 := Elkies28.K28Z004.datum024.translatedRoot
  t1 := Elkies28.K28Z004.datum025.translatedRoot
  t2 := Elkies28.K28Z004.datum026.translatedRoot
  exponent := Elkies28.K28Z004.datum024.exponent
  root0 := Elkies28.K28Z004.datum024.root
  root1 := Elkies28.K28Z004.datum025.root
  root2 := Elkies28.K28Z004.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51441, by decide⟩ ⟨51442, by decide⟩ ⟨51443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142234) = [(51441, 2), (51442, 2), (51443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum024 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum025 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum026 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum024 (mem257 Elkies28.K28Z004.datum024 hm0) ⟨51441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum025 (mem257 Elkies28.K28Z004.datum025 hm1) ⟨51442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum026 (mem257 Elkies28.K28Z004.datum026 hm2) ⟨51443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142234

namespace Row142235
local instance : Fact (Nat.Prime 633209) := ⟨Elkies28.K28Z004.datum032.prime⟩
noncomputable def split : SplitData 633209 where
  t0 := Elkies28.K28Z004.datum032.translatedRoot
  t1 := Elkies28.K28Z004.datum033.translatedRoot
  t2 := Elkies28.K28Z004.datum034.translatedRoot
  exponent := Elkies28.K28Z004.datum032.exponent
  root0 := Elkies28.K28Z004.datum032.root
  root1 := Elkies28.K28Z004.datum033.root
  root2 := Elkies28.K28Z004.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51449, by decide⟩ ⟨51450, by decide⟩ ⟨51451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142235) = [(51449, 2), (51450, 2), (51451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum032 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum033 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum034 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum032 (mem257 Elkies28.K28Z004.datum032 hm0) ⟨51449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum033 (mem257 Elkies28.K28Z004.datum033 hm1) ⟨51450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum034 (mem257 Elkies28.K28Z004.datum034 hm2) ⟨51451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142235

namespace Row142236
local instance : Fact (Nat.Prime 633263) := ⟨Elkies28.K28Z004.datum036.prime⟩
noncomputable def split : SplitData 633263 where
  t0 := Elkies28.K28Z004.datum036.translatedRoot
  t1 := Elkies28.K28Z004.datum037.translatedRoot
  t2 := Elkies28.K28Z004.datum038.translatedRoot
  exponent := Elkies28.K28Z004.datum036.exponent
  root0 := Elkies28.K28Z004.datum036.root
  root1 := Elkies28.K28Z004.datum037.root
  root2 := Elkies28.K28Z004.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51453, by decide⟩ ⟨51454, by decide⟩ ⟨51455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142236) = [(51453, 2), (51454, 2), (51455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum036 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum037 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum038 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum036 (mem257 Elkies28.K28Z004.datum036 hm0) ⟨51453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum037 (mem257 Elkies28.K28Z004.datum037 hm1) ⟨51454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum038 (mem257 Elkies28.K28Z004.datum038 hm2) ⟨51455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142236

namespace Row142237
local instance : Fact (Nat.Prime 633271) := ⟨Elkies28.K28Z004.datum039.prime⟩
noncomputable def split : SplitData 633271 where
  t0 := Elkies28.K28Z004.datum039.translatedRoot
  t1 := Elkies28.K28Z004.datum040.translatedRoot
  t2 := Elkies28.K28Z004.datum041.translatedRoot
  exponent := Elkies28.K28Z004.datum039.exponent
  root0 := Elkies28.K28Z004.datum039.root
  root1 := Elkies28.K28Z004.datum040.root
  root2 := Elkies28.K28Z004.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51456, by decide⟩ ⟨51457, by decide⟩ ⟨51458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142237) = [(51456, 2), (51457, 2), (51458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum039 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum040 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum041 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum039 (mem257 Elkies28.K28Z004.datum039 hm0) ⟨51456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum040 (mem257 Elkies28.K28Z004.datum040 hm1) ⟨51457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum041 (mem257 Elkies28.K28Z004.datum041 hm2) ⟨51458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142237

namespace Row142238
local instance : Fact (Nat.Prime 633497) := ⟨Elkies28.K28Z004.datum052.prime⟩
noncomputable def split : SplitData 633497 where
  t0 := Elkies28.K28Z004.datum052.translatedRoot
  t1 := Elkies28.K28Z004.datum053.translatedRoot
  t2 := Elkies28.K28Z004.datum054.translatedRoot
  exponent := Elkies28.K28Z004.datum052.exponent
  root0 := Elkies28.K28Z004.datum052.root
  root1 := Elkies28.K28Z004.datum053.root
  root2 := Elkies28.K28Z004.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51469, by decide⟩ ⟨51470, by decide⟩ ⟨51471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142238) = [(51469, 2), (51470, 2), (51471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum052 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum053 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum054 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum052 (mem257 Elkies28.K28Z004.datum052 hm0) ⟨51469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum053 (mem257 Elkies28.K28Z004.datum053 hm1) ⟨51470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum054 (mem257 Elkies28.K28Z004.datum054 hm2) ⟨51471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142238

namespace Row142239
local instance : Fact (Nat.Prime 633739) := ⟨Elkies28.K28Z004.datum060.prime⟩
noncomputable def split : SplitData 633739 where
  t0 := Elkies28.K28Z004.datum060.translatedRoot
  t1 := Elkies28.K28Z004.datum061.translatedRoot
  t2 := Elkies28.K28Z004.datum062.translatedRoot
  exponent := Elkies28.K28Z004.datum060.exponent
  root0 := Elkies28.K28Z004.datum060.root
  root1 := Elkies28.K28Z004.datum061.root
  root2 := Elkies28.K28Z004.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51477, by decide⟩ ⟨51478, by decide⟩ ⟨51479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142239) = [(51477, 2), (51478, 2), (51479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum060 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum061 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum062 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum060 (mem257 Elkies28.K28Z004.datum060 hm0) ⟨51477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum061 (mem257 Elkies28.K28Z004.datum061 hm1) ⟨51478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum062 (mem257 Elkies28.K28Z004.datum062 hm2) ⟨51479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142239

namespace Row142240
local instance : Fact (Nat.Prime 633751) := ⟨Elkies28.K28Z004.datum063.prime⟩
noncomputable def split : SplitData 633751 where
  t0 := Elkies28.K28Z004.datum063.translatedRoot
  t1 := Elkies28.K28Z004.datum064.translatedRoot
  t2 := Elkies28.K28Z004.datum065.translatedRoot
  exponent := Elkies28.K28Z004.datum063.exponent
  root0 := Elkies28.K28Z004.datum063.root
  root1 := Elkies28.K28Z004.datum064.root
  root2 := Elkies28.K28Z004.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51480, by decide⟩ ⟨51481, by decide⟩ ⟨51482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142240) = [(51480, 2), (51481, 2), (51482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum063 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum064 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum065 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum063 (mem257 Elkies28.K28Z004.datum063 hm0) ⟨51480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum064 (mem257 Elkies28.K28Z004.datum064 hm1) ⟨51481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum065 (mem257 Elkies28.K28Z004.datum065 hm2) ⟨51482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142240

namespace Row142241
local instance : Fact (Nat.Prime 633883) := ⟨Elkies28.K28Z004.datum075.prime⟩
noncomputable def split : SplitData 633883 where
  t0 := Elkies28.K28Z004.datum075.translatedRoot
  t1 := Elkies28.K28Z004.datum076.translatedRoot
  t2 := Elkies28.K28Z004.datum077.translatedRoot
  exponent := Elkies28.K28Z004.datum075.exponent
  root0 := Elkies28.K28Z004.datum075.root
  root1 := Elkies28.K28Z004.datum076.root
  root2 := Elkies28.K28Z004.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51492, by decide⟩ ⟨51493, by decide⟩ ⟨51494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142241) = [(51492, 2), (51493, 2), (51494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum075 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum076 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum077 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum075 (mem257 Elkies28.K28Z004.datum075 hm0) ⟨51492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum076 (mem257 Elkies28.K28Z004.datum076 hm1) ⟨51493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum077 (mem257 Elkies28.K28Z004.datum077 hm2) ⟨51494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142241

namespace Row142242
local instance : Fact (Nat.Prime 634079) := ⟨Elkies28.K28Z004.datum084.prime⟩
noncomputable def split : SplitData 634079 where
  t0 := Elkies28.K28Z004.datum084.translatedRoot
  t1 := Elkies28.K28Z004.datum085.translatedRoot
  t2 := Elkies28.K28Z004.datum086.translatedRoot
  exponent := Elkies28.K28Z004.datum084.exponent
  root0 := Elkies28.K28Z004.datum084.root
  root1 := Elkies28.K28Z004.datum085.root
  root2 := Elkies28.K28Z004.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51501, by decide⟩ ⟨51502, by decide⟩ ⟨51503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142242) = [(51501, 2), (51502, 2), (51503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum084 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum085 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum086 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum084 (mem257 Elkies28.K28Z004.datum084 hm0) ⟨51501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum085 (mem257 Elkies28.K28Z004.datum085 hm1) ⟨51502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum086 (mem257 Elkies28.K28Z004.datum086 hm2) ⟨51503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142242

namespace Row142243
local instance : Fact (Nat.Prime 634177) := ⟨Elkies28.K28Z004.datum091.prime⟩
noncomputable def split : SplitData 634177 where
  t0 := Elkies28.K28Z004.datum091.translatedRoot
  t1 := Elkies28.K28Z004.datum092.translatedRoot
  t2 := Elkies28.K28Z004.datum093.translatedRoot
  exponent := Elkies28.K28Z004.datum091.exponent
  root0 := Elkies28.K28Z004.datum091.root
  root1 := Elkies28.K28Z004.datum092.root
  root2 := Elkies28.K28Z004.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51508, by decide⟩ ⟨51509, by decide⟩ ⟨51510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142243) = [(51508, 2), (51509, 2), (51510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum091 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum092 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum093 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum091 (mem257 Elkies28.K28Z004.datum091 hm0) ⟨51508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum092 (mem257 Elkies28.K28Z004.datum092 hm1) ⟨51509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum093 (mem257 Elkies28.K28Z004.datum093 hm2) ⟨51510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142243

namespace Row142244
local instance : Fact (Nat.Prime 634301) := ⟨Elkies28.K28Z004.datum102.prime⟩
noncomputable def split : SplitData 634301 where
  t0 := Elkies28.K28Z004.datum102.translatedRoot
  t1 := Elkies28.K28Z004.datum103.translatedRoot
  t2 := Elkies28.K28Z004.datum104.translatedRoot
  exponent := Elkies28.K28Z004.datum102.exponent
  root0 := Elkies28.K28Z004.datum102.root
  root1 := Elkies28.K28Z004.datum103.root
  root2 := Elkies28.K28Z004.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51519, by decide⟩ ⟨51520, by decide⟩ ⟨51521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142244) = [(51519, 2), (51520, 2), (51521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum102 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum103 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum104 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum102 (mem257 Elkies28.K28Z004.datum102 hm0) ⟨51519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum103 (mem257 Elkies28.K28Z004.datum103 hm1) ⟨51520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum104 (mem257 Elkies28.K28Z004.datum104 hm2) ⟨51521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142244

namespace Row142245
local instance : Fact (Nat.Prime 634307) := ⟨Elkies28.K28Z004.datum105.prime⟩
noncomputable def split : SplitData 634307 where
  t0 := Elkies28.K28Z004.datum105.translatedRoot
  t1 := Elkies28.K28Z004.datum106.translatedRoot
  t2 := Elkies28.K28Z004.datum107.translatedRoot
  exponent := Elkies28.K28Z004.datum105.exponent
  root0 := Elkies28.K28Z004.datum105.root
  root1 := Elkies28.K28Z004.datum106.root
  root2 := Elkies28.K28Z004.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51522, by decide⟩ ⟨51523, by decide⟩ ⟨51524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142245) = [(51522, 2), (51523, 2), (51524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum105 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum106 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum107 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum105 (mem257 Elkies28.K28Z004.datum105 hm0) ⟨51522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum106 (mem257 Elkies28.K28Z004.datum106 hm1) ⟨51523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum107 (mem257 Elkies28.K28Z004.datum107 hm2) ⟨51524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142245

namespace Row142246
local instance : Fact (Nat.Prime 634313) := ⟨Elkies28.K28Z004.datum108.prime⟩
noncomputable def split : SplitData 634313 where
  t0 := Elkies28.K28Z004.datum108.translatedRoot
  t1 := Elkies28.K28Z004.datum109.translatedRoot
  t2 := Elkies28.K28Z004.datum110.translatedRoot
  exponent := Elkies28.K28Z004.datum108.exponent
  root0 := Elkies28.K28Z004.datum108.root
  root1 := Elkies28.K28Z004.datum109.root
  root2 := Elkies28.K28Z004.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51525, by decide⟩ ⟨51526, by decide⟩ ⟨51527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142246) = [(51525, 2), (51526, 2), (51527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum108 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum109 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum110 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum108 (mem257 Elkies28.K28Z004.datum108 hm0) ⟨51525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum109 (mem257 Elkies28.K28Z004.datum109 hm1) ⟨51526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum110 (mem257 Elkies28.K28Z004.datum110 hm2) ⟨51527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142246

namespace Row142247
local instance : Fact (Nat.Prime 634367) := ⟨Elkies28.K28Z004.datum114.prime⟩
noncomputable def split : SplitData 634367 where
  t0 := Elkies28.K28Z004.datum114.translatedRoot
  t1 := Elkies28.K28Z004.datum115.translatedRoot
  t2 := Elkies28.K28Z004.datum116.translatedRoot
  exponent := Elkies28.K28Z004.datum114.exponent
  root0 := Elkies28.K28Z004.datum114.root
  root1 := Elkies28.K28Z004.datum115.root
  root2 := Elkies28.K28Z004.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨51531, by decide⟩ ⟨51532, by decide⟩ ⟨51533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142247) = [(51531, 2), (51532, 2), (51533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum114 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum115 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum116 ∈ Elkies28.K28C257.rawData := by simp [Elkies28.K28C257.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum114 (mem257 Elkies28.K28Z004.datum114 hm0) ⟨51531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum115 (mem257 Elkies28.K28Z004.datum115 hm1) ⟨51532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum116 (mem257 Elkies28.K28Z004.datum116 hm2) ⟨51533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142247

def part000 : List (Fin 149155) := [rowFin 142148, rowFin 142149, rowFin 142150, rowFin 142151, rowFin 142152, rowFin 142153, rowFin 142154, rowFin 142155, rowFin 142156, rowFin 142157]

def part001 : List (Fin 149155) := [rowFin 142158, rowFin 142159, rowFin 142160, rowFin 142161, rowFin 142162, rowFin 142163, rowFin 142164, rowFin 142165, rowFin 142166, rowFin 142167]

def part002 : List (Fin 149155) := [rowFin 142168, rowFin 142169, rowFin 142170, rowFin 142171, rowFin 142172, rowFin 142173, rowFin 142174, rowFin 142175, rowFin 142176, rowFin 142177]

def part003 : List (Fin 149155) := [rowFin 142178, rowFin 142179, rowFin 142180, rowFin 142181, rowFin 142182, rowFin 142183, rowFin 142184, rowFin 142185, rowFin 142186, rowFin 142187]

def part004 : List (Fin 149155) := [rowFin 142188, rowFin 142189, rowFin 142190, rowFin 142191, rowFin 142192, rowFin 142193, rowFin 142194, rowFin 142195, rowFin 142196, rowFin 142197]

def part005 : List (Fin 149155) := [rowFin 142198, rowFin 142199, rowFin 142200, rowFin 142201, rowFin 142202, rowFin 142203, rowFin 142204, rowFin 142205, rowFin 142206, rowFin 142207]

def part006 : List (Fin 149155) := [rowFin 142208, rowFin 142209, rowFin 142210, rowFin 142211, rowFin 142212, rowFin 142213, rowFin 142214, rowFin 142215, rowFin 142216, rowFin 142217]

def part007 : List (Fin 149155) := [rowFin 142218, rowFin 142219, rowFin 142220, rowFin 142221, rowFin 142222, rowFin 142223, rowFin 142224, rowFin 142225, rowFin 142226, rowFin 142227]

def part008 : List (Fin 149155) := [rowFin 142228, rowFin 142229, rowFin 142230, rowFin 142231, rowFin 142232, rowFin 142233, rowFin 142234, rowFin 142235, rowFin 142236, rowFin 142237]

def part009 : List (Fin 149155) := [rowFin 142238, rowFin 142239, rowFin 142240, rowFin 142241, rowFin 142242, rowFin 142243, rowFin 142244, rowFin 142245, rowFin 142246, rowFin 142247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142148.done (And.intro Row142149.done (And.intro Row142150.done (And.intro Row142151.done (And.intro Row142152.done (And.intro Row142153.done (And.intro Row142154.done (And.intro Row142155.done (And.intro Row142156.done (Row142157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142158.done (And.intro Row142159.done (And.intro Row142160.done (And.intro Row142161.done (And.intro Row142162.done (And.intro Row142163.done (And.intro Row142164.done (And.intro Row142165.done (And.intro Row142166.done (Row142167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142168.done (And.intro Row142169.done (And.intro Row142170.done (And.intro Row142171.done (And.intro Row142172.done (And.intro Row142173.done (And.intro Row142174.done (And.intro Row142175.done (And.intro Row142176.done (Row142177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142178.done (And.intro Row142179.done (And.intro Row142180.done (And.intro Row142181.done (And.intro Row142182.done (And.intro Row142183.done (And.intro Row142184.done (And.intro Row142185.done (And.intro Row142186.done (Row142187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142188.done (And.intro Row142189.done (And.intro Row142190.done (And.intro Row142191.done (And.intro Row142192.done (And.intro Row142193.done (And.intro Row142194.done (And.intro Row142195.done (And.intro Row142196.done (Row142197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142198.done (And.intro Row142199.done (And.intro Row142200.done (And.intro Row142201.done (And.intro Row142202.done (And.intro Row142203.done (And.intro Row142204.done (And.intro Row142205.done (And.intro Row142206.done (Row142207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142208.done (And.intro Row142209.done (And.intro Row142210.done (And.intro Row142211.done (And.intro Row142212.done (And.intro Row142213.done (And.intro Row142214.done (And.intro Row142215.done (And.intro Row142216.done (Row142217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142218.done (And.intro Row142219.done (And.intro Row142220.done (And.intro Row142221.done (And.intro Row142222.done (And.intro Row142223.done (And.intro Row142224.done (And.intro Row142225.done (And.intro Row142226.done (Row142227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142228.done (And.intro Row142229.done (And.intro Row142230.done (And.intro Row142231.done (And.intro Row142232.done (And.intro Row142233.done (And.intro Row142234.done (And.intro Row142235.done (And.intro Row142236.done (Row142237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142238.done (And.intro Row142239.done (And.intro Row142240.done (And.intro Row142241.done (And.intro Row142242.done (And.intro Row142243.done (And.intro Row142244.done (And.intro Row142245.done (And.intro Row142246.done (Row142247.done)))))))))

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
end Elkies28.ScalarShards.G086
