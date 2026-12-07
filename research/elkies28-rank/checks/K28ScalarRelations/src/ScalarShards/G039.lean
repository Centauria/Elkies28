import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q013
import roots.K28Q014

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G039
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem113 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C113.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem114 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C114.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem115 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C115.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem116 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C116.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N014.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row137448
local instance : Fact (Nat.Prime 258607) := ⟨Elkies28.K28Q013.datum112.prime⟩
noncomputable def split : SplitData 258607 where
  t0 := Elkies28.K28Q013.datum112.translatedRoot
  t1 := Elkies28.K28Q013.datum113.translatedRoot
  t2 := Elkies28.K28Q013.datum114.translatedRoot
  exponent := Elkies28.K28Q013.datum112.exponent
  root0 := Elkies28.K28Q013.datum112.root
  root1 := Elkies28.K28Q013.datum113.root
  root2 := Elkies28.K28Q013.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22729, by decide⟩ ⟨22730, by decide⟩ ⟨22731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137448) = [(22729, 2), (22730, 2), (22731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum112 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum113 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum114 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum112 (mem113 Elkies28.K28Q013.datum112 hm0) ⟨22729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum113 (mem113 Elkies28.K28Q013.datum113 hm1) ⟨22730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum114 (mem113 Elkies28.K28Q013.datum114 hm2) ⟨22731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137448

namespace Row137449
local instance : Fact (Nat.Prime 258611) := ⟨Elkies28.K28Q013.datum115.prime⟩
noncomputable def split : SplitData 258611 where
  t0 := Elkies28.K28Q013.datum115.translatedRoot
  t1 := Elkies28.K28Q013.datum116.translatedRoot
  t2 := Elkies28.K28Q013.datum117.translatedRoot
  exponent := Elkies28.K28Q013.datum115.exponent
  root0 := Elkies28.K28Q013.datum115.root
  root1 := Elkies28.K28Q013.datum116.root
  root2 := Elkies28.K28Q013.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22732, by decide⟩ ⟨22733, by decide⟩ ⟨22734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137449) = [(22732, 2), (22733, 2), (22734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum115 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum116 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum117 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum115 (mem113 Elkies28.K28Q013.datum115 hm0) ⟨22732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum116 (mem113 Elkies28.K28Q013.datum116 hm1) ⟨22733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum117 (mem113 Elkies28.K28Q013.datum117 hm2) ⟨22734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137449

namespace Row137450
local instance : Fact (Nat.Prime 258613) := ⟨Elkies28.K28Q013.datum118.prime⟩
noncomputable def split : SplitData 258613 where
  t0 := Elkies28.K28Q013.datum118.translatedRoot
  t1 := Elkies28.K28Q013.datum119.translatedRoot
  t2 := Elkies28.K28Q013.datum120.translatedRoot
  exponent := Elkies28.K28Q013.datum118.exponent
  root0 := Elkies28.K28Q013.datum118.root
  root1 := Elkies28.K28Q013.datum119.root
  root2 := Elkies28.K28Q013.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22735, by decide⟩ ⟨22736, by decide⟩ ⟨22737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137450) = [(22735, 2), (22736, 2), (22737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum118 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum119 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum120 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum118 (mem113 Elkies28.K28Q013.datum118 hm0) ⟨22735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum119 (mem113 Elkies28.K28Q013.datum119 hm1) ⟨22736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum120 (mem113 Elkies28.K28Q013.datum120 hm2) ⟨22737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137450

namespace Row137451
local instance : Fact (Nat.Prime 258617) := ⟨Elkies28.K28Q013.datum121.prime⟩
noncomputable def split : SplitData 258617 where
  t0 := Elkies28.K28Q013.datum121.translatedRoot
  t1 := Elkies28.K28Q013.datum122.translatedRoot
  t2 := Elkies28.K28Q013.datum123.translatedRoot
  exponent := Elkies28.K28Q013.datum121.exponent
  root0 := Elkies28.K28Q013.datum121.root
  root1 := Elkies28.K28Q013.datum122.root
  root2 := Elkies28.K28Q013.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22738, by decide⟩ ⟨22739, by decide⟩ ⟨22740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137451) = [(22738, 2), (22739, 2), (22740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum121 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum122 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum123 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum121 (mem113 Elkies28.K28Q013.datum121 hm0) ⟨22738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum122 (mem113 Elkies28.K28Q013.datum122 hm1) ⟨22739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum123 (mem113 Elkies28.K28Q013.datum123 hm2) ⟨22740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137451

namespace Row137452
local instance : Fact (Nat.Prime 258623) := ⟨Elkies28.K28Q013.datum124.prime⟩
noncomputable def split : SplitData 258623 where
  t0 := Elkies28.K28Q013.datum124.translatedRoot
  t1 := Elkies28.K28Q013.datum125.translatedRoot
  t2 := Elkies28.K28Q013.datum126.translatedRoot
  exponent := Elkies28.K28Q013.datum124.exponent
  root0 := Elkies28.K28Q013.datum124.root
  root1 := Elkies28.K28Q013.datum125.root
  root2 := Elkies28.K28Q013.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22741, by decide⟩ ⟨22742, by decide⟩ ⟨22743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137452) = [(22741, 2), (22742, 2), (22743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum124 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum125 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum126 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum124 (mem113 Elkies28.K28Q013.datum124 hm0) ⟨22741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum125 (mem113 Elkies28.K28Q013.datum125 hm1) ⟨22742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum126 (mem113 Elkies28.K28Q013.datum126 hm2) ⟨22743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137452

namespace Row137453
local instance : Fact (Nat.Prime 258637) := ⟨Elkies28.K28Q013.datum128.prime⟩
noncomputable def split : SplitData 258637 where
  t0 := Elkies28.K28Q013.datum128.translatedRoot
  t1 := Elkies28.K28Q013.datum129.translatedRoot
  t2 := Elkies28.K28Q013.datum130.translatedRoot
  exponent := Elkies28.K28Q013.datum128.exponent
  root0 := Elkies28.K28Q013.datum128.root
  root1 := Elkies28.K28Q013.datum129.root
  root2 := Elkies28.K28Q013.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22745, by decide⟩ ⟨22746, by decide⟩ ⟨22747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137453) = [(22745, 2), (22746, 2), (22747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum128 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum129 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum130 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum128 (mem113 Elkies28.K28Q013.datum128 hm0) ⟨22745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum129 (mem113 Elkies28.K28Q013.datum129 hm1) ⟨22746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum130 (mem113 Elkies28.K28Q013.datum130 hm2) ⟨22747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137453

namespace Row137454
local instance : Fact (Nat.Prime 258919) := ⟨Elkies28.K28Q013.datum145.prime⟩
noncomputable def split : SplitData 258919 where
  t0 := Elkies28.K28Q013.datum145.translatedRoot
  t1 := Elkies28.K28Q013.datum146.translatedRoot
  t2 := Elkies28.K28Q013.datum147.translatedRoot
  exponent := Elkies28.K28Q013.datum145.exponent
  root0 := Elkies28.K28Q013.datum145.root
  root1 := Elkies28.K28Q013.datum146.root
  root2 := Elkies28.K28Q013.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22762, by decide⟩ ⟨22763, by decide⟩ ⟨22764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137454) = [(22762, 2), (22763, 2), (22764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum145 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum146 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum147 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum145 (mem113 Elkies28.K28Q013.datum145 hm0) ⟨22762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum146 (mem113 Elkies28.K28Q013.datum146 hm1) ⟨22763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum147 (mem113 Elkies28.K28Q013.datum147 hm2) ⟨22764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137454

namespace Row137455
local instance : Fact (Nat.Prime 258967) := ⟨Elkies28.K28Q013.datum149.prime⟩
noncomputable def split : SplitData 258967 where
  t0 := Elkies28.K28Q013.datum149.translatedRoot
  t1 := Elkies28.K28Q013.datum150.translatedRoot
  t2 := Elkies28.K28Q013.datum151.translatedRoot
  exponent := Elkies28.K28Q013.datum149.exponent
  root0 := Elkies28.K28Q013.datum149.root
  root1 := Elkies28.K28Q013.datum150.root
  root2 := Elkies28.K28Q013.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22766, by decide⟩ ⟨22767, by decide⟩ ⟨22768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137455) = [(22766, 2), (22767, 2), (22768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum149 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum150 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum151 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum149 (mem113 Elkies28.K28Q013.datum149 hm0) ⟨22766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum150 (mem113 Elkies28.K28Q013.datum150 hm1) ⟨22767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum151 (mem113 Elkies28.K28Q013.datum151 hm2) ⟨22768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137455

namespace Row137456
local instance : Fact (Nat.Prime 258971) := ⟨Elkies28.K28Q013.datum152.prime⟩
noncomputable def split : SplitData 258971 where
  t0 := Elkies28.K28Q013.datum152.translatedRoot
  t1 := Elkies28.K28Q013.datum153.translatedRoot
  t2 := Elkies28.K28Q013.datum154.translatedRoot
  exponent := Elkies28.K28Q013.datum152.exponent
  root0 := Elkies28.K28Q013.datum152.root
  root1 := Elkies28.K28Q013.datum153.root
  root2 := Elkies28.K28Q013.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22769, by decide⟩ ⟨22770, by decide⟩ ⟨22771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137456) = [(22769, 2), (22770, 2), (22771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum152 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum153 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum154 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum152 (mem113 Elkies28.K28Q013.datum152 hm0) ⟨22769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum153 (mem113 Elkies28.K28Q013.datum153 hm1) ⟨22770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum154 (mem113 Elkies28.K28Q013.datum154 hm2) ⟨22771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137456

namespace Row137457
local instance : Fact (Nat.Prime 258983) := ⟨Elkies28.K28Q013.datum156.prime⟩
noncomputable def split : SplitData 258983 where
  t0 := Elkies28.K28Q013.datum156.translatedRoot
  t1 := Elkies28.K28Q013.datum157.translatedRoot
  t2 := Elkies28.K28Q013.datum158.translatedRoot
  exponent := Elkies28.K28Q013.datum156.exponent
  root0 := Elkies28.K28Q013.datum156.root
  root1 := Elkies28.K28Q013.datum157.root
  root2 := Elkies28.K28Q013.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22773, by decide⟩ ⟨22774, by decide⟩ ⟨22775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137457) = [(22773, 2), (22774, 2), (22775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum156 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum157 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum158 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum156 (mem113 Elkies28.K28Q013.datum156 hm0) ⟨22773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum157 (mem113 Elkies28.K28Q013.datum157 hm1) ⟨22774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum158 (mem113 Elkies28.K28Q013.datum158 hm2) ⟨22775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137457

namespace Row137458
local instance : Fact (Nat.Prime 259033) := ⟨Elkies28.K28Q013.datum162.prime⟩
noncomputable def split : SplitData 259033 where
  t0 := Elkies28.K28Q013.datum162.translatedRoot
  t1 := Elkies28.K28Q013.datum163.translatedRoot
  t2 := Elkies28.K28Q013.datum164.translatedRoot
  exponent := Elkies28.K28Q013.datum162.exponent
  root0 := Elkies28.K28Q013.datum162.root
  root1 := Elkies28.K28Q013.datum163.root
  root2 := Elkies28.K28Q013.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22779, by decide⟩ ⟨22780, by decide⟩ ⟨22781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137458) = [(22779, 2), (22780, 2), (22781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum162 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum163 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum164 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum162 (mem113 Elkies28.K28Q013.datum162 hm0) ⟨22779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum163 (mem113 Elkies28.K28Q013.datum163 hm1) ⟨22780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum164 (mem113 Elkies28.K28Q013.datum164 hm2) ⟨22781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137458

namespace Row137459
local instance : Fact (Nat.Prime 259177) := ⟨Elkies28.K28Q013.datum170.prime⟩
noncomputable def split : SplitData 259177 where
  t0 := Elkies28.K28Q013.datum170.translatedRoot
  t1 := Elkies28.K28Q013.datum171.translatedRoot
  t2 := Elkies28.K28Q013.datum172.translatedRoot
  exponent := Elkies28.K28Q013.datum170.exponent
  root0 := Elkies28.K28Q013.datum170.root
  root1 := Elkies28.K28Q013.datum171.root
  root2 := Elkies28.K28Q013.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22787, by decide⟩ ⟨22788, by decide⟩ ⟨22789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137459) = [(22787, 2), (22788, 2), (22789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum170 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum171 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum172 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum170 (mem113 Elkies28.K28Q013.datum170 hm0) ⟨22787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum171 (mem113 Elkies28.K28Q013.datum171 hm1) ⟨22788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum172 (mem113 Elkies28.K28Q013.datum172 hm2) ⟨22789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137459

namespace Row137460
local instance : Fact (Nat.Prime 259309) := ⟨Elkies28.K28Q013.datum177.prime⟩
noncomputable def split : SplitData 259309 where
  t0 := Elkies28.K28Q013.datum177.translatedRoot
  t1 := Elkies28.K28Q013.datum178.translatedRoot
  t2 := Elkies28.K28Q013.datum179.translatedRoot
  exponent := Elkies28.K28Q013.datum177.exponent
  root0 := Elkies28.K28Q013.datum177.root
  root1 := Elkies28.K28Q013.datum178.root
  root2 := Elkies28.K28Q013.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22794, by decide⟩ ⟨22795, by decide⟩ ⟨22796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137460) = [(22794, 2), (22795, 2), (22796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum177 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum178 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum179 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum177 (mem113 Elkies28.K28Q013.datum177 hm0) ⟨22794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum178 (mem113 Elkies28.K28Q013.datum178 hm1) ⟨22795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum179 (mem113 Elkies28.K28Q013.datum179 hm2) ⟨22796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137460

namespace Row137461
local instance : Fact (Nat.Prime 259379) := ⟨Elkies28.K28Q013.datum181.prime⟩
noncomputable def split : SplitData 259379 where
  t0 := Elkies28.K28Q013.datum181.translatedRoot
  t1 := Elkies28.K28Q013.datum182.translatedRoot
  t2 := Elkies28.K28Q013.datum183.translatedRoot
  exponent := Elkies28.K28Q013.datum181.exponent
  root0 := Elkies28.K28Q013.datum181.root
  root1 := Elkies28.K28Q013.datum182.root
  root2 := Elkies28.K28Q013.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22798, by decide⟩ ⟨22799, by decide⟩ ⟨22800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137461) = [(22798, 2), (22799, 2), (22800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum181 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum182 ∈ Elkies28.K28C113.rawData := by simp [Elkies28.K28C113.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum183 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum181 (mem113 Elkies28.K28Q013.datum181 hm0) ⟨22798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum182 (mem113 Elkies28.K28Q013.datum182 hm1) ⟨22799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum183 (mem114 Elkies28.K28Q013.datum183 hm2) ⟨22800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137461

namespace Row137462
local instance : Fact (Nat.Prime 259537) := ⟨Elkies28.K28Q013.datum193.prime⟩
noncomputable def split : SplitData 259537 where
  t0 := Elkies28.K28Q013.datum193.translatedRoot
  t1 := Elkies28.K28Q013.datum194.translatedRoot
  t2 := Elkies28.K28Q013.datum195.translatedRoot
  exponent := Elkies28.K28Q013.datum193.exponent
  root0 := Elkies28.K28Q013.datum193.root
  root1 := Elkies28.K28Q013.datum194.root
  root2 := Elkies28.K28Q013.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22810, by decide⟩ ⟨22811, by decide⟩ ⟨22812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137462) = [(22810, 2), (22811, 2), (22812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum193 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum194 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum195 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum193 (mem114 Elkies28.K28Q013.datum193 hm0) ⟨22810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum194 (mem114 Elkies28.K28Q013.datum194 hm1) ⟨22811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum195 (mem114 Elkies28.K28Q013.datum195 hm2) ⟨22812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137462

namespace Row137463
local instance : Fact (Nat.Prime 259619) := ⟨Elkies28.K28Q013.datum198.prime⟩
noncomputable def split : SplitData 259619 where
  t0 := Elkies28.K28Q013.datum198.translatedRoot
  t1 := Elkies28.K28Q013.datum199.translatedRoot
  t2 := Elkies28.K28Q013.datum200.translatedRoot
  exponent := Elkies28.K28Q013.datum198.exponent
  root0 := Elkies28.K28Q013.datum198.root
  root1 := Elkies28.K28Q013.datum199.root
  root2 := Elkies28.K28Q013.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22815, by decide⟩ ⟨22816, by decide⟩ ⟨22817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137463) = [(22815, 2), (22816, 2), (22817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum198 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum199 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum200 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum198 (mem114 Elkies28.K28Q013.datum198 hm0) ⟨22815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum199 (mem114 Elkies28.K28Q013.datum199 hm1) ⟨22816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum200 (mem114 Elkies28.K28Q013.datum200 hm2) ⟨22817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137463

namespace Row137464
local instance : Fact (Nat.Prime 259627) := ⟨Elkies28.K28Q013.datum202.prime⟩
noncomputable def split : SplitData 259627 where
  t0 := Elkies28.K28Q013.datum202.translatedRoot
  t1 := Elkies28.K28Q013.datum203.translatedRoot
  t2 := Elkies28.K28Q013.datum204.translatedRoot
  exponent := Elkies28.K28Q013.datum202.exponent
  root0 := Elkies28.K28Q013.datum202.root
  root1 := Elkies28.K28Q013.datum203.root
  root2 := Elkies28.K28Q013.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22819, by decide⟩ ⟨22820, by decide⟩ ⟨22821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137464) = [(22819, 2), (22820, 2), (22821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum202 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum203 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum204 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum202 (mem114 Elkies28.K28Q013.datum202 hm0) ⟨22819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum203 (mem114 Elkies28.K28Q013.datum203 hm1) ⟨22820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum204 (mem114 Elkies28.K28Q013.datum204 hm2) ⟨22821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137464

namespace Row137465
local instance : Fact (Nat.Prime 259639) := ⟨Elkies28.K28Q013.datum206.prime⟩
noncomputable def split : SplitData 259639 where
  t0 := Elkies28.K28Q013.datum206.translatedRoot
  t1 := Elkies28.K28Q013.datum207.translatedRoot
  t2 := Elkies28.K28Q013.datum208.translatedRoot
  exponent := Elkies28.K28Q013.datum206.exponent
  root0 := Elkies28.K28Q013.datum206.root
  root1 := Elkies28.K28Q013.datum207.root
  root2 := Elkies28.K28Q013.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22823, by decide⟩ ⟨22824, by decide⟩ ⟨22825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137465) = [(22823, 2), (22824, 2), (22825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum206 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum207 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum208 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum206 (mem114 Elkies28.K28Q013.datum206 hm0) ⟨22823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum207 (mem114 Elkies28.K28Q013.datum207 hm1) ⟨22824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum208 (mem114 Elkies28.K28Q013.datum208 hm2) ⟨22825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137465

namespace Row137466
local instance : Fact (Nat.Prime 259643) := ⟨Elkies28.K28Q013.datum209.prime⟩
noncomputable def split : SplitData 259643 where
  t0 := Elkies28.K28Q013.datum209.translatedRoot
  t1 := Elkies28.K28Q013.datum210.translatedRoot
  t2 := Elkies28.K28Q013.datum211.translatedRoot
  exponent := Elkies28.K28Q013.datum209.exponent
  root0 := Elkies28.K28Q013.datum209.root
  root1 := Elkies28.K28Q013.datum210.root
  root2 := Elkies28.K28Q013.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22826, by decide⟩ ⟨22827, by decide⟩ ⟨22828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137466) = [(22826, 2), (22827, 2), (22828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum209 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum210 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum211 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum209 (mem114 Elkies28.K28Q013.datum209 hm0) ⟨22826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum210 (mem114 Elkies28.K28Q013.datum210 hm1) ⟨22827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum211 (mem114 Elkies28.K28Q013.datum211 hm2) ⟨22828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137466

namespace Row137467
local instance : Fact (Nat.Prime 259801) := ⟨Elkies28.K28Q013.datum219.prime⟩
noncomputable def split : SplitData 259801 where
  t0 := Elkies28.K28Q013.datum219.translatedRoot
  t1 := Elkies28.K28Q013.datum220.translatedRoot
  t2 := Elkies28.K28Q013.datum221.translatedRoot
  exponent := Elkies28.K28Q013.datum219.exponent
  root0 := Elkies28.K28Q013.datum219.root
  root1 := Elkies28.K28Q013.datum220.root
  root2 := Elkies28.K28Q013.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22836, by decide⟩ ⟨22837, by decide⟩ ⟨22838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137467) = [(22836, 2), (22837, 2), (22838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum219 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum220 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum221 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum219 (mem114 Elkies28.K28Q013.datum219 hm0) ⟨22836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum220 (mem114 Elkies28.K28Q013.datum220 hm1) ⟨22837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum221 (mem114 Elkies28.K28Q013.datum221 hm2) ⟨22838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137467

namespace Row137468
local instance : Fact (Nat.Prime 259823) := ⟨Elkies28.K28Q013.datum223.prime⟩
noncomputable def split : SplitData 259823 where
  t0 := Elkies28.K28Q013.datum223.translatedRoot
  t1 := Elkies28.K28Q013.datum224.translatedRoot
  t2 := Elkies28.K28Q013.datum225.translatedRoot
  exponent := Elkies28.K28Q013.datum223.exponent
  root0 := Elkies28.K28Q013.datum223.root
  root1 := Elkies28.K28Q013.datum224.root
  root2 := Elkies28.K28Q013.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22840, by decide⟩ ⟨22841, by decide⟩ ⟨22842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137468) = [(22840, 2), (22841, 2), (22842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum223 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum224 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum225 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum223 (mem114 Elkies28.K28Q013.datum223 hm0) ⟨22840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum224 (mem114 Elkies28.K28Q013.datum224 hm1) ⟨22841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum225 (mem114 Elkies28.K28Q013.datum225 hm2) ⟨22842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137468

namespace Row137469
local instance : Fact (Nat.Prime 259907) := ⟨Elkies28.K28Q013.datum230.prime⟩
noncomputable def split : SplitData 259907 where
  t0 := Elkies28.K28Q013.datum230.translatedRoot
  t1 := Elkies28.K28Q013.datum231.translatedRoot
  t2 := Elkies28.K28Q013.datum232.translatedRoot
  exponent := Elkies28.K28Q013.datum230.exponent
  root0 := Elkies28.K28Q013.datum230.root
  root1 := Elkies28.K28Q013.datum231.root
  root2 := Elkies28.K28Q013.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22847, by decide⟩ ⟨22848, by decide⟩ ⟨22849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137469) = [(22847, 2), (22848, 2), (22849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum230 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum231 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum232 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum230 (mem114 Elkies28.K28Q013.datum230 hm0) ⟨22847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum231 (mem114 Elkies28.K28Q013.datum231 hm1) ⟨22848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum232 (mem114 Elkies28.K28Q013.datum232 hm2) ⟨22849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137469

namespace Row137470
local instance : Fact (Nat.Prime 259933) := ⟨Elkies28.K28Q013.datum233.prime⟩
noncomputable def split : SplitData 259933 where
  t0 := Elkies28.K28Q013.datum233.translatedRoot
  t1 := Elkies28.K28Q013.datum234.translatedRoot
  t2 := Elkies28.K28Q013.datum235.translatedRoot
  exponent := Elkies28.K28Q013.datum233.exponent
  root0 := Elkies28.K28Q013.datum233.root
  root1 := Elkies28.K28Q013.datum234.root
  root2 := Elkies28.K28Q013.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22850, by decide⟩ ⟨22851, by decide⟩ ⟨22852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137470) = [(22850, 2), (22851, 2), (22852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum233 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum234 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum235 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum233 (mem114 Elkies28.K28Q013.datum233 hm0) ⟨22850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum234 (mem114 Elkies28.K28Q013.datum234 hm1) ⟨22851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum235 (mem114 Elkies28.K28Q013.datum235 hm2) ⟨22852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137470

namespace Row137471
local instance : Fact (Nat.Prime 259937) := ⟨Elkies28.K28Q013.datum236.prime⟩
noncomputable def split : SplitData 259937 where
  t0 := Elkies28.K28Q013.datum236.translatedRoot
  t1 := Elkies28.K28Q013.datum237.translatedRoot
  t2 := Elkies28.K28Q013.datum238.translatedRoot
  exponent := Elkies28.K28Q013.datum236.exponent
  root0 := Elkies28.K28Q013.datum236.root
  root1 := Elkies28.K28Q013.datum237.root
  root2 := Elkies28.K28Q013.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22853, by decide⟩ ⟨22854, by decide⟩ ⟨22855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137471) = [(22853, 2), (22854, 2), (22855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum236 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum237 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum238 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum236 (mem114 Elkies28.K28Q013.datum236 hm0) ⟨22853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum237 (mem114 Elkies28.K28Q013.datum237 hm1) ⟨22854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum238 (mem114 Elkies28.K28Q013.datum238 hm2) ⟨22855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137471

namespace Row137472
local instance : Fact (Nat.Prime 259949) := ⟨Elkies28.K28Q013.datum240.prime⟩
noncomputable def split : SplitData 259949 where
  t0 := Elkies28.K28Q013.datum240.translatedRoot
  t1 := Elkies28.K28Q013.datum241.translatedRoot
  t2 := Elkies28.K28Q013.datum242.translatedRoot
  exponent := Elkies28.K28Q013.datum240.exponent
  root0 := Elkies28.K28Q013.datum240.root
  root1 := Elkies28.K28Q013.datum241.root
  root2 := Elkies28.K28Q013.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22857, by decide⟩ ⟨22858, by decide⟩ ⟨22859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137472) = [(22857, 2), (22858, 2), (22859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum240 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum241 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum242 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum240 (mem114 Elkies28.K28Q013.datum240 hm0) ⟨22857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum241 (mem114 Elkies28.K28Q013.datum241 hm1) ⟨22858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum242 (mem114 Elkies28.K28Q013.datum242 hm2) ⟨22859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137472

namespace Row137473
local instance : Fact (Nat.Prime 260003) := ⟨Elkies28.K28Q013.datum246.prime⟩
noncomputable def split : SplitData 260003 where
  t0 := Elkies28.K28Q013.datum246.translatedRoot
  t1 := Elkies28.K28Q013.datum247.translatedRoot
  t2 := Elkies28.K28Q013.datum248.translatedRoot
  exponent := Elkies28.K28Q013.datum246.exponent
  root0 := Elkies28.K28Q013.datum246.root
  root1 := Elkies28.K28Q013.datum247.root
  root2 := Elkies28.K28Q013.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22863, by decide⟩ ⟨22864, by decide⟩ ⟨22865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137473) = [(22863, 2), (22864, 2), (22865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum246 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum247 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum248 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum246 (mem114 Elkies28.K28Q013.datum246 hm0) ⟨22863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum247 (mem114 Elkies28.K28Q013.datum247 hm1) ⟨22864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum248 (mem114 Elkies28.K28Q013.datum248 hm2) ⟨22865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137473

namespace Row137474
local instance : Fact (Nat.Prime 260089) := ⟨Elkies28.K28Q013.datum251.prime⟩
noncomputable def split : SplitData 260089 where
  t0 := Elkies28.K28Q013.datum251.translatedRoot
  t1 := Elkies28.K28Q013.datum252.translatedRoot
  t2 := Elkies28.K28Q013.datum253.translatedRoot
  exponent := Elkies28.K28Q013.datum251.exponent
  root0 := Elkies28.K28Q013.datum251.root
  root1 := Elkies28.K28Q013.datum252.root
  root2 := Elkies28.K28Q013.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22868, by decide⟩ ⟨22869, by decide⟩ ⟨22870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137474) = [(22868, 2), (22869, 2), (22870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum251 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum252 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum253 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum251 (mem114 Elkies28.K28Q013.datum251 hm0) ⟨22868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum252 (mem114 Elkies28.K28Q013.datum252 hm1) ⟨22869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum253 (mem114 Elkies28.K28Q013.datum253 hm2) ⟨22870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137474

namespace Row137475
local instance : Fact (Nat.Prime 260207) := ⟨Elkies28.K28Q013.datum260.prime⟩
noncomputable def split : SplitData 260207 where
  t0 := Elkies28.K28Q013.datum260.translatedRoot
  t1 := Elkies28.K28Q013.datum261.translatedRoot
  t2 := Elkies28.K28Q013.datum262.translatedRoot
  exponent := Elkies28.K28Q013.datum260.exponent
  root0 := Elkies28.K28Q013.datum260.root
  root1 := Elkies28.K28Q013.datum261.root
  root2 := Elkies28.K28Q013.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22877, by decide⟩ ⟨22878, by decide⟩ ⟨22879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137475) = [(22877, 2), (22878, 2), (22879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum260 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum261 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum262 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum260 (mem114 Elkies28.K28Q013.datum260 hm0) ⟨22877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum261 (mem114 Elkies28.K28Q013.datum261 hm1) ⟨22878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum262 (mem114 Elkies28.K28Q013.datum262 hm2) ⟨22879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137475

namespace Row137476
local instance : Fact (Nat.Prime 260213) := ⟨Elkies28.K28Q013.datum263.prime⟩
noncomputable def split : SplitData 260213 where
  t0 := Elkies28.K28Q013.datum263.translatedRoot
  t1 := Elkies28.K28Q013.datum264.translatedRoot
  t2 := Elkies28.K28Q013.datum265.translatedRoot
  exponent := Elkies28.K28Q013.datum263.exponent
  root0 := Elkies28.K28Q013.datum263.root
  root1 := Elkies28.K28Q013.datum264.root
  root2 := Elkies28.K28Q013.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22880, by decide⟩ ⟨22881, by decide⟩ ⟨22882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137476) = [(22880, 2), (22881, 2), (22882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum263 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum264 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum265 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum263 (mem114 Elkies28.K28Q013.datum263 hm0) ⟨22880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum264 (mem114 Elkies28.K28Q013.datum264 hm1) ⟨22881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum265 (mem114 Elkies28.K28Q013.datum265 hm2) ⟨22882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137476

namespace Row137477
local instance : Fact (Nat.Prime 260411) := ⟨Elkies28.K28Q013.datum272.prime⟩
noncomputable def split : SplitData 260411 where
  t0 := Elkies28.K28Q013.datum272.translatedRoot
  t1 := Elkies28.K28Q013.datum273.translatedRoot
  t2 := Elkies28.K28Q013.datum274.translatedRoot
  exponent := Elkies28.K28Q013.datum272.exponent
  root0 := Elkies28.K28Q013.datum272.root
  root1 := Elkies28.K28Q013.datum273.root
  root2 := Elkies28.K28Q013.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22889, by decide⟩ ⟨22890, by decide⟩ ⟨22891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137477) = [(22889, 2), (22890, 2), (22891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum272 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum273 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum274 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum272 (mem114 Elkies28.K28Q013.datum272 hm0) ⟨22889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum273 (mem114 Elkies28.K28Q013.datum273 hm1) ⟨22890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum274 (mem114 Elkies28.K28Q013.datum274 hm2) ⟨22891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137477

namespace Row137478
local instance : Fact (Nat.Prime 260419) := ⟨Elkies28.K28Q013.datum275.prime⟩
noncomputable def split : SplitData 260419 where
  t0 := Elkies28.K28Q013.datum275.translatedRoot
  t1 := Elkies28.K28Q013.datum276.translatedRoot
  t2 := Elkies28.K28Q013.datum277.translatedRoot
  exponent := Elkies28.K28Q013.datum275.exponent
  root0 := Elkies28.K28Q013.datum275.root
  root1 := Elkies28.K28Q013.datum276.root
  root2 := Elkies28.K28Q013.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22892, by decide⟩ ⟨22893, by decide⟩ ⟨22894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137478) = [(22892, 2), (22893, 2), (22894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum275 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum276 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum277 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum275 (mem114 Elkies28.K28Q013.datum275 hm0) ⟨22892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum276 (mem114 Elkies28.K28Q013.datum276 hm1) ⟨22893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum277 (mem114 Elkies28.K28Q013.datum277 hm2) ⟨22894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137478

namespace Row137479
local instance : Fact (Nat.Prime 260483) := ⟨Elkies28.K28Q013.datum279.prime⟩
noncomputable def split : SplitData 260483 where
  t0 := Elkies28.K28Q013.datum279.translatedRoot
  t1 := Elkies28.K28Q013.datum280.translatedRoot
  t2 := Elkies28.K28Q013.datum281.translatedRoot
  exponent := Elkies28.K28Q013.datum279.exponent
  root0 := Elkies28.K28Q013.datum279.root
  root1 := Elkies28.K28Q013.datum280.root
  root2 := Elkies28.K28Q013.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22896, by decide⟩ ⟨22897, by decide⟩ ⟨22898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137479) = [(22896, 2), (22897, 2), (22898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum279 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum280 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum281 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum279 (mem114 Elkies28.K28Q013.datum279 hm0) ⟨22896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum280 (mem114 Elkies28.K28Q013.datum280 hm1) ⟨22897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum281 (mem114 Elkies28.K28Q013.datum281 hm2) ⟨22898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137479

namespace Row137480
local instance : Fact (Nat.Prime 260549) := ⟨Elkies28.K28Q013.datum284.prime⟩
noncomputable def split : SplitData 260549 where
  t0 := Elkies28.K28Q013.datum284.translatedRoot
  t1 := Elkies28.K28Q013.datum285.translatedRoot
  t2 := Elkies28.K28Q013.datum286.translatedRoot
  exponent := Elkies28.K28Q013.datum284.exponent
  root0 := Elkies28.K28Q013.datum284.root
  root1 := Elkies28.K28Q013.datum285.root
  root2 := Elkies28.K28Q013.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22901, by decide⟩ ⟨22902, by decide⟩ ⟨22903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137480) = [(22901, 2), (22902, 2), (22903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum284 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum285 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum286 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum284 (mem114 Elkies28.K28Q013.datum284 hm0) ⟨22901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum285 (mem114 Elkies28.K28Q013.datum285 hm1) ⟨22902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum286 (mem114 Elkies28.K28Q013.datum286 hm2) ⟨22903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137480

namespace Row137481
local instance : Fact (Nat.Prime 260551) := ⟨Elkies28.K28Q013.datum287.prime⟩
noncomputable def split : SplitData 260551 where
  t0 := Elkies28.K28Q013.datum287.translatedRoot
  t1 := Elkies28.K28Q013.datum288.translatedRoot
  t2 := Elkies28.K28Q013.datum289.translatedRoot
  exponent := Elkies28.K28Q013.datum287.exponent
  root0 := Elkies28.K28Q013.datum287.root
  root1 := Elkies28.K28Q013.datum288.root
  root2 := Elkies28.K28Q013.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22904, by decide⟩ ⟨22905, by decide⟩ ⟨22906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137481) = [(22904, 2), (22905, 2), (22906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum287 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum288 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum289 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum287 (mem114 Elkies28.K28Q013.datum287 hm0) ⟨22904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum288 (mem114 Elkies28.K28Q013.datum288 hm1) ⟨22905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum289 (mem114 Elkies28.K28Q013.datum289 hm2) ⟨22906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137481

namespace Row137482
local instance : Fact (Nat.Prime 260609) := ⟨Elkies28.K28Q013.datum293.prime⟩
noncomputable def split : SplitData 260609 where
  t0 := Elkies28.K28Q013.datum293.translatedRoot
  t1 := Elkies28.K28Q013.datum294.translatedRoot
  t2 := Elkies28.K28Q013.datum295.translatedRoot
  exponent := Elkies28.K28Q013.datum293.exponent
  root0 := Elkies28.K28Q013.datum293.root
  root1 := Elkies28.K28Q013.datum294.root
  root2 := Elkies28.K28Q013.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22910, by decide⟩ ⟨22911, by decide⟩ ⟨22912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137482) = [(22910, 2), (22911, 2), (22912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum293 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum294 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum295 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum293 (mem114 Elkies28.K28Q013.datum293 hm0) ⟨22910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum294 (mem114 Elkies28.K28Q013.datum294 hm1) ⟨22911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum295 (mem114 Elkies28.K28Q013.datum295 hm2) ⟨22912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137482

namespace Row137483
local instance : Fact (Nat.Prime 260713) := ⟨Elkies28.K28Q013.datum300.prime⟩
noncomputable def split : SplitData 260713 where
  t0 := Elkies28.K28Q013.datum300.translatedRoot
  t1 := Elkies28.K28Q013.datum301.translatedRoot
  t2 := Elkies28.K28Q013.datum302.translatedRoot
  exponent := Elkies28.K28Q013.datum300.exponent
  root0 := Elkies28.K28Q013.datum300.root
  root1 := Elkies28.K28Q013.datum301.root
  root2 := Elkies28.K28Q013.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22917, by decide⟩ ⟨22918, by decide⟩ ⟨22919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137483) = [(22917, 2), (22918, 2), (22919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum300 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum301 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum302 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum300 (mem114 Elkies28.K28Q013.datum300 hm0) ⟨22917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum301 (mem114 Elkies28.K28Q013.datum301 hm1) ⟨22918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum302 (mem114 Elkies28.K28Q013.datum302 hm2) ⟨22919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137483

namespace Row137484
local instance : Fact (Nat.Prime 260747) := ⟨Elkies28.K28Q013.datum304.prime⟩
noncomputable def split : SplitData 260747 where
  t0 := Elkies28.K28Q013.datum304.translatedRoot
  t1 := Elkies28.K28Q013.datum305.translatedRoot
  t2 := Elkies28.K28Q013.datum306.translatedRoot
  exponent := Elkies28.K28Q013.datum304.exponent
  root0 := Elkies28.K28Q013.datum304.root
  root1 := Elkies28.K28Q013.datum305.root
  root2 := Elkies28.K28Q013.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22921, by decide⟩ ⟨22922, by decide⟩ ⟨22923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137484) = [(22921, 2), (22922, 2), (22923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum304 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum305 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum306 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum304 (mem114 Elkies28.K28Q013.datum304 hm0) ⟨22921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum305 (mem114 Elkies28.K28Q013.datum305 hm1) ⟨22922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum306 (mem114 Elkies28.K28Q013.datum306 hm2) ⟨22923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137484

namespace Row137485
local instance : Fact (Nat.Prime 260809) := ⟨Elkies28.K28Q013.datum310.prime⟩
noncomputable def split : SplitData 260809 where
  t0 := Elkies28.K28Q013.datum310.translatedRoot
  t1 := Elkies28.K28Q013.datum311.translatedRoot
  t2 := Elkies28.K28Q013.datum312.translatedRoot
  exponent := Elkies28.K28Q013.datum310.exponent
  root0 := Elkies28.K28Q013.datum310.root
  root1 := Elkies28.K28Q013.datum311.root
  root2 := Elkies28.K28Q013.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22927, by decide⟩ ⟨22928, by decide⟩ ⟨22929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137485) = [(22927, 2), (22928, 2), (22929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum310 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum311 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum312 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum310 (mem114 Elkies28.K28Q013.datum310 hm0) ⟨22927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum311 (mem114 Elkies28.K28Q013.datum311 hm1) ⟨22928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum312 (mem114 Elkies28.K28Q013.datum312 hm2) ⟨22929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137485

namespace Row137486
local instance : Fact (Nat.Prime 261059) := ⟨Elkies28.K28Q013.datum326.prime⟩
noncomputable def split : SplitData 261059 where
  t0 := Elkies28.K28Q013.datum326.translatedRoot
  t1 := Elkies28.K28Q013.datum327.translatedRoot
  t2 := Elkies28.K28Q013.datum328.translatedRoot
  exponent := Elkies28.K28Q013.datum326.exponent
  root0 := Elkies28.K28Q013.datum326.root
  root1 := Elkies28.K28Q013.datum327.root
  root2 := Elkies28.K28Q013.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22943, by decide⟩ ⟨22944, by decide⟩ ⟨22945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137486) = [(22943, 2), (22944, 2), (22945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum326 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum327 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum328 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum326 (mem114 Elkies28.K28Q013.datum326 hm0) ⟨22943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum327 (mem114 Elkies28.K28Q013.datum327 hm1) ⟨22944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum328 (mem114 Elkies28.K28Q013.datum328 hm2) ⟨22945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137486

namespace Row137487
local instance : Fact (Nat.Prime 261251) := ⟨Elkies28.K28Q013.datum334.prime⟩
noncomputable def split : SplitData 261251 where
  t0 := Elkies28.K28Q013.datum334.translatedRoot
  t1 := Elkies28.K28Q013.datum335.translatedRoot
  t2 := Elkies28.K28Q013.datum336.translatedRoot
  exponent := Elkies28.K28Q013.datum334.exponent
  root0 := Elkies28.K28Q013.datum334.root
  root1 := Elkies28.K28Q013.datum335.root
  root2 := Elkies28.K28Q013.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22951, by decide⟩ ⟨22952, by decide⟩ ⟨22953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137487) = [(22951, 2), (22952, 2), (22953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum334 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum335 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum336 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum334 (mem114 Elkies28.K28Q013.datum334 hm0) ⟨22951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum335 (mem114 Elkies28.K28Q013.datum335 hm1) ⟨22952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum336 (mem114 Elkies28.K28Q013.datum336 hm2) ⟨22953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137487

namespace Row137488
local instance : Fact (Nat.Prime 261347) := ⟨Elkies28.K28Q013.datum340.prime⟩
noncomputable def split : SplitData 261347 where
  t0 := Elkies28.K28Q013.datum340.translatedRoot
  t1 := Elkies28.K28Q013.datum341.translatedRoot
  t2 := Elkies28.K28Q013.datum342.translatedRoot
  exponent := Elkies28.K28Q013.datum340.exponent
  root0 := Elkies28.K28Q013.datum340.root
  root1 := Elkies28.K28Q013.datum341.root
  root2 := Elkies28.K28Q013.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22957, by decide⟩ ⟨22958, by decide⟩ ⟨22959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137488) = [(22957, 2), (22958, 2), (22959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum340 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum341 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum342 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum340 (mem114 Elkies28.K28Q013.datum340 hm0) ⟨22957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum341 (mem114 Elkies28.K28Q013.datum341 hm1) ⟨22958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum342 (mem114 Elkies28.K28Q013.datum342 hm2) ⟨22959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137488

namespace Row137489
local instance : Fact (Nat.Prime 261593) := ⟨Elkies28.K28Q013.datum354.prime⟩
noncomputable def split : SplitData 261593 where
  t0 := Elkies28.K28Q013.datum354.translatedRoot
  t1 := Elkies28.K28Q013.datum355.translatedRoot
  t2 := Elkies28.K28Q013.datum356.translatedRoot
  exponent := Elkies28.K28Q013.datum354.exponent
  root0 := Elkies28.K28Q013.datum354.root
  root1 := Elkies28.K28Q013.datum355.root
  root2 := Elkies28.K28Q013.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22971, by decide⟩ ⟨22972, by decide⟩ ⟨22973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137489) = [(22971, 2), (22972, 2), (22973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum354 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum355 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum356 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum354 (mem114 Elkies28.K28Q013.datum354 hm0) ⟨22971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum355 (mem114 Elkies28.K28Q013.datum355 hm1) ⟨22972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum356 (mem114 Elkies28.K28Q013.datum356 hm2) ⟨22973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137489

namespace Row137490
local instance : Fact (Nat.Prime 261637) := ⟨Elkies28.K28Q013.datum359.prime⟩
noncomputable def split : SplitData 261637 where
  t0 := Elkies28.K28Q013.datum359.translatedRoot
  t1 := Elkies28.K28Q013.datum360.translatedRoot
  t2 := Elkies28.K28Q013.datum361.translatedRoot
  exponent := Elkies28.K28Q013.datum359.exponent
  root0 := Elkies28.K28Q013.datum359.root
  root1 := Elkies28.K28Q013.datum360.root
  root2 := Elkies28.K28Q013.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22976, by decide⟩ ⟨22977, by decide⟩ ⟨22978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137490) = [(22976, 2), (22977, 2), (22978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum359 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum360 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum361 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum359 (mem114 Elkies28.K28Q013.datum359 hm0) ⟨22976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum360 (mem114 Elkies28.K28Q013.datum360 hm1) ⟨22977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum361 (mem114 Elkies28.K28Q013.datum361 hm2) ⟨22978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137490

namespace Row137491
local instance : Fact (Nat.Prime 261739) := ⟨Elkies28.K28Q013.datum366.prime⟩
noncomputable def split : SplitData 261739 where
  t0 := Elkies28.K28Q013.datum366.translatedRoot
  t1 := Elkies28.K28Q013.datum367.translatedRoot
  t2 := Elkies28.K28Q013.datum368.translatedRoot
  exponent := Elkies28.K28Q013.datum366.exponent
  root0 := Elkies28.K28Q013.datum366.root
  root1 := Elkies28.K28Q013.datum367.root
  root2 := Elkies28.K28Q013.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22983, by decide⟩ ⟨22984, by decide⟩ ⟨22985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137491) = [(22983, 2), (22984, 2), (22985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum366 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum367 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum368 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum366 (mem114 Elkies28.K28Q013.datum366 hm0) ⟨22983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum367 (mem114 Elkies28.K28Q013.datum367 hm1) ⟨22984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum368 (mem114 Elkies28.K28Q013.datum368 hm2) ⟨22985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137491

namespace Row137492
local instance : Fact (Nat.Prime 261773) := ⟨Elkies28.K28Q013.datum370.prime⟩
noncomputable def split : SplitData 261773 where
  t0 := Elkies28.K28Q013.datum370.translatedRoot
  t1 := Elkies28.K28Q013.datum371.translatedRoot
  t2 := Elkies28.K28Q013.datum372.translatedRoot
  exponent := Elkies28.K28Q013.datum370.exponent
  root0 := Elkies28.K28Q013.datum370.root
  root1 := Elkies28.K28Q013.datum371.root
  root2 := Elkies28.K28Q013.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22987, by decide⟩ ⟨22988, by decide⟩ ⟨22989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137492) = [(22987, 2), (22988, 2), (22989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum370 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum371 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum372 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum370 (mem114 Elkies28.K28Q013.datum370 hm0) ⟨22987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum371 (mem114 Elkies28.K28Q013.datum371 hm1) ⟨22988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum372 (mem114 Elkies28.K28Q013.datum372 hm2) ⟨22989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137492

namespace Row137493
local instance : Fact (Nat.Prime 261799) := ⟨Elkies28.K28Q013.datum374.prime⟩
noncomputable def split : SplitData 261799 where
  t0 := Elkies28.K28Q013.datum374.translatedRoot
  t1 := Elkies28.K28Q013.datum375.translatedRoot
  t2 := Elkies28.K28Q013.datum376.translatedRoot
  exponent := Elkies28.K28Q013.datum374.exponent
  root0 := Elkies28.K28Q013.datum374.root
  root1 := Elkies28.K28Q013.datum375.root
  root2 := Elkies28.K28Q013.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22991, by decide⟩ ⟨22992, by decide⟩ ⟨22993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137493) = [(22991, 2), (22992, 2), (22993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum374 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum375 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum376 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum374 (mem114 Elkies28.K28Q013.datum374 hm0) ⟨22991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum375 (mem114 Elkies28.K28Q013.datum375 hm1) ⟨22992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum376 (mem114 Elkies28.K28Q013.datum376 hm2) ⟨22993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137493

namespace Row137494
local instance : Fact (Nat.Prime 261823) := ⟨Elkies28.K28Q013.datum377.prime⟩
noncomputable def split : SplitData 261823 where
  t0 := Elkies28.K28Q013.datum377.translatedRoot
  t1 := Elkies28.K28Q013.datum378.translatedRoot
  t2 := Elkies28.K28Q013.datum379.translatedRoot
  exponent := Elkies28.K28Q013.datum377.exponent
  root0 := Elkies28.K28Q013.datum377.root
  root1 := Elkies28.K28Q013.datum378.root
  root2 := Elkies28.K28Q013.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22994, by decide⟩ ⟨22995, by decide⟩ ⟨22996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137494) = [(22994, 2), (22995, 2), (22996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum377 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum378 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum379 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum377 (mem114 Elkies28.K28Q013.datum377 hm0) ⟨22994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum378 (mem114 Elkies28.K28Q013.datum378 hm1) ⟨22995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum379 (mem114 Elkies28.K28Q013.datum379 hm2) ⟨22996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137494

namespace Row137495
local instance : Fact (Nat.Prime 261847) := ⟨Elkies28.K28Q013.datum380.prime⟩
noncomputable def split : SplitData 261847 where
  t0 := Elkies28.K28Q013.datum380.translatedRoot
  t1 := Elkies28.K28Q013.datum381.translatedRoot
  t2 := Elkies28.K28Q013.datum382.translatedRoot
  exponent := Elkies28.K28Q013.datum380.exponent
  root0 := Elkies28.K28Q013.datum380.root
  root1 := Elkies28.K28Q013.datum381.root
  root2 := Elkies28.K28Q013.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22997, by decide⟩ ⟨22998, by decide⟩ ⟨22999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137495) = [(22997, 2), (22998, 2), (22999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum380 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum381 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum382 ∈ Elkies28.K28C114.rawData := by simp [Elkies28.K28C114.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum380 (mem114 Elkies28.K28Q013.datum380 hm0) ⟨22997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum381 (mem114 Elkies28.K28Q013.datum381 hm1) ⟨22998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum382 (mem114 Elkies28.K28Q013.datum382 hm2) ⟨22999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137495

namespace Row137496
local instance : Fact (Nat.Prime 261881) := ⟨Elkies28.K28Q013.datum383.prime⟩
noncomputable def split : SplitData 261881 where
  t0 := Elkies28.K28Q013.datum383.translatedRoot
  t1 := Elkies28.K28Q013.datum384.translatedRoot
  t2 := Elkies28.K28Q013.datum385.translatedRoot
  exponent := Elkies28.K28Q013.datum383.exponent
  root0 := Elkies28.K28Q013.datum383.root
  root1 := Elkies28.K28Q013.datum384.root
  root2 := Elkies28.K28Q013.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23000, by decide⟩ ⟨23001, by decide⟩ ⟨23002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137496) = [(23000, 2), (23001, 2), (23002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum383 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum384 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum385 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum383 (mem115 Elkies28.K28Q013.datum383 hm0) ⟨23000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum384 (mem115 Elkies28.K28Q013.datum384 hm1) ⟨23001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum385 (mem115 Elkies28.K28Q013.datum385 hm2) ⟨23002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137496

namespace Row137497
local instance : Fact (Nat.Prime 261959) := ⟨Elkies28.K28Q013.datum386.prime⟩
noncomputable def split : SplitData 261959 where
  t0 := Elkies28.K28Q013.datum386.translatedRoot
  t1 := Elkies28.K28Q013.datum387.translatedRoot
  t2 := Elkies28.K28Q013.datum388.translatedRoot
  exponent := Elkies28.K28Q013.datum386.exponent
  root0 := Elkies28.K28Q013.datum386.root
  root1 := Elkies28.K28Q013.datum387.root
  root2 := Elkies28.K28Q013.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23003, by decide⟩ ⟨23004, by decide⟩ ⟨23005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137497) = [(23003, 2), (23004, 2), (23005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum386 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum387 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum388 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum386 (mem115 Elkies28.K28Q013.datum386 hm0) ⟨23003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum387 (mem115 Elkies28.K28Q013.datum387 hm1) ⟨23004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum388 (mem115 Elkies28.K28Q013.datum388 hm2) ⟨23005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137497

namespace Row137498
local instance : Fact (Nat.Prime 261977) := ⟨Elkies28.K28Q013.datum390.prime⟩
noncomputable def split : SplitData 261977 where
  t0 := Elkies28.K28Q013.datum390.translatedRoot
  t1 := Elkies28.K28Q013.datum391.translatedRoot
  t2 := Elkies28.K28Q013.datum392.translatedRoot
  exponent := Elkies28.K28Q013.datum390.exponent
  root0 := Elkies28.K28Q013.datum390.root
  root1 := Elkies28.K28Q013.datum391.root
  root2 := Elkies28.K28Q013.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23007, by decide⟩ ⟨23008, by decide⟩ ⟨23009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137498) = [(23007, 2), (23008, 2), (23009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum390 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum391 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum392 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum390 (mem115 Elkies28.K28Q013.datum390 hm0) ⟨23007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum391 (mem115 Elkies28.K28Q013.datum391 hm1) ⟨23008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum392 (mem115 Elkies28.K28Q013.datum392 hm2) ⟨23009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137498

namespace Row137499
local instance : Fact (Nat.Prime 262049) := ⟨Elkies28.K28Q013.datum395.prime⟩
noncomputable def split : SplitData 262049 where
  t0 := Elkies28.K28Q013.datum395.translatedRoot
  t1 := Elkies28.K28Q013.datum396.translatedRoot
  t2 := Elkies28.K28Q013.datum397.translatedRoot
  exponent := Elkies28.K28Q013.datum395.exponent
  root0 := Elkies28.K28Q013.datum395.root
  root1 := Elkies28.K28Q013.datum396.root
  root2 := Elkies28.K28Q013.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23012, by decide⟩ ⟨23013, by decide⟩ ⟨23014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137499) = [(23012, 2), (23013, 2), (23014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum395 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum396 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum397 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum395 (mem115 Elkies28.K28Q013.datum395 hm0) ⟨23012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum396 (mem115 Elkies28.K28Q013.datum396 hm1) ⟨23013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q013.datum397 (mem115 Elkies28.K28Q013.datum397 hm2) ⟨23014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137499

namespace Row137500
local instance : Fact (Nat.Prime 262069) := ⟨Elkies28.K28Q013.datum399.prime⟩
noncomputable def split : SplitData 262069 where
  t0 := Elkies28.K28Q013.datum399.translatedRoot
  t1 := Elkies28.K28Q014.datum000.translatedRoot
  t2 := Elkies28.K28Q014.datum001.translatedRoot
  exponent := Elkies28.K28Q013.datum399.exponent
  root0 := Elkies28.K28Q013.datum399.root
  root1 := Elkies28.K28Q014.datum000.root
  root2 := Elkies28.K28Q014.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23016, by decide⟩ ⟨23017, by decide⟩ ⟨23018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137500) = [(23016, 2), (23017, 2), (23018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum399 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum000 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum001 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q013.datum399 (mem115 Elkies28.K28Q013.datum399 hm0) ⟨23016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum000 (mem115 Elkies28.K28Q014.datum000 hm1) ⟨23017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum001 (mem115 Elkies28.K28Q014.datum001 hm2) ⟨23018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137500

namespace Row137501
local instance : Fact (Nat.Prime 262153) := ⟨Elkies28.K28Q014.datum008.prime⟩
noncomputable def split : SplitData 262153 where
  t0 := Elkies28.K28Q014.datum008.translatedRoot
  t1 := Elkies28.K28Q014.datum009.translatedRoot
  t2 := Elkies28.K28Q014.datum010.translatedRoot
  exponent := Elkies28.K28Q014.datum008.exponent
  root0 := Elkies28.K28Q014.datum008.root
  root1 := Elkies28.K28Q014.datum009.root
  root2 := Elkies28.K28Q014.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23025, by decide⟩ ⟨23026, by decide⟩ ⟨23027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137501) = [(23025, 2), (23026, 2), (23027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum008 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum009 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum010 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum008 (mem115 Elkies28.K28Q014.datum008 hm0) ⟨23025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum009 (mem115 Elkies28.K28Q014.datum009 hm1) ⟨23026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum010 (mem115 Elkies28.K28Q014.datum010 hm2) ⟨23027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137501

namespace Row137502
local instance : Fact (Nat.Prime 262187) := ⟨Elkies28.K28Q014.datum011.prime⟩
noncomputable def split : SplitData 262187 where
  t0 := Elkies28.K28Q014.datum011.translatedRoot
  t1 := Elkies28.K28Q014.datum012.translatedRoot
  t2 := Elkies28.K28Q014.datum013.translatedRoot
  exponent := Elkies28.K28Q014.datum011.exponent
  root0 := Elkies28.K28Q014.datum011.root
  root1 := Elkies28.K28Q014.datum012.root
  root2 := Elkies28.K28Q014.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23028, by decide⟩ ⟨23029, by decide⟩ ⟨23030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137502) = [(23028, 2), (23029, 2), (23030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum011 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum012 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum013 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum011 (mem115 Elkies28.K28Q014.datum011 hm0) ⟨23028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum012 (mem115 Elkies28.K28Q014.datum012 hm1) ⟨23029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum013 (mem115 Elkies28.K28Q014.datum013 hm2) ⟨23030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137502

namespace Row137503
local instance : Fact (Nat.Prime 262193) := ⟨Elkies28.K28Q014.datum014.prime⟩
noncomputable def split : SplitData 262193 where
  t0 := Elkies28.K28Q014.datum014.translatedRoot
  t1 := Elkies28.K28Q014.datum015.translatedRoot
  t2 := Elkies28.K28Q014.datum016.translatedRoot
  exponent := Elkies28.K28Q014.datum014.exponent
  root0 := Elkies28.K28Q014.datum014.root
  root1 := Elkies28.K28Q014.datum015.root
  root2 := Elkies28.K28Q014.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23031, by decide⟩ ⟨23032, by decide⟩ ⟨23033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137503) = [(23031, 2), (23032, 2), (23033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum014 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum015 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum016 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum014 (mem115 Elkies28.K28Q014.datum014 hm0) ⟨23031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum015 (mem115 Elkies28.K28Q014.datum015 hm1) ⟨23032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum016 (mem115 Elkies28.K28Q014.datum016 hm2) ⟨23033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137503

namespace Row137504
local instance : Fact (Nat.Prime 262217) := ⟨Elkies28.K28Q014.datum017.prime⟩
noncomputable def split : SplitData 262217 where
  t0 := Elkies28.K28Q014.datum017.translatedRoot
  t1 := Elkies28.K28Q014.datum018.translatedRoot
  t2 := Elkies28.K28Q014.datum019.translatedRoot
  exponent := Elkies28.K28Q014.datum017.exponent
  root0 := Elkies28.K28Q014.datum017.root
  root1 := Elkies28.K28Q014.datum018.root
  root2 := Elkies28.K28Q014.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23034, by decide⟩ ⟨23035, by decide⟩ ⟨23036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137504) = [(23034, 2), (23035, 2), (23036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum017 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum018 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum019 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum017 (mem115 Elkies28.K28Q014.datum017 hm0) ⟨23034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum018 (mem115 Elkies28.K28Q014.datum018 hm1) ⟨23035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum019 (mem115 Elkies28.K28Q014.datum019 hm2) ⟨23036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137504

namespace Row137505
local instance : Fact (Nat.Prime 262271) := ⟨Elkies28.K28Q014.datum022.prime⟩
noncomputable def split : SplitData 262271 where
  t0 := Elkies28.K28Q014.datum022.translatedRoot
  t1 := Elkies28.K28Q014.datum023.translatedRoot
  t2 := Elkies28.K28Q014.datum024.translatedRoot
  exponent := Elkies28.K28Q014.datum022.exponent
  root0 := Elkies28.K28Q014.datum022.root
  root1 := Elkies28.K28Q014.datum023.root
  root2 := Elkies28.K28Q014.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23039, by decide⟩ ⟨23040, by decide⟩ ⟨23041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137505) = [(23039, 2), (23040, 2), (23041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum022 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum023 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum024 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum022 (mem115 Elkies28.K28Q014.datum022 hm0) ⟨23039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum023 (mem115 Elkies28.K28Q014.datum023 hm1) ⟨23040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum024 (mem115 Elkies28.K28Q014.datum024 hm2) ⟨23041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137505

namespace Row137506
local instance : Fact (Nat.Prime 262337) := ⟨Elkies28.K28Q014.datum027.prime⟩
noncomputable def split : SplitData 262337 where
  t0 := Elkies28.K28Q014.datum027.translatedRoot
  t1 := Elkies28.K28Q014.datum028.translatedRoot
  t2 := Elkies28.K28Q014.datum029.translatedRoot
  exponent := Elkies28.K28Q014.datum027.exponent
  root0 := Elkies28.K28Q014.datum027.root
  root1 := Elkies28.K28Q014.datum028.root
  root2 := Elkies28.K28Q014.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23044, by decide⟩ ⟨23045, by decide⟩ ⟨23046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137506) = [(23044, 2), (23045, 2), (23046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum027 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum028 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum029 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum027 (mem115 Elkies28.K28Q014.datum027 hm0) ⟨23044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum028 (mem115 Elkies28.K28Q014.datum028 hm1) ⟨23045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum029 (mem115 Elkies28.K28Q014.datum029 hm2) ⟨23046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137506

namespace Row137507
local instance : Fact (Nat.Prime 262369) := ⟨Elkies28.K28Q014.datum031.prime⟩
noncomputable def split : SplitData 262369 where
  t0 := Elkies28.K28Q014.datum031.translatedRoot
  t1 := Elkies28.K28Q014.datum032.translatedRoot
  t2 := Elkies28.K28Q014.datum033.translatedRoot
  exponent := Elkies28.K28Q014.datum031.exponent
  root0 := Elkies28.K28Q014.datum031.root
  root1 := Elkies28.K28Q014.datum032.root
  root2 := Elkies28.K28Q014.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23048, by decide⟩ ⟨23049, by decide⟩ ⟨23050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137507) = [(23048, 2), (23049, 2), (23050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum031 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum032 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum033 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum031 (mem115 Elkies28.K28Q014.datum031 hm0) ⟨23048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum032 (mem115 Elkies28.K28Q014.datum032 hm1) ⟨23049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum033 (mem115 Elkies28.K28Q014.datum033 hm2) ⟨23050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137507

namespace Row137508
local instance : Fact (Nat.Prime 262597) := ⟨Elkies28.K28Q014.datum042.prime⟩
noncomputable def split : SplitData 262597 where
  t0 := Elkies28.K28Q014.datum042.translatedRoot
  t1 := Elkies28.K28Q014.datum043.translatedRoot
  t2 := Elkies28.K28Q014.datum044.translatedRoot
  exponent := Elkies28.K28Q014.datum042.exponent
  root0 := Elkies28.K28Q014.datum042.root
  root1 := Elkies28.K28Q014.datum043.root
  root2 := Elkies28.K28Q014.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23059, by decide⟩ ⟨23060, by decide⟩ ⟨23061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137508) = [(23059, 2), (23060, 2), (23061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum042 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum043 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum044 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum042 (mem115 Elkies28.K28Q014.datum042 hm0) ⟨23059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum043 (mem115 Elkies28.K28Q014.datum043 hm1) ⟨23060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum044 (mem115 Elkies28.K28Q014.datum044 hm2) ⟨23061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137508

namespace Row137509
local instance : Fact (Nat.Prime 262627) := ⟨Elkies28.K28Q014.datum046.prime⟩
noncomputable def split : SplitData 262627 where
  t0 := Elkies28.K28Q014.datum046.translatedRoot
  t1 := Elkies28.K28Q014.datum047.translatedRoot
  t2 := Elkies28.K28Q014.datum048.translatedRoot
  exponent := Elkies28.K28Q014.datum046.exponent
  root0 := Elkies28.K28Q014.datum046.root
  root1 := Elkies28.K28Q014.datum047.root
  root2 := Elkies28.K28Q014.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23063, by decide⟩ ⟨23064, by decide⟩ ⟨23065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137509) = [(23063, 2), (23064, 2), (23065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum046 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum047 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum048 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum046 (mem115 Elkies28.K28Q014.datum046 hm0) ⟨23063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum047 (mem115 Elkies28.K28Q014.datum047 hm1) ⟨23064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum048 (mem115 Elkies28.K28Q014.datum048 hm2) ⟨23065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137509

namespace Row137510
local instance : Fact (Nat.Prime 262747) := ⟨Elkies28.K28Q014.datum054.prime⟩
noncomputable def split : SplitData 262747 where
  t0 := Elkies28.K28Q014.datum054.translatedRoot
  t1 := Elkies28.K28Q014.datum055.translatedRoot
  t2 := Elkies28.K28Q014.datum056.translatedRoot
  exponent := Elkies28.K28Q014.datum054.exponent
  root0 := Elkies28.K28Q014.datum054.root
  root1 := Elkies28.K28Q014.datum055.root
  root2 := Elkies28.K28Q014.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23071, by decide⟩ ⟨23072, by decide⟩ ⟨23073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137510) = [(23071, 2), (23072, 2), (23073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum054 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum055 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum056 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum054 (mem115 Elkies28.K28Q014.datum054 hm0) ⟨23071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum055 (mem115 Elkies28.K28Q014.datum055 hm1) ⟨23072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum056 (mem115 Elkies28.K28Q014.datum056 hm2) ⟨23073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137510

namespace Row137511
local instance : Fact (Nat.Prime 262783) := ⟨Elkies28.K28Q014.datum057.prime⟩
noncomputable def split : SplitData 262783 where
  t0 := Elkies28.K28Q014.datum057.translatedRoot
  t1 := Elkies28.K28Q014.datum058.translatedRoot
  t2 := Elkies28.K28Q014.datum059.translatedRoot
  exponent := Elkies28.K28Q014.datum057.exponent
  root0 := Elkies28.K28Q014.datum057.root
  root1 := Elkies28.K28Q014.datum058.root
  root2 := Elkies28.K28Q014.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23074, by decide⟩ ⟨23075, by decide⟩ ⟨23076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137511) = [(23074, 2), (23075, 2), (23076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum057 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum058 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum059 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum057 (mem115 Elkies28.K28Q014.datum057 hm0) ⟨23074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum058 (mem115 Elkies28.K28Q014.datum058 hm1) ⟨23075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum059 (mem115 Elkies28.K28Q014.datum059 hm2) ⟨23076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137511

namespace Row137512
local instance : Fact (Nat.Prime 262853) := ⟨Elkies28.K28Q014.datum062.prime⟩
noncomputable def split : SplitData 262853 where
  t0 := Elkies28.K28Q014.datum062.translatedRoot
  t1 := Elkies28.K28Q014.datum063.translatedRoot
  t2 := Elkies28.K28Q014.datum064.translatedRoot
  exponent := Elkies28.K28Q014.datum062.exponent
  root0 := Elkies28.K28Q014.datum062.root
  root1 := Elkies28.K28Q014.datum063.root
  root2 := Elkies28.K28Q014.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23079, by decide⟩ ⟨23080, by decide⟩ ⟨23081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137512) = [(23079, 2), (23080, 2), (23081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum062 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum063 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum064 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum062 (mem115 Elkies28.K28Q014.datum062 hm0) ⟨23079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum063 (mem115 Elkies28.K28Q014.datum063 hm1) ⟨23080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum064 (mem115 Elkies28.K28Q014.datum064 hm2) ⟨23081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137512

namespace Row137513
local instance : Fact (Nat.Prime 262937) := ⟨Elkies28.K28Q014.datum066.prime⟩
noncomputable def split : SplitData 262937 where
  t0 := Elkies28.K28Q014.datum066.translatedRoot
  t1 := Elkies28.K28Q014.datum067.translatedRoot
  t2 := Elkies28.K28Q014.datum068.translatedRoot
  exponent := Elkies28.K28Q014.datum066.exponent
  root0 := Elkies28.K28Q014.datum066.root
  root1 := Elkies28.K28Q014.datum067.root
  root2 := Elkies28.K28Q014.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23083, by decide⟩ ⟨23084, by decide⟩ ⟨23085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137513) = [(23083, 2), (23084, 2), (23085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum066 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum067 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum068 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum066 (mem115 Elkies28.K28Q014.datum066 hm0) ⟨23083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum067 (mem115 Elkies28.K28Q014.datum067 hm1) ⟨23084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum068 (mem115 Elkies28.K28Q014.datum068 hm2) ⟨23085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137513

namespace Row137514
local instance : Fact (Nat.Prime 263257) := ⟨Elkies28.K28Q014.datum084.prime⟩
noncomputable def split : SplitData 263257 where
  t0 := Elkies28.K28Q014.datum084.translatedRoot
  t1 := Elkies28.K28Q014.datum085.translatedRoot
  t2 := Elkies28.K28Q014.datum086.translatedRoot
  exponent := Elkies28.K28Q014.datum084.exponent
  root0 := Elkies28.K28Q014.datum084.root
  root1 := Elkies28.K28Q014.datum085.root
  root2 := Elkies28.K28Q014.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23101, by decide⟩ ⟨23102, by decide⟩ ⟨23103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137514) = [(23101, 2), (23102, 2), (23103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum084 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum085 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum086 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum084 (mem115 Elkies28.K28Q014.datum084 hm0) ⟨23101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum085 (mem115 Elkies28.K28Q014.datum085 hm1) ⟨23102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum086 (mem115 Elkies28.K28Q014.datum086 hm2) ⟨23103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137514

namespace Row137515
local instance : Fact (Nat.Prime 263293) := ⟨Elkies28.K28Q014.datum088.prime⟩
noncomputable def split : SplitData 263293 where
  t0 := Elkies28.K28Q014.datum088.translatedRoot
  t1 := Elkies28.K28Q014.datum089.translatedRoot
  t2 := Elkies28.K28Q014.datum090.translatedRoot
  exponent := Elkies28.K28Q014.datum088.exponent
  root0 := Elkies28.K28Q014.datum088.root
  root1 := Elkies28.K28Q014.datum089.root
  root2 := Elkies28.K28Q014.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23105, by decide⟩ ⟨23106, by decide⟩ ⟨23107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137515) = [(23105, 2), (23106, 2), (23107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum088 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum089 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum090 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum088 (mem115 Elkies28.K28Q014.datum088 hm0) ⟨23105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum089 (mem115 Elkies28.K28Q014.datum089 hm1) ⟨23106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum090 (mem115 Elkies28.K28Q014.datum090 hm2) ⟨23107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137515

namespace Row137516
local instance : Fact (Nat.Prime 263303) := ⟨Elkies28.K28Q014.datum091.prime⟩
noncomputable def split : SplitData 263303 where
  t0 := Elkies28.K28Q014.datum091.translatedRoot
  t1 := Elkies28.K28Q014.datum092.translatedRoot
  t2 := Elkies28.K28Q014.datum093.translatedRoot
  exponent := Elkies28.K28Q014.datum091.exponent
  root0 := Elkies28.K28Q014.datum091.root
  root1 := Elkies28.K28Q014.datum092.root
  root2 := Elkies28.K28Q014.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23108, by decide⟩ ⟨23109, by decide⟩ ⟨23110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137516) = [(23108, 2), (23109, 2), (23110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum091 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum092 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum093 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum091 (mem115 Elkies28.K28Q014.datum091 hm0) ⟨23108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum092 (mem115 Elkies28.K28Q014.datum092 hm1) ⟨23109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum093 (mem115 Elkies28.K28Q014.datum093 hm2) ⟨23110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137516

namespace Row137517
local instance : Fact (Nat.Prime 263387) := ⟨Elkies28.K28Q014.datum097.prime⟩
noncomputable def split : SplitData 263387 where
  t0 := Elkies28.K28Q014.datum097.translatedRoot
  t1 := Elkies28.K28Q014.datum098.translatedRoot
  t2 := Elkies28.K28Q014.datum099.translatedRoot
  exponent := Elkies28.K28Q014.datum097.exponent
  root0 := Elkies28.K28Q014.datum097.root
  root1 := Elkies28.K28Q014.datum098.root
  root2 := Elkies28.K28Q014.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23114, by decide⟩ ⟨23115, by decide⟩ ⟨23116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137517) = [(23114, 2), (23115, 2), (23116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum097 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum098 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum099 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum097 (mem115 Elkies28.K28Q014.datum097 hm0) ⟨23114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum098 (mem115 Elkies28.K28Q014.datum098 hm1) ⟨23115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum099 (mem115 Elkies28.K28Q014.datum099 hm2) ⟨23116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137517

namespace Row137518
local instance : Fact (Nat.Prime 263503) := ⟨Elkies28.K28Q014.datum102.prime⟩
noncomputable def split : SplitData 263503 where
  t0 := Elkies28.K28Q014.datum102.translatedRoot
  t1 := Elkies28.K28Q014.datum103.translatedRoot
  t2 := Elkies28.K28Q014.datum104.translatedRoot
  exponent := Elkies28.K28Q014.datum102.exponent
  root0 := Elkies28.K28Q014.datum102.root
  root1 := Elkies28.K28Q014.datum103.root
  root2 := Elkies28.K28Q014.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23119, by decide⟩ ⟨23120, by decide⟩ ⟨23121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137518) = [(23119, 2), (23120, 2), (23121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum102 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum103 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum104 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum102 (mem115 Elkies28.K28Q014.datum102 hm0) ⟨23119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum103 (mem115 Elkies28.K28Q014.datum103 hm1) ⟨23120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum104 (mem115 Elkies28.K28Q014.datum104 hm2) ⟨23121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137518

namespace Row137519
local instance : Fact (Nat.Prime 263513) := ⟨Elkies28.K28Q014.datum105.prime⟩
noncomputable def split : SplitData 263513 where
  t0 := Elkies28.K28Q014.datum105.translatedRoot
  t1 := Elkies28.K28Q014.datum106.translatedRoot
  t2 := Elkies28.K28Q014.datum107.translatedRoot
  exponent := Elkies28.K28Q014.datum105.exponent
  root0 := Elkies28.K28Q014.datum105.root
  root1 := Elkies28.K28Q014.datum106.root
  root2 := Elkies28.K28Q014.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23122, by decide⟩ ⟨23123, by decide⟩ ⟨23124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137519) = [(23122, 2), (23123, 2), (23124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum105 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum106 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum107 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum105 (mem115 Elkies28.K28Q014.datum105 hm0) ⟨23122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum106 (mem115 Elkies28.K28Q014.datum106 hm1) ⟨23123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum107 (mem115 Elkies28.K28Q014.datum107 hm2) ⟨23124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137519

namespace Row137520
local instance : Fact (Nat.Prime 263597) := ⟨Elkies28.K28Q014.datum115.prime⟩
noncomputable def split : SplitData 263597 where
  t0 := Elkies28.K28Q014.datum115.translatedRoot
  t1 := Elkies28.K28Q014.datum116.translatedRoot
  t2 := Elkies28.K28Q014.datum117.translatedRoot
  exponent := Elkies28.K28Q014.datum115.exponent
  root0 := Elkies28.K28Q014.datum115.root
  root1 := Elkies28.K28Q014.datum116.root
  root2 := Elkies28.K28Q014.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23132, by decide⟩ ⟨23133, by decide⟩ ⟨23134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137520) = [(23132, 2), (23133, 2), (23134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum115 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum116 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum117 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum115 (mem115 Elkies28.K28Q014.datum115 hm0) ⟨23132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum116 (mem115 Elkies28.K28Q014.datum116 hm1) ⟨23133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum117 (mem115 Elkies28.K28Q014.datum117 hm2) ⟨23134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137520

namespace Row137521
local instance : Fact (Nat.Prime 263609) := ⟨Elkies28.K28Q014.datum118.prime⟩
noncomputable def split : SplitData 263609 where
  t0 := Elkies28.K28Q014.datum118.translatedRoot
  t1 := Elkies28.K28Q014.datum119.translatedRoot
  t2 := Elkies28.K28Q014.datum120.translatedRoot
  exponent := Elkies28.K28Q014.datum118.exponent
  root0 := Elkies28.K28Q014.datum118.root
  root1 := Elkies28.K28Q014.datum119.root
  root2 := Elkies28.K28Q014.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23135, by decide⟩ ⟨23136, by decide⟩ ⟨23137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137521) = [(23135, 2), (23136, 2), (23137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum118 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum119 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum120 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum118 (mem115 Elkies28.K28Q014.datum118 hm0) ⟨23135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum119 (mem115 Elkies28.K28Q014.datum119 hm1) ⟨23136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum120 (mem115 Elkies28.K28Q014.datum120 hm2) ⟨23137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137521

namespace Row137522
local instance : Fact (Nat.Prime 263803) := ⟨Elkies28.K28Q014.datum125.prime⟩
noncomputable def split : SplitData 263803 where
  t0 := Elkies28.K28Q014.datum125.translatedRoot
  t1 := Elkies28.K28Q014.datum126.translatedRoot
  t2 := Elkies28.K28Q014.datum127.translatedRoot
  exponent := Elkies28.K28Q014.datum125.exponent
  root0 := Elkies28.K28Q014.datum125.root
  root1 := Elkies28.K28Q014.datum126.root
  root2 := Elkies28.K28Q014.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23142, by decide⟩ ⟨23143, by decide⟩ ⟨23144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137522) = [(23142, 2), (23143, 2), (23144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum125 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum126 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum127 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum125 (mem115 Elkies28.K28Q014.datum125 hm0) ⟨23142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum126 (mem115 Elkies28.K28Q014.datum126 hm1) ⟨23143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum127 (mem115 Elkies28.K28Q014.datum127 hm2) ⟨23144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137522

namespace Row137523
local instance : Fact (Nat.Prime 263869) := ⟨Elkies28.K28Q014.datum134.prime⟩
noncomputable def split : SplitData 263869 where
  t0 := Elkies28.K28Q014.datum134.translatedRoot
  t1 := Elkies28.K28Q014.datum135.translatedRoot
  t2 := Elkies28.K28Q014.datum136.translatedRoot
  exponent := Elkies28.K28Q014.datum134.exponent
  root0 := Elkies28.K28Q014.datum134.root
  root1 := Elkies28.K28Q014.datum135.root
  root2 := Elkies28.K28Q014.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23151, by decide⟩ ⟨23152, by decide⟩ ⟨23153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137523) = [(23151, 2), (23152, 2), (23153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum134 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum135 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum136 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum134 (mem115 Elkies28.K28Q014.datum134 hm0) ⟨23151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum135 (mem115 Elkies28.K28Q014.datum135 hm1) ⟨23152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum136 (mem115 Elkies28.K28Q014.datum136 hm2) ⟨23153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137523

namespace Row137524
local instance : Fact (Nat.Prime 263909) := ⟨Elkies28.K28Q014.datum139.prime⟩
noncomputable def split : SplitData 263909 where
  t0 := Elkies28.K28Q014.datum139.translatedRoot
  t1 := Elkies28.K28Q014.datum140.translatedRoot
  t2 := Elkies28.K28Q014.datum141.translatedRoot
  exponent := Elkies28.K28Q014.datum139.exponent
  root0 := Elkies28.K28Q014.datum139.root
  root1 := Elkies28.K28Q014.datum140.root
  root2 := Elkies28.K28Q014.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23156, by decide⟩ ⟨23157, by decide⟩ ⟨23158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137524) = [(23156, 2), (23157, 2), (23158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum139 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum140 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum141 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum139 (mem115 Elkies28.K28Q014.datum139 hm0) ⟨23156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum140 (mem115 Elkies28.K28Q014.datum140 hm1) ⟨23157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum141 (mem115 Elkies28.K28Q014.datum141 hm2) ⟨23158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137524

namespace Row137525
local instance : Fact (Nat.Prime 263933) := ⟨Elkies28.K28Q014.datum143.prime⟩
noncomputable def split : SplitData 263933 where
  t0 := Elkies28.K28Q014.datum143.translatedRoot
  t1 := Elkies28.K28Q014.datum144.translatedRoot
  t2 := Elkies28.K28Q014.datum145.translatedRoot
  exponent := Elkies28.K28Q014.datum143.exponent
  root0 := Elkies28.K28Q014.datum143.root
  root1 := Elkies28.K28Q014.datum144.root
  root2 := Elkies28.K28Q014.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23160, by decide⟩ ⟨23161, by decide⟩ ⟨23162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137525) = [(23160, 2), (23161, 2), (23162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum143 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum144 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum145 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum143 (mem115 Elkies28.K28Q014.datum143 hm0) ⟨23160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum144 (mem115 Elkies28.K28Q014.datum144 hm1) ⟨23161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum145 (mem115 Elkies28.K28Q014.datum145 hm2) ⟨23162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137525

namespace Row137526
local instance : Fact (Nat.Prime 263951) := ⟨Elkies28.K28Q014.datum147.prime⟩
noncomputable def split : SplitData 263951 where
  t0 := Elkies28.K28Q014.datum147.translatedRoot
  t1 := Elkies28.K28Q014.datum148.translatedRoot
  t2 := Elkies28.K28Q014.datum149.translatedRoot
  exponent := Elkies28.K28Q014.datum147.exponent
  root0 := Elkies28.K28Q014.datum147.root
  root1 := Elkies28.K28Q014.datum148.root
  root2 := Elkies28.K28Q014.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23164, by decide⟩ ⟨23165, by decide⟩ ⟨23166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137526) = [(23164, 2), (23165, 2), (23166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum147 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum148 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum149 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum147 (mem115 Elkies28.K28Q014.datum147 hm0) ⟨23164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum148 (mem115 Elkies28.K28Q014.datum148 hm1) ⟨23165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum149 (mem115 Elkies28.K28Q014.datum149 hm2) ⟨23166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137526

namespace Row137527
local instance : Fact (Nat.Prime 264053) := ⟨Elkies28.K28Q014.datum154.prime⟩
noncomputable def split : SplitData 264053 where
  t0 := Elkies28.K28Q014.datum154.translatedRoot
  t1 := Elkies28.K28Q014.datum155.translatedRoot
  t2 := Elkies28.K28Q014.datum156.translatedRoot
  exponent := Elkies28.K28Q014.datum154.exponent
  root0 := Elkies28.K28Q014.datum154.root
  root1 := Elkies28.K28Q014.datum155.root
  root2 := Elkies28.K28Q014.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23171, by decide⟩ ⟨23172, by decide⟩ ⟨23173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137527) = [(23171, 2), (23172, 2), (23173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum154 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum155 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum156 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum154 (mem115 Elkies28.K28Q014.datum154 hm0) ⟨23171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum155 (mem115 Elkies28.K28Q014.datum155 hm1) ⟨23172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum156 (mem115 Elkies28.K28Q014.datum156 hm2) ⟨23173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137527

namespace Row137528
local instance : Fact (Nat.Prime 264113) := ⟨Elkies28.K28Q014.datum159.prime⟩
noncomputable def split : SplitData 264113 where
  t0 := Elkies28.K28Q014.datum159.translatedRoot
  t1 := Elkies28.K28Q014.datum160.translatedRoot
  t2 := Elkies28.K28Q014.datum161.translatedRoot
  exponent := Elkies28.K28Q014.datum159.exponent
  root0 := Elkies28.K28Q014.datum159.root
  root1 := Elkies28.K28Q014.datum160.root
  root2 := Elkies28.K28Q014.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23176, by decide⟩ ⟨23177, by decide⟩ ⟨23178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137528) = [(23176, 2), (23177, 2), (23178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum159 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum160 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum161 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum159 (mem115 Elkies28.K28Q014.datum159 hm0) ⟨23176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum160 (mem115 Elkies28.K28Q014.datum160 hm1) ⟨23177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum161 (mem115 Elkies28.K28Q014.datum161 hm2) ⟨23178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137528

namespace Row137529
local instance : Fact (Nat.Prime 264221) := ⟨Elkies28.K28Q014.datum165.prime⟩
noncomputable def split : SplitData 264221 where
  t0 := Elkies28.K28Q014.datum165.translatedRoot
  t1 := Elkies28.K28Q014.datum166.translatedRoot
  t2 := Elkies28.K28Q014.datum167.translatedRoot
  exponent := Elkies28.K28Q014.datum165.exponent
  root0 := Elkies28.K28Q014.datum165.root
  root1 := Elkies28.K28Q014.datum166.root
  root2 := Elkies28.K28Q014.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23182, by decide⟩ ⟨23183, by decide⟩ ⟨23184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137529) = [(23182, 2), (23183, 2), (23184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum165 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum166 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum167 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum165 (mem115 Elkies28.K28Q014.datum165 hm0) ⟨23182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum166 (mem115 Elkies28.K28Q014.datum166 hm1) ⟨23183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum167 (mem115 Elkies28.K28Q014.datum167 hm2) ⟨23184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137529

namespace Row137530
local instance : Fact (Nat.Prime 264343) := ⟨Elkies28.K28Q014.datum171.prime⟩
noncomputable def split : SplitData 264343 where
  t0 := Elkies28.K28Q014.datum171.translatedRoot
  t1 := Elkies28.K28Q014.datum172.translatedRoot
  t2 := Elkies28.K28Q014.datum173.translatedRoot
  exponent := Elkies28.K28Q014.datum171.exponent
  root0 := Elkies28.K28Q014.datum171.root
  root1 := Elkies28.K28Q014.datum172.root
  root2 := Elkies28.K28Q014.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23188, by decide⟩ ⟨23189, by decide⟩ ⟨23190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137530) = [(23188, 2), (23189, 2), (23190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum171 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum172 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum173 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum171 (mem115 Elkies28.K28Q014.datum171 hm0) ⟨23188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum172 (mem115 Elkies28.K28Q014.datum172 hm1) ⟨23189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum173 (mem115 Elkies28.K28Q014.datum173 hm2) ⟨23190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137530

namespace Row137531
local instance : Fact (Nat.Prime 264443) := ⟨Elkies28.K28Q014.datum176.prime⟩
noncomputable def split : SplitData 264443 where
  t0 := Elkies28.K28Q014.datum176.translatedRoot
  t1 := Elkies28.K28Q014.datum177.translatedRoot
  t2 := Elkies28.K28Q014.datum178.translatedRoot
  exponent := Elkies28.K28Q014.datum176.exponent
  root0 := Elkies28.K28Q014.datum176.root
  root1 := Elkies28.K28Q014.datum177.root
  root2 := Elkies28.K28Q014.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23193, by decide⟩ ⟨23194, by decide⟩ ⟨23195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137531) = [(23193, 2), (23194, 2), (23195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum176 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum177 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum178 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum176 (mem115 Elkies28.K28Q014.datum176 hm0) ⟨23193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum177 (mem115 Elkies28.K28Q014.datum177 hm1) ⟨23194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum178 (mem115 Elkies28.K28Q014.datum178 hm2) ⟨23195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137531

namespace Row137532
local instance : Fact (Nat.Prime 264553) := ⟨Elkies28.K28Q014.datum181.prime⟩
noncomputable def split : SplitData 264553 where
  t0 := Elkies28.K28Q014.datum181.translatedRoot
  t1 := Elkies28.K28Q014.datum182.translatedRoot
  t2 := Elkies28.K28Q014.datum183.translatedRoot
  exponent := Elkies28.K28Q014.datum181.exponent
  root0 := Elkies28.K28Q014.datum181.root
  root1 := Elkies28.K28Q014.datum182.root
  root2 := Elkies28.K28Q014.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23198, by decide⟩ ⟨23199, by decide⟩ ⟨23200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137532) = [(23198, 2), (23199, 2), (23200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum181 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum182 ∈ Elkies28.K28C115.rawData := by simp [Elkies28.K28C115.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum183 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum181 (mem115 Elkies28.K28Q014.datum181 hm0) ⟨23198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum182 (mem115 Elkies28.K28Q014.datum182 hm1) ⟨23199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum183 (mem116 Elkies28.K28Q014.datum183 hm2) ⟨23200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137532

namespace Row137533
local instance : Fact (Nat.Prime 264601) := ⟨Elkies28.K28Q014.datum185.prime⟩
noncomputable def split : SplitData 264601 where
  t0 := Elkies28.K28Q014.datum185.translatedRoot
  t1 := Elkies28.K28Q014.datum186.translatedRoot
  t2 := Elkies28.K28Q014.datum187.translatedRoot
  exponent := Elkies28.K28Q014.datum185.exponent
  root0 := Elkies28.K28Q014.datum185.root
  root1 := Elkies28.K28Q014.datum186.root
  root2 := Elkies28.K28Q014.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23202, by decide⟩ ⟨23203, by decide⟩ ⟨23204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137533) = [(23202, 2), (23203, 2), (23204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum185 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum186 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum187 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum185 (mem116 Elkies28.K28Q014.datum185 hm0) ⟨23202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum186 (mem116 Elkies28.K28Q014.datum186 hm1) ⟨23203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum187 (mem116 Elkies28.K28Q014.datum187 hm2) ⟨23204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137533

namespace Row137534
local instance : Fact (Nat.Prime 264763) := ⟨Elkies28.K28Q014.datum193.prime⟩
noncomputable def split : SplitData 264763 where
  t0 := Elkies28.K28Q014.datum193.translatedRoot
  t1 := Elkies28.K28Q014.datum194.translatedRoot
  t2 := Elkies28.K28Q014.datum195.translatedRoot
  exponent := Elkies28.K28Q014.datum193.exponent
  root0 := Elkies28.K28Q014.datum193.root
  root1 := Elkies28.K28Q014.datum194.root
  root2 := Elkies28.K28Q014.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23210, by decide⟩ ⟨23211, by decide⟩ ⟨23212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137534) = [(23210, 2), (23211, 2), (23212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum193 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum194 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum195 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum193 (mem116 Elkies28.K28Q014.datum193 hm0) ⟨23210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum194 (mem116 Elkies28.K28Q014.datum194 hm1) ⟨23211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum195 (mem116 Elkies28.K28Q014.datum195 hm2) ⟨23212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137534

namespace Row137535
local instance : Fact (Nat.Prime 264827) := ⟨Elkies28.K28Q014.datum198.prime⟩
noncomputable def split : SplitData 264827 where
  t0 := Elkies28.K28Q014.datum198.translatedRoot
  t1 := Elkies28.K28Q014.datum199.translatedRoot
  t2 := Elkies28.K28Q014.datum200.translatedRoot
  exponent := Elkies28.K28Q014.datum198.exponent
  root0 := Elkies28.K28Q014.datum198.root
  root1 := Elkies28.K28Q014.datum199.root
  root2 := Elkies28.K28Q014.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23215, by decide⟩ ⟨23216, by decide⟩ ⟨23217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137535) = [(23215, 2), (23216, 2), (23217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum198 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum199 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum200 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum198 (mem116 Elkies28.K28Q014.datum198 hm0) ⟨23215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum199 (mem116 Elkies28.K28Q014.datum199 hm1) ⟨23216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum200 (mem116 Elkies28.K28Q014.datum200 hm2) ⟨23217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137535

namespace Row137536
local instance : Fact (Nat.Prime 264893) := ⟨Elkies28.K28Q014.datum203.prime⟩
noncomputable def split : SplitData 264893 where
  t0 := Elkies28.K28Q014.datum203.translatedRoot
  t1 := Elkies28.K28Q014.datum204.translatedRoot
  t2 := Elkies28.K28Q014.datum205.translatedRoot
  exponent := Elkies28.K28Q014.datum203.exponent
  root0 := Elkies28.K28Q014.datum203.root
  root1 := Elkies28.K28Q014.datum204.root
  root2 := Elkies28.K28Q014.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23220, by decide⟩ ⟨23221, by decide⟩ ⟨23222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137536) = [(23220, 2), (23221, 2), (23222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum203 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum204 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum205 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum203 (mem116 Elkies28.K28Q014.datum203 hm0) ⟨23220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum204 (mem116 Elkies28.K28Q014.datum204 hm1) ⟨23221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum205 (mem116 Elkies28.K28Q014.datum205 hm2) ⟨23222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137536

namespace Row137537
local instance : Fact (Nat.Prime 264899) := ⟨Elkies28.K28Q014.datum206.prime⟩
noncomputable def split : SplitData 264899 where
  t0 := Elkies28.K28Q014.datum206.translatedRoot
  t1 := Elkies28.K28Q014.datum207.translatedRoot
  t2 := Elkies28.K28Q014.datum208.translatedRoot
  exponent := Elkies28.K28Q014.datum206.exponent
  root0 := Elkies28.K28Q014.datum206.root
  root1 := Elkies28.K28Q014.datum207.root
  root2 := Elkies28.K28Q014.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23223, by decide⟩ ⟨23224, by decide⟩ ⟨23225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137537) = [(23223, 2), (23224, 2), (23225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum206 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum207 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum208 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum206 (mem116 Elkies28.K28Q014.datum206 hm0) ⟨23223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum207 (mem116 Elkies28.K28Q014.datum207 hm1) ⟨23224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum208 (mem116 Elkies28.K28Q014.datum208 hm2) ⟨23225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137537

namespace Row137538
local instance : Fact (Nat.Prime 264977) := ⟨Elkies28.K28Q014.datum214.prime⟩
noncomputable def split : SplitData 264977 where
  t0 := Elkies28.K28Q014.datum214.translatedRoot
  t1 := Elkies28.K28Q014.datum215.translatedRoot
  t2 := Elkies28.K28Q014.datum216.translatedRoot
  exponent := Elkies28.K28Q014.datum214.exponent
  root0 := Elkies28.K28Q014.datum214.root
  root1 := Elkies28.K28Q014.datum215.root
  root2 := Elkies28.K28Q014.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23231, by decide⟩ ⟨23232, by decide⟩ ⟨23233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137538) = [(23231, 2), (23232, 2), (23233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum214 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum215 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum216 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum214 (mem116 Elkies28.K28Q014.datum214 hm0) ⟨23231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum215 (mem116 Elkies28.K28Q014.datum215 hm1) ⟨23232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum216 (mem116 Elkies28.K28Q014.datum216 hm2) ⟨23233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137538

namespace Row137539
local instance : Fact (Nat.Prime 264991) := ⟨Elkies28.K28Q014.datum217.prime⟩
noncomputable def split : SplitData 264991 where
  t0 := Elkies28.K28Q014.datum217.translatedRoot
  t1 := Elkies28.K28Q014.datum218.translatedRoot
  t2 := Elkies28.K28Q014.datum219.translatedRoot
  exponent := Elkies28.K28Q014.datum217.exponent
  root0 := Elkies28.K28Q014.datum217.root
  root1 := Elkies28.K28Q014.datum218.root
  root2 := Elkies28.K28Q014.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23234, by decide⟩ ⟨23235, by decide⟩ ⟨23236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137539) = [(23234, 2), (23235, 2), (23236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum217 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum218 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum219 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum217 (mem116 Elkies28.K28Q014.datum217 hm0) ⟨23234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum218 (mem116 Elkies28.K28Q014.datum218 hm1) ⟨23235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum219 (mem116 Elkies28.K28Q014.datum219 hm2) ⟨23236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137539

namespace Row137540
local instance : Fact (Nat.Prime 265193) := ⟨Elkies28.K28Q014.datum228.prime⟩
noncomputable def split : SplitData 265193 where
  t0 := Elkies28.K28Q014.datum228.translatedRoot
  t1 := Elkies28.K28Q014.datum229.translatedRoot
  t2 := Elkies28.K28Q014.datum230.translatedRoot
  exponent := Elkies28.K28Q014.datum228.exponent
  root0 := Elkies28.K28Q014.datum228.root
  root1 := Elkies28.K28Q014.datum229.root
  root2 := Elkies28.K28Q014.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23245, by decide⟩ ⟨23246, by decide⟩ ⟨23247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137540) = [(23245, 2), (23246, 2), (23247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum228 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum229 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum230 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum228 (mem116 Elkies28.K28Q014.datum228 hm0) ⟨23245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum229 (mem116 Elkies28.K28Q014.datum229 hm1) ⟨23246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum230 (mem116 Elkies28.K28Q014.datum230 hm2) ⟨23247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137540

namespace Row137541
local instance : Fact (Nat.Prime 265273) := ⟨Elkies28.K28Q014.datum235.prime⟩
noncomputable def split : SplitData 265273 where
  t0 := Elkies28.K28Q014.datum235.translatedRoot
  t1 := Elkies28.K28Q014.datum236.translatedRoot
  t2 := Elkies28.K28Q014.datum237.translatedRoot
  exponent := Elkies28.K28Q014.datum235.exponent
  root0 := Elkies28.K28Q014.datum235.root
  root1 := Elkies28.K28Q014.datum236.root
  root2 := Elkies28.K28Q014.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23252, by decide⟩ ⟨23253, by decide⟩ ⟨23254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137541) = [(23252, 2), (23253, 2), (23254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum235 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum236 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum237 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum235 (mem116 Elkies28.K28Q014.datum235 hm0) ⟨23252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum236 (mem116 Elkies28.K28Q014.datum236 hm1) ⟨23253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum237 (mem116 Elkies28.K28Q014.datum237 hm2) ⟨23254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137541

namespace Row137542
local instance : Fact (Nat.Prime 265277) := ⟨Elkies28.K28Q014.datum238.prime⟩
noncomputable def split : SplitData 265277 where
  t0 := Elkies28.K28Q014.datum238.translatedRoot
  t1 := Elkies28.K28Q014.datum239.translatedRoot
  t2 := Elkies28.K28Q014.datum240.translatedRoot
  exponent := Elkies28.K28Q014.datum238.exponent
  root0 := Elkies28.K28Q014.datum238.root
  root1 := Elkies28.K28Q014.datum239.root
  root2 := Elkies28.K28Q014.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23255, by decide⟩ ⟨23256, by decide⟩ ⟨23257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137542) = [(23255, 2), (23256, 2), (23257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum238 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum239 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum240 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum238 (mem116 Elkies28.K28Q014.datum238 hm0) ⟨23255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum239 (mem116 Elkies28.K28Q014.datum239 hm1) ⟨23256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum240 (mem116 Elkies28.K28Q014.datum240 hm2) ⟨23257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137542

namespace Row137543
local instance : Fact (Nat.Prime 265567) := ⟨Elkies28.K28Q014.datum251.prime⟩
noncomputable def split : SplitData 265567 where
  t0 := Elkies28.K28Q014.datum251.translatedRoot
  t1 := Elkies28.K28Q014.datum252.translatedRoot
  t2 := Elkies28.K28Q014.datum253.translatedRoot
  exponent := Elkies28.K28Q014.datum251.exponent
  root0 := Elkies28.K28Q014.datum251.root
  root1 := Elkies28.K28Q014.datum252.root
  root2 := Elkies28.K28Q014.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23268, by decide⟩ ⟨23269, by decide⟩ ⟨23270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137543) = [(23268, 2), (23269, 2), (23270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum251 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum252 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum253 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum251 (mem116 Elkies28.K28Q014.datum251 hm0) ⟨23268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum252 (mem116 Elkies28.K28Q014.datum252 hm1) ⟨23269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum253 (mem116 Elkies28.K28Q014.datum253 hm2) ⟨23270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137543

namespace Row137544
local instance : Fact (Nat.Prime 265703) := ⟨Elkies28.K28Q014.datum257.prime⟩
noncomputable def split : SplitData 265703 where
  t0 := Elkies28.K28Q014.datum257.translatedRoot
  t1 := Elkies28.K28Q014.datum258.translatedRoot
  t2 := Elkies28.K28Q014.datum259.translatedRoot
  exponent := Elkies28.K28Q014.datum257.exponent
  root0 := Elkies28.K28Q014.datum257.root
  root1 := Elkies28.K28Q014.datum258.root
  root2 := Elkies28.K28Q014.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23274, by decide⟩ ⟨23275, by decide⟩ ⟨23276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137544) = [(23274, 2), (23275, 2), (23276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum257 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum258 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum259 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum257 (mem116 Elkies28.K28Q014.datum257 hm0) ⟨23274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum258 (mem116 Elkies28.K28Q014.datum258 hm1) ⟨23275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum259 (mem116 Elkies28.K28Q014.datum259 hm2) ⟨23276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137544

namespace Row137545
local instance : Fact (Nat.Prime 265711) := ⟨Elkies28.K28Q014.datum261.prime⟩
noncomputable def split : SplitData 265711 where
  t0 := Elkies28.K28Q014.datum261.translatedRoot
  t1 := Elkies28.K28Q014.datum262.translatedRoot
  t2 := Elkies28.K28Q014.datum263.translatedRoot
  exponent := Elkies28.K28Q014.datum261.exponent
  root0 := Elkies28.K28Q014.datum261.root
  root1 := Elkies28.K28Q014.datum262.root
  root2 := Elkies28.K28Q014.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23278, by decide⟩ ⟨23279, by decide⟩ ⟨23280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137545) = [(23278, 2), (23279, 2), (23280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum261 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum262 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum263 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum261 (mem116 Elkies28.K28Q014.datum261 hm0) ⟨23278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum262 (mem116 Elkies28.K28Q014.datum262 hm1) ⟨23279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum263 (mem116 Elkies28.K28Q014.datum263 hm2) ⟨23280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137545

namespace Row137546
local instance : Fact (Nat.Prime 265717) := ⟨Elkies28.K28Q014.datum264.prime⟩
noncomputable def split : SplitData 265717 where
  t0 := Elkies28.K28Q014.datum264.translatedRoot
  t1 := Elkies28.K28Q014.datum265.translatedRoot
  t2 := Elkies28.K28Q014.datum266.translatedRoot
  exponent := Elkies28.K28Q014.datum264.exponent
  root0 := Elkies28.K28Q014.datum264.root
  root1 := Elkies28.K28Q014.datum265.root
  root2 := Elkies28.K28Q014.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23281, by decide⟩ ⟨23282, by decide⟩ ⟨23283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137546) = [(23281, 2), (23282, 2), (23283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum264 (mem116 Elkies28.K28Q014.datum264 hm0) ⟨23281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum265 (mem116 Elkies28.K28Q014.datum265 hm1) ⟨23282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum266 (mem116 Elkies28.K28Q014.datum266 hm2) ⟨23283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137546

namespace Row137547
local instance : Fact (Nat.Prime 265739) := ⟨Elkies28.K28Q014.datum268.prime⟩
noncomputable def split : SplitData 265739 where
  t0 := Elkies28.K28Q014.datum268.translatedRoot
  t1 := Elkies28.K28Q014.datum269.translatedRoot
  t2 := Elkies28.K28Q014.datum270.translatedRoot
  exponent := Elkies28.K28Q014.datum268.exponent
  root0 := Elkies28.K28Q014.datum268.root
  root1 := Elkies28.K28Q014.datum269.root
  root2 := Elkies28.K28Q014.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨23285, by decide⟩ ⟨23286, by decide⟩ ⟨23287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137547) = [(23285, 2), (23286, 2), (23287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ Elkies28.K28C116.rawData := by simp [Elkies28.K28C116.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q014.datum268 (mem116 Elkies28.K28Q014.datum268 hm0) ⟨23285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum269 (mem116 Elkies28.K28Q014.datum269 hm1) ⟨23286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q014.datum270 (mem116 Elkies28.K28Q014.datum270 hm2) ⟨23287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137547

def part000 : List (Fin 149155) := [rowFin 137448, rowFin 137449, rowFin 137450, rowFin 137451, rowFin 137452, rowFin 137453, rowFin 137454, rowFin 137455, rowFin 137456, rowFin 137457]

def part001 : List (Fin 149155) := [rowFin 137458, rowFin 137459, rowFin 137460, rowFin 137461, rowFin 137462, rowFin 137463, rowFin 137464, rowFin 137465, rowFin 137466, rowFin 137467]

def part002 : List (Fin 149155) := [rowFin 137468, rowFin 137469, rowFin 137470, rowFin 137471, rowFin 137472, rowFin 137473, rowFin 137474, rowFin 137475, rowFin 137476, rowFin 137477]

def part003 : List (Fin 149155) := [rowFin 137478, rowFin 137479, rowFin 137480, rowFin 137481, rowFin 137482, rowFin 137483, rowFin 137484, rowFin 137485, rowFin 137486, rowFin 137487]

def part004 : List (Fin 149155) := [rowFin 137488, rowFin 137489, rowFin 137490, rowFin 137491, rowFin 137492, rowFin 137493, rowFin 137494, rowFin 137495, rowFin 137496, rowFin 137497]

def part005 : List (Fin 149155) := [rowFin 137498, rowFin 137499, rowFin 137500, rowFin 137501, rowFin 137502, rowFin 137503, rowFin 137504, rowFin 137505, rowFin 137506, rowFin 137507]

def part006 : List (Fin 149155) := [rowFin 137508, rowFin 137509, rowFin 137510, rowFin 137511, rowFin 137512, rowFin 137513, rowFin 137514, rowFin 137515, rowFin 137516, rowFin 137517]

def part007 : List (Fin 149155) := [rowFin 137518, rowFin 137519, rowFin 137520, rowFin 137521, rowFin 137522, rowFin 137523, rowFin 137524, rowFin 137525, rowFin 137526, rowFin 137527]

def part008 : List (Fin 149155) := [rowFin 137528, rowFin 137529, rowFin 137530, rowFin 137531, rowFin 137532, rowFin 137533, rowFin 137534, rowFin 137535, rowFin 137536, rowFin 137537]

def part009 : List (Fin 149155) := [rowFin 137538, rowFin 137539, rowFin 137540, rowFin 137541, rowFin 137542, rowFin 137543, rowFin 137544, rowFin 137545, rowFin 137546, rowFin 137547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137448.done (And.intro Row137449.done (And.intro Row137450.done (And.intro Row137451.done (And.intro Row137452.done (And.intro Row137453.done (And.intro Row137454.done (And.intro Row137455.done (And.intro Row137456.done (Row137457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137458.done (And.intro Row137459.done (And.intro Row137460.done (And.intro Row137461.done (And.intro Row137462.done (And.intro Row137463.done (And.intro Row137464.done (And.intro Row137465.done (And.intro Row137466.done (Row137467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137468.done (And.intro Row137469.done (And.intro Row137470.done (And.intro Row137471.done (And.intro Row137472.done (And.intro Row137473.done (And.intro Row137474.done (And.intro Row137475.done (And.intro Row137476.done (Row137477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137478.done (And.intro Row137479.done (And.intro Row137480.done (And.intro Row137481.done (And.intro Row137482.done (And.intro Row137483.done (And.intro Row137484.done (And.intro Row137485.done (And.intro Row137486.done (Row137487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137488.done (And.intro Row137489.done (And.intro Row137490.done (And.intro Row137491.done (And.intro Row137492.done (And.intro Row137493.done (And.intro Row137494.done (And.intro Row137495.done (And.intro Row137496.done (Row137497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137498.done (And.intro Row137499.done (And.intro Row137500.done (And.intro Row137501.done (And.intro Row137502.done (And.intro Row137503.done (And.intro Row137504.done (And.intro Row137505.done (And.intro Row137506.done (Row137507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137508.done (And.intro Row137509.done (And.intro Row137510.done (And.intro Row137511.done (And.intro Row137512.done (And.intro Row137513.done (And.intro Row137514.done (And.intro Row137515.done (And.intro Row137516.done (Row137517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137518.done (And.intro Row137519.done (And.intro Row137520.done (And.intro Row137521.done (And.intro Row137522.done (And.intro Row137523.done (And.intro Row137524.done (And.intro Row137525.done (And.intro Row137526.done (Row137527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137528.done (And.intro Row137529.done (And.intro Row137530.done (And.intro Row137531.done (And.intro Row137532.done (And.intro Row137533.done (And.intro Row137534.done (And.intro Row137535.done (And.intro Row137536.done (Row137537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137538.done (And.intro Row137539.done (And.intro Row137540.done (And.intro Row137541.done (And.intro Row137542.done (And.intro Row137543.done (And.intro Row137544.done (And.intro Row137545.done (And.intro Row137546.done (Row137547.done)))))))))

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
end Elkies28.ScalarShards.G039
