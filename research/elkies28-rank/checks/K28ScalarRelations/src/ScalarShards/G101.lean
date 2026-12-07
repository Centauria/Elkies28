import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z012
import roots.K28Z013

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G101
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem300 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C300.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem301 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C301.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem302 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C302.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem303 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C303.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

namespace Row143648
local instance : Fact (Nat.Prime 751351) := ⟨Elkies28.K28Z012.datum683.prime⟩
noncomputable def split : SplitData 751351 where
  t0 := Elkies28.K28Z012.datum683.translatedRoot
  t1 := Elkies28.K28Z012.datum684.translatedRoot
  t2 := Elkies28.K28Z012.datum685.translatedRoot
  exponent := Elkies28.K28Z012.datum683.exponent
  root0 := Elkies28.K28Z012.datum683.root
  root1 := Elkies28.K28Z012.datum684.root
  root2 := Elkies28.K28Z012.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60100, by decide⟩ ⟨60101, by decide⟩ ⟨60102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143648) = [(60100, 2), (60101, 2), (60102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum683 (mem300 Elkies28.K28Z012.datum683 hm0) ⟨60100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum684 (mem300 Elkies28.K28Z012.datum684 hm1) ⟨60101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum685 (mem300 Elkies28.K28Z012.datum685 hm2) ⟨60102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143648

namespace Row143649
local instance : Fact (Nat.Prime 751357) := ⟨Elkies28.K28Z012.datum686.prime⟩
noncomputable def split : SplitData 751357 where
  t0 := Elkies28.K28Z012.datum686.translatedRoot
  t1 := Elkies28.K28Z012.datum687.translatedRoot
  t2 := Elkies28.K28Z012.datum688.translatedRoot
  exponent := Elkies28.K28Z012.datum686.exponent
  root0 := Elkies28.K28Z012.datum686.root
  root1 := Elkies28.K28Z012.datum687.root
  root2 := Elkies28.K28Z012.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60103, by decide⟩ ⟨60104, by decide⟩ ⟨60105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143649) = [(60103, 2), (60104, 2), (60105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum686 (mem300 Elkies28.K28Z012.datum686 hm0) ⟨60103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum687 (mem300 Elkies28.K28Z012.datum687 hm1) ⟨60104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum688 (mem300 Elkies28.K28Z012.datum688 hm2) ⟨60105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143649

namespace Row143650
local instance : Fact (Nat.Prime 751379) := ⟨Elkies28.K28Z012.datum689.prime⟩
noncomputable def split : SplitData 751379 where
  t0 := Elkies28.K28Z012.datum689.translatedRoot
  t1 := Elkies28.K28Z012.datum690.translatedRoot
  t2 := Elkies28.K28Z012.datum691.translatedRoot
  exponent := Elkies28.K28Z012.datum689.exponent
  root0 := Elkies28.K28Z012.datum689.root
  root1 := Elkies28.K28Z012.datum690.root
  root2 := Elkies28.K28Z012.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60106, by decide⟩ ⟨60107, by decide⟩ ⟨60108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143650) = [(60106, 2), (60107, 2), (60108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum689 (mem300 Elkies28.K28Z012.datum689 hm0) ⟨60106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum690 (mem300 Elkies28.K28Z012.datum690 hm1) ⟨60107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum691 (mem300 Elkies28.K28Z012.datum691 hm2) ⟨60108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143650

namespace Row143651
local instance : Fact (Nat.Prime 751411) := ⟨Elkies28.K28Z012.datum692.prime⟩
noncomputable def split : SplitData 751411 where
  t0 := Elkies28.K28Z012.datum692.translatedRoot
  t1 := Elkies28.K28Z012.datum693.translatedRoot
  t2 := Elkies28.K28Z012.datum694.translatedRoot
  exponent := Elkies28.K28Z012.datum692.exponent
  root0 := Elkies28.K28Z012.datum692.root
  root1 := Elkies28.K28Z012.datum693.root
  root2 := Elkies28.K28Z012.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60109, by decide⟩ ⟨60110, by decide⟩ ⟨60111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143651) = [(60109, 2), (60110, 2), (60111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum692 (mem300 Elkies28.K28Z012.datum692 hm0) ⟨60109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum693 (mem300 Elkies28.K28Z012.datum693 hm1) ⟨60110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum694 (mem300 Elkies28.K28Z012.datum694 hm2) ⟨60111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143651

namespace Row143652
local instance : Fact (Nat.Prime 751579) := ⟨Elkies28.K28Z012.datum701.prime⟩
noncomputable def split : SplitData 751579 where
  t0 := Elkies28.K28Z012.datum701.translatedRoot
  t1 := Elkies28.K28Z012.datum702.translatedRoot
  t2 := Elkies28.K28Z012.datum703.translatedRoot
  exponent := Elkies28.K28Z012.datum701.exponent
  root0 := Elkies28.K28Z012.datum701.root
  root1 := Elkies28.K28Z012.datum702.root
  root2 := Elkies28.K28Z012.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60118, by decide⟩ ⟨60119, by decide⟩ ⟨60120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143652) = [(60118, 2), (60119, 2), (60120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum701 (mem300 Elkies28.K28Z012.datum701 hm0) ⟨60118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum702 (mem300 Elkies28.K28Z012.datum702 hm1) ⟨60119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum703 (mem300 Elkies28.K28Z012.datum703 hm2) ⟨60120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143652

namespace Row143653
local instance : Fact (Nat.Prime 751739) := ⟨Elkies28.K28Z012.datum713.prime⟩
noncomputable def split : SplitData 751739 where
  t0 := Elkies28.K28Z012.datum713.translatedRoot
  t1 := Elkies28.K28Z012.datum714.translatedRoot
  t2 := Elkies28.K28Z012.datum715.translatedRoot
  exponent := Elkies28.K28Z012.datum713.exponent
  root0 := Elkies28.K28Z012.datum713.root
  root1 := Elkies28.K28Z012.datum714.root
  root2 := Elkies28.K28Z012.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60130, by decide⟩ ⟨60131, by decide⟩ ⟨60132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143653) = [(60130, 2), (60131, 2), (60132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum713 (mem300 Elkies28.K28Z012.datum713 hm0) ⟨60130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum714 (mem300 Elkies28.K28Z012.datum714 hm1) ⟨60131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum715 (mem300 Elkies28.K28Z012.datum715 hm2) ⟨60132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143653

namespace Row143654
local instance : Fact (Nat.Prime 751747) := ⟨Elkies28.K28Z012.datum716.prime⟩
noncomputable def split : SplitData 751747 where
  t0 := Elkies28.K28Z012.datum716.translatedRoot
  t1 := Elkies28.K28Z012.datum717.translatedRoot
  t2 := Elkies28.K28Z012.datum718.translatedRoot
  exponent := Elkies28.K28Z012.datum716.exponent
  root0 := Elkies28.K28Z012.datum716.root
  root1 := Elkies28.K28Z012.datum717.root
  root2 := Elkies28.K28Z012.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60133, by decide⟩ ⟨60134, by decide⟩ ⟨60135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143654) = [(60133, 2), (60134, 2), (60135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum716 (mem300 Elkies28.K28Z012.datum716 hm0) ⟨60133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum717 (mem300 Elkies28.K28Z012.datum717 hm1) ⟨60134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum718 (mem300 Elkies28.K28Z012.datum718 hm2) ⟨60135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143654

namespace Row143655
local instance : Fact (Nat.Prime 751879) := ⟨Elkies28.K28Z012.datum725.prime⟩
noncomputable def split : SplitData 751879 where
  t0 := Elkies28.K28Z012.datum725.translatedRoot
  t1 := Elkies28.K28Z012.datum726.translatedRoot
  t2 := Elkies28.K28Z012.datum727.translatedRoot
  exponent := Elkies28.K28Z012.datum725.exponent
  root0 := Elkies28.K28Z012.datum725.root
  root1 := Elkies28.K28Z012.datum726.root
  root2 := Elkies28.K28Z012.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60142, by decide⟩ ⟨60143, by decide⟩ ⟨60144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143655) = [(60142, 2), (60143, 2), (60144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum725 (mem300 Elkies28.K28Z012.datum725 hm0) ⟨60142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum726 (mem300 Elkies28.K28Z012.datum726 hm1) ⟨60143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum727 (mem300 Elkies28.K28Z012.datum727 hm2) ⟨60144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143655

namespace Row143656
local instance : Fact (Nat.Prime 751987) := ⟨Elkies28.K28Z012.datum733.prime⟩
noncomputable def split : SplitData 751987 where
  t0 := Elkies28.K28Z012.datum733.translatedRoot
  t1 := Elkies28.K28Z012.datum734.translatedRoot
  t2 := Elkies28.K28Z012.datum735.translatedRoot
  exponent := Elkies28.K28Z012.datum733.exponent
  root0 := Elkies28.K28Z012.datum733.root
  root1 := Elkies28.K28Z012.datum734.root
  root2 := Elkies28.K28Z012.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60150, by decide⟩ ⟨60151, by decide⟩ ⟨60152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143656) = [(60150, 2), (60151, 2), (60152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum733 (mem300 Elkies28.K28Z012.datum733 hm0) ⟨60150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum734 (mem300 Elkies28.K28Z012.datum734 hm1) ⟨60151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum735 (mem300 Elkies28.K28Z012.datum735 hm2) ⟨60152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143656

namespace Row143657
local instance : Fact (Nat.Prime 752203) := ⟨Elkies28.K28Z012.datum746.prime⟩
noncomputable def split : SplitData 752203 where
  t0 := Elkies28.K28Z012.datum746.translatedRoot
  t1 := Elkies28.K28Z012.datum747.translatedRoot
  t2 := Elkies28.K28Z012.datum748.translatedRoot
  exponent := Elkies28.K28Z012.datum746.exponent
  root0 := Elkies28.K28Z012.datum746.root
  root1 := Elkies28.K28Z012.datum747.root
  root2 := Elkies28.K28Z012.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60163, by decide⟩ ⟨60164, by decide⟩ ⟨60165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143657) = [(60163, 2), (60164, 2), (60165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum746 (mem300 Elkies28.K28Z012.datum746 hm0) ⟨60163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum747 (mem300 Elkies28.K28Z012.datum747 hm1) ⟨60164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum748 (mem300 Elkies28.K28Z012.datum748 hm2) ⟨60165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143657

namespace Row143658
local instance : Fact (Nat.Prime 752459) := ⟨Elkies28.K28Z012.datum756.prime⟩
noncomputable def split : SplitData 752459 where
  t0 := Elkies28.K28Z012.datum756.translatedRoot
  t1 := Elkies28.K28Z012.datum757.translatedRoot
  t2 := Elkies28.K28Z012.datum758.translatedRoot
  exponent := Elkies28.K28Z012.datum756.exponent
  root0 := Elkies28.K28Z012.datum756.root
  root1 := Elkies28.K28Z012.datum757.root
  root2 := Elkies28.K28Z012.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60173, by decide⟩ ⟨60174, by decide⟩ ⟨60175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143658) = [(60173, 2), (60174, 2), (60175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum756 (mem300 Elkies28.K28Z012.datum756 hm0) ⟨60173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum757 (mem300 Elkies28.K28Z012.datum757 hm1) ⟨60174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum758 (mem300 Elkies28.K28Z012.datum758 hm2) ⟨60175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143658

namespace Row143659
local instance : Fact (Nat.Prime 752639) := ⟨Elkies28.K28Z012.datum767.prime⟩
noncomputable def split : SplitData 752639 where
  t0 := Elkies28.K28Z012.datum767.translatedRoot
  t1 := Elkies28.K28Z012.datum768.translatedRoot
  t2 := Elkies28.K28Z012.datum769.translatedRoot
  exponent := Elkies28.K28Z012.datum767.exponent
  root0 := Elkies28.K28Z012.datum767.root
  root1 := Elkies28.K28Z012.datum768.root
  root2 := Elkies28.K28Z012.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60184, by decide⟩ ⟨60185, by decide⟩ ⟨60186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143659) = [(60184, 2), (60185, 2), (60186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum767 (mem300 Elkies28.K28Z012.datum767 hm0) ⟨60184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum768 (mem300 Elkies28.K28Z012.datum768 hm1) ⟨60185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum769 (mem300 Elkies28.K28Z012.datum769 hm2) ⟨60186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143659

namespace Row143660
local instance : Fact (Nat.Prime 752651) := ⟨Elkies28.K28Z012.datum770.prime⟩
noncomputable def split : SplitData 752651 where
  t0 := Elkies28.K28Z012.datum770.translatedRoot
  t1 := Elkies28.K28Z012.datum771.translatedRoot
  t2 := Elkies28.K28Z012.datum772.translatedRoot
  exponent := Elkies28.K28Z012.datum770.exponent
  root0 := Elkies28.K28Z012.datum770.root
  root1 := Elkies28.K28Z012.datum771.root
  root2 := Elkies28.K28Z012.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60187, by decide⟩ ⟨60188, by decide⟩ ⟨60189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143660) = [(60187, 2), (60188, 2), (60189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum770 (mem300 Elkies28.K28Z012.datum770 hm0) ⟨60187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum771 (mem300 Elkies28.K28Z012.datum771 hm1) ⟨60188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum772 (mem300 Elkies28.K28Z012.datum772 hm2) ⟨60189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143660

namespace Row143661
local instance : Fact (Nat.Prime 752701) := ⟨Elkies28.K28Z012.datum775.prime⟩
noncomputable def split : SplitData 752701 where
  t0 := Elkies28.K28Z012.datum775.translatedRoot
  t1 := Elkies28.K28Z012.datum776.translatedRoot
  t2 := Elkies28.K28Z012.datum777.translatedRoot
  exponent := Elkies28.K28Z012.datum775.exponent
  root0 := Elkies28.K28Z012.datum775.root
  root1 := Elkies28.K28Z012.datum776.root
  root2 := Elkies28.K28Z012.datum777.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60192, by decide⟩ ⟨60193, by decide⟩ ⟨60194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143661) = [(60192, 2), (60193, 2), (60194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum775 (mem300 Elkies28.K28Z012.datum775 hm0) ⟨60192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum776 (mem300 Elkies28.K28Z012.datum776 hm1) ⟨60193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum777 (mem300 Elkies28.K28Z012.datum777 hm2) ⟨60194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143661

namespace Row143662
local instance : Fact (Nat.Prime 752707) := ⟨Elkies28.K28Z012.datum778.prime⟩
noncomputable def split : SplitData 752707 where
  t0 := Elkies28.K28Z012.datum778.translatedRoot
  t1 := Elkies28.K28Z012.datum779.translatedRoot
  t2 := Elkies28.K28Z012.datum780.translatedRoot
  exponent := Elkies28.K28Z012.datum778.exponent
  root0 := Elkies28.K28Z012.datum778.root
  root1 := Elkies28.K28Z012.datum779.root
  root2 := Elkies28.K28Z012.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60195, by decide⟩ ⟨60196, by decide⟩ ⟨60197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143662) = [(60195, 2), (60196, 2), (60197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum778 (mem300 Elkies28.K28Z012.datum778 hm0) ⟨60195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum779 (mem300 Elkies28.K28Z012.datum779 hm1) ⟨60196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum780 (mem300 Elkies28.K28Z012.datum780 hm2) ⟨60197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143662

namespace Row143663
local instance : Fact (Nat.Prime 752809) := ⟨Elkies28.K28Z012.datum784.prime⟩
noncomputable def split : SplitData 752809 where
  t0 := Elkies28.K28Z012.datum784.translatedRoot
  t1 := Elkies28.K28Z012.datum785.translatedRoot
  t2 := Elkies28.K28Z012.datum786.translatedRoot
  exponent := Elkies28.K28Z012.datum784.exponent
  root0 := Elkies28.K28Z012.datum784.root
  root1 := Elkies28.K28Z012.datum785.root
  root2 := Elkies28.K28Z012.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60201, by decide⟩ ⟨60202, by decide⟩ ⟨60203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143663) = [(60201, 2), (60202, 2), (60203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum784 (mem301 Elkies28.K28Z012.datum784 hm0) ⟨60201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum785 (mem301 Elkies28.K28Z012.datum785 hm1) ⟨60202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum786 (mem301 Elkies28.K28Z012.datum786 hm2) ⟨60203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143663

namespace Row143664
local instance : Fact (Nat.Prime 752821) := ⟨Elkies28.K28Z012.datum788.prime⟩
noncomputable def split : SplitData 752821 where
  t0 := Elkies28.K28Z012.datum788.translatedRoot
  t1 := Elkies28.K28Z012.datum789.translatedRoot
  t2 := Elkies28.K28Z012.datum790.translatedRoot
  exponent := Elkies28.K28Z012.datum788.exponent
  root0 := Elkies28.K28Z012.datum788.root
  root1 := Elkies28.K28Z012.datum789.root
  root2 := Elkies28.K28Z012.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60205, by decide⟩ ⟨60206, by decide⟩ ⟨60207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143664) = [(60205, 2), (60206, 2), (60207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum788 (mem301 Elkies28.K28Z012.datum788 hm0) ⟨60205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum789 (mem301 Elkies28.K28Z012.datum789 hm1) ⟨60206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum790 (mem301 Elkies28.K28Z012.datum790 hm2) ⟨60207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143664

namespace Row143665
local instance : Fact (Nat.Prime 752977) := ⟨Elkies28.K28Z012.datum797.prime⟩
noncomputable def split : SplitData 752977 where
  t0 := Elkies28.K28Z012.datum797.translatedRoot
  t1 := Elkies28.K28Z012.datum798.translatedRoot
  t2 := Elkies28.K28Z012.datum799.translatedRoot
  exponent := Elkies28.K28Z012.datum797.exponent
  root0 := Elkies28.K28Z012.datum797.root
  root1 := Elkies28.K28Z012.datum798.root
  root2 := Elkies28.K28Z012.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60214, by decide⟩ ⟨60215, by decide⟩ ⟨60216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143665) = [(60214, 2), (60215, 2), (60216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum797 (mem301 Elkies28.K28Z012.datum797 hm0) ⟨60214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum798 (mem301 Elkies28.K28Z012.datum798 hm1) ⟨60215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum799 (mem301 Elkies28.K28Z012.datum799 hm2) ⟨60216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143665

namespace Row143666
local instance : Fact (Nat.Prime 753161) := ⟨Elkies28.K28Z012.datum810.prime⟩
noncomputable def split : SplitData 753161 where
  t0 := Elkies28.K28Z012.datum810.translatedRoot
  t1 := Elkies28.K28Z012.datum811.translatedRoot
  t2 := Elkies28.K28Z012.datum812.translatedRoot
  exponent := Elkies28.K28Z012.datum810.exponent
  root0 := Elkies28.K28Z012.datum810.root
  root1 := Elkies28.K28Z012.datum811.root
  root2 := Elkies28.K28Z012.datum812.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60227, by decide⟩ ⟨60228, by decide⟩ ⟨60229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143666) = [(60227, 2), (60228, 2), (60229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum810 (mem301 Elkies28.K28Z012.datum810 hm0) ⟨60227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum811 (mem301 Elkies28.K28Z012.datum811 hm1) ⟨60228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum812 (mem301 Elkies28.K28Z012.datum812 hm2) ⟨60229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143666

namespace Row143667
local instance : Fact (Nat.Prime 753257) := ⟨Elkies28.K28Z012.datum815.prime⟩
noncomputable def split : SplitData 753257 where
  t0 := Elkies28.K28Z012.datum815.translatedRoot
  t1 := Elkies28.K28Z012.datum816.translatedRoot
  t2 := Elkies28.K28Z012.datum817.translatedRoot
  exponent := Elkies28.K28Z012.datum815.exponent
  root0 := Elkies28.K28Z012.datum815.root
  root1 := Elkies28.K28Z012.datum816.root
  root2 := Elkies28.K28Z012.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60232, by decide⟩ ⟨60233, by decide⟩ ⟨60234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143667) = [(60232, 2), (60233, 2), (60234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum815 (mem301 Elkies28.K28Z012.datum815 hm0) ⟨60232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum816 (mem301 Elkies28.K28Z012.datum816 hm1) ⟨60233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum817 (mem301 Elkies28.K28Z012.datum817 hm2) ⟨60234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143667

namespace Row143668
local instance : Fact (Nat.Prime 753353) := ⟨Elkies28.K28Z012.datum820.prime⟩
noncomputable def split : SplitData 753353 where
  t0 := Elkies28.K28Z012.datum820.translatedRoot
  t1 := Elkies28.K28Z012.datum821.translatedRoot
  t2 := Elkies28.K28Z012.datum822.translatedRoot
  exponent := Elkies28.K28Z012.datum820.exponent
  root0 := Elkies28.K28Z012.datum820.root
  root1 := Elkies28.K28Z012.datum821.root
  root2 := Elkies28.K28Z012.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60237, by decide⟩ ⟨60238, by decide⟩ ⟨60239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143668) = [(60237, 2), (60238, 2), (60239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum820 (mem301 Elkies28.K28Z012.datum820 hm0) ⟨60237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum821 (mem301 Elkies28.K28Z012.datum821 hm1) ⟨60238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum822 (mem301 Elkies28.K28Z012.datum822 hm2) ⟨60239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143668

namespace Row143669
local instance : Fact (Nat.Prime 753367) := ⟨Elkies28.K28Z012.datum823.prime⟩
noncomputable def split : SplitData 753367 where
  t0 := Elkies28.K28Z012.datum823.translatedRoot
  t1 := Elkies28.K28Z012.datum824.translatedRoot
  t2 := Elkies28.K28Z012.datum825.translatedRoot
  exponent := Elkies28.K28Z012.datum823.exponent
  root0 := Elkies28.K28Z012.datum823.root
  root1 := Elkies28.K28Z012.datum824.root
  root2 := Elkies28.K28Z012.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60240, by decide⟩ ⟨60241, by decide⟩ ⟨60242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143669) = [(60240, 2), (60241, 2), (60242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum823 (mem301 Elkies28.K28Z012.datum823 hm0) ⟨60240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum824 (mem301 Elkies28.K28Z012.datum824 hm1) ⟨60241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum825 (mem301 Elkies28.K28Z012.datum825 hm2) ⟨60242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143669

namespace Row143670
local instance : Fact (Nat.Prime 753437) := ⟨Elkies28.K28Z012.datum829.prime⟩
noncomputable def split : SplitData 753437 where
  t0 := Elkies28.K28Z012.datum829.translatedRoot
  t1 := Elkies28.K28Z012.datum830.translatedRoot
  t2 := Elkies28.K28Z012.datum831.translatedRoot
  exponent := Elkies28.K28Z012.datum829.exponent
  root0 := Elkies28.K28Z012.datum829.root
  root1 := Elkies28.K28Z012.datum830.root
  root2 := Elkies28.K28Z012.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60246, by decide⟩ ⟨60247, by decide⟩ ⟨60248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143670) = [(60246, 2), (60247, 2), (60248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum829 (mem301 Elkies28.K28Z012.datum829 hm0) ⟨60246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum830 (mem301 Elkies28.K28Z012.datum830 hm1) ⟨60247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum831 (mem301 Elkies28.K28Z012.datum831 hm2) ⟨60248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143670

namespace Row143671
local instance : Fact (Nat.Prime 753461) := ⟨Elkies28.K28Z012.datum832.prime⟩
noncomputable def split : SplitData 753461 where
  t0 := Elkies28.K28Z012.datum832.translatedRoot
  t1 := Elkies28.K28Z012.datum833.translatedRoot
  t2 := Elkies28.K28Z012.datum834.translatedRoot
  exponent := Elkies28.K28Z012.datum832.exponent
  root0 := Elkies28.K28Z012.datum832.root
  root1 := Elkies28.K28Z012.datum833.root
  root2 := Elkies28.K28Z012.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60249, by decide⟩ ⟨60250, by decide⟩ ⟨60251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143671) = [(60249, 2), (60250, 2), (60251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum832 (mem301 Elkies28.K28Z012.datum832 hm0) ⟨60249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum833 (mem301 Elkies28.K28Z012.datum833 hm1) ⟨60250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum834 (mem301 Elkies28.K28Z012.datum834 hm2) ⟨60251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143671

namespace Row143672
local instance : Fact (Nat.Prime 753497) := ⟨Elkies28.K28Z012.datum836.prime⟩
noncomputable def split : SplitData 753497 where
  t0 := Elkies28.K28Z012.datum836.translatedRoot
  t1 := Elkies28.K28Z012.datum837.translatedRoot
  t2 := Elkies28.K28Z012.datum838.translatedRoot
  exponent := Elkies28.K28Z012.datum836.exponent
  root0 := Elkies28.K28Z012.datum836.root
  root1 := Elkies28.K28Z012.datum837.root
  root2 := Elkies28.K28Z012.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60253, by decide⟩ ⟨60254, by decide⟩ ⟨60255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143672) = [(60253, 2), (60254, 2), (60255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum836 (mem301 Elkies28.K28Z012.datum836 hm0) ⟨60253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum837 (mem301 Elkies28.K28Z012.datum837 hm1) ⟨60254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum838 (mem301 Elkies28.K28Z012.datum838 hm2) ⟨60255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143672

namespace Row143673
local instance : Fact (Nat.Prime 753569) := ⟨Elkies28.K28Z012.datum841.prime⟩
noncomputable def split : SplitData 753569 where
  t0 := Elkies28.K28Z012.datum841.translatedRoot
  t1 := Elkies28.K28Z012.datum842.translatedRoot
  t2 := Elkies28.K28Z012.datum843.translatedRoot
  exponent := Elkies28.K28Z012.datum841.exponent
  root0 := Elkies28.K28Z012.datum841.root
  root1 := Elkies28.K28Z012.datum842.root
  root2 := Elkies28.K28Z012.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60258, by decide⟩ ⟨60259, by decide⟩ ⟨60260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143673) = [(60258, 2), (60259, 2), (60260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum841 (mem301 Elkies28.K28Z012.datum841 hm0) ⟨60258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum842 (mem301 Elkies28.K28Z012.datum842 hm1) ⟨60259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum843 (mem301 Elkies28.K28Z012.datum843 hm2) ⟨60260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143673

namespace Row143674
local instance : Fact (Nat.Prime 753617) := ⟨Elkies28.K28Z012.datum847.prime⟩
noncomputable def split : SplitData 753617 where
  t0 := Elkies28.K28Z012.datum847.translatedRoot
  t1 := Elkies28.K28Z012.datum848.translatedRoot
  t2 := Elkies28.K28Z012.datum849.translatedRoot
  exponent := Elkies28.K28Z012.datum847.exponent
  root0 := Elkies28.K28Z012.datum847.root
  root1 := Elkies28.K28Z012.datum848.root
  root2 := Elkies28.K28Z012.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60264, by decide⟩ ⟨60265, by decide⟩ ⟨60266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143674) = [(60264, 2), (60265, 2), (60266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum847 (mem301 Elkies28.K28Z012.datum847 hm0) ⟨60264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum848 (mem301 Elkies28.K28Z012.datum848 hm1) ⟨60265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum849 (mem301 Elkies28.K28Z012.datum849 hm2) ⟨60266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143674

namespace Row143675
local instance : Fact (Nat.Prime 753689) := ⟨Elkies28.K28Z012.datum853.prime⟩
noncomputable def split : SplitData 753689 where
  t0 := Elkies28.K28Z012.datum853.translatedRoot
  t1 := Elkies28.K28Z012.datum854.translatedRoot
  t2 := Elkies28.K28Z012.datum855.translatedRoot
  exponent := Elkies28.K28Z012.datum853.exponent
  root0 := Elkies28.K28Z012.datum853.root
  root1 := Elkies28.K28Z012.datum854.root
  root2 := Elkies28.K28Z012.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60270, by decide⟩ ⟨60271, by decide⟩ ⟨60272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143675) = [(60270, 2), (60271, 2), (60272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum853 (mem301 Elkies28.K28Z012.datum853 hm0) ⟨60270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum854 (mem301 Elkies28.K28Z012.datum854 hm1) ⟨60271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum855 (mem301 Elkies28.K28Z012.datum855 hm2) ⟨60272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143675

namespace Row143676
local instance : Fact (Nat.Prime 753707) := ⟨Elkies28.K28Z012.datum857.prime⟩
noncomputable def split : SplitData 753707 where
  t0 := Elkies28.K28Z012.datum857.translatedRoot
  t1 := Elkies28.K28Z012.datum858.translatedRoot
  t2 := Elkies28.K28Z012.datum859.translatedRoot
  exponent := Elkies28.K28Z012.datum857.exponent
  root0 := Elkies28.K28Z012.datum857.root
  root1 := Elkies28.K28Z012.datum858.root
  root2 := Elkies28.K28Z012.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60274, by decide⟩ ⟨60275, by decide⟩ ⟨60276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143676) = [(60274, 2), (60275, 2), (60276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum857 (mem301 Elkies28.K28Z012.datum857 hm0) ⟨60274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum858 (mem301 Elkies28.K28Z012.datum858 hm1) ⟨60275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum859 (mem301 Elkies28.K28Z012.datum859 hm2) ⟨60276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143676

namespace Row143677
local instance : Fact (Nat.Prime 753719) := ⟨Elkies28.K28Z012.datum860.prime⟩
noncomputable def split : SplitData 753719 where
  t0 := Elkies28.K28Z012.datum860.translatedRoot
  t1 := Elkies28.K28Z012.datum861.translatedRoot
  t2 := Elkies28.K28Z012.datum862.translatedRoot
  exponent := Elkies28.K28Z012.datum860.exponent
  root0 := Elkies28.K28Z012.datum860.root
  root1 := Elkies28.K28Z012.datum861.root
  root2 := Elkies28.K28Z012.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60277, by decide⟩ ⟨60278, by decide⟩ ⟨60279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143677) = [(60277, 2), (60278, 2), (60279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum860 (mem301 Elkies28.K28Z012.datum860 hm0) ⟨60277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum861 (mem301 Elkies28.K28Z012.datum861 hm1) ⟨60278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum862 (mem301 Elkies28.K28Z012.datum862 hm2) ⟨60279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143677

namespace Row143678
local instance : Fact (Nat.Prime 753751) := ⟨Elkies28.K28Z012.datum865.prime⟩
noncomputable def split : SplitData 753751 where
  t0 := Elkies28.K28Z012.datum865.translatedRoot
  t1 := Elkies28.K28Z012.datum866.translatedRoot
  t2 := Elkies28.K28Z012.datum867.translatedRoot
  exponent := Elkies28.K28Z012.datum865.exponent
  root0 := Elkies28.K28Z012.datum865.root
  root1 := Elkies28.K28Z012.datum866.root
  root2 := Elkies28.K28Z012.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60282, by decide⟩ ⟨60283, by decide⟩ ⟨60284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143678) = [(60282, 2), (60283, 2), (60284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum865 (mem301 Elkies28.K28Z012.datum865 hm0) ⟨60282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum866 (mem301 Elkies28.K28Z012.datum866 hm1) ⟨60283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum867 (mem301 Elkies28.K28Z012.datum867 hm2) ⟨60284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143678

namespace Row143679
local instance : Fact (Nat.Prime 753803) := ⟨Elkies28.K28Z012.datum869.prime⟩
noncomputable def split : SplitData 753803 where
  t0 := Elkies28.K28Z012.datum869.translatedRoot
  t1 := Elkies28.K28Z012.datum870.translatedRoot
  t2 := Elkies28.K28Z012.datum871.translatedRoot
  exponent := Elkies28.K28Z012.datum869.exponent
  root0 := Elkies28.K28Z012.datum869.root
  root1 := Elkies28.K28Z012.datum870.root
  root2 := Elkies28.K28Z012.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60286, by decide⟩ ⟨60287, by decide⟩ ⟨60288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143679) = [(60286, 2), (60287, 2), (60288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum869 (mem301 Elkies28.K28Z012.datum869 hm0) ⟨60286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum870 (mem301 Elkies28.K28Z012.datum870 hm1) ⟨60287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum871 (mem301 Elkies28.K28Z012.datum871 hm2) ⟨60288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143679

namespace Row143680
local instance : Fact (Nat.Prime 753941) := ⟨Elkies28.K28Z012.datum878.prime⟩
noncomputable def split : SplitData 753941 where
  t0 := Elkies28.K28Z012.datum878.translatedRoot
  t1 := Elkies28.K28Z012.datum879.translatedRoot
  t2 := Elkies28.K28Z012.datum880.translatedRoot
  exponent := Elkies28.K28Z012.datum878.exponent
  root0 := Elkies28.K28Z012.datum878.root
  root1 := Elkies28.K28Z012.datum879.root
  root2 := Elkies28.K28Z012.datum880.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60295, by decide⟩ ⟨60296, by decide⟩ ⟨60297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143680) = [(60295, 2), (60296, 2), (60297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum878 (mem301 Elkies28.K28Z012.datum878 hm0) ⟨60295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum879 (mem301 Elkies28.K28Z012.datum879 hm1) ⟨60296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum880 (mem301 Elkies28.K28Z012.datum880 hm2) ⟨60297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143680

namespace Row143681
local instance : Fact (Nat.Prime 753959) := ⟨Elkies28.K28Z012.datum882.prime⟩
noncomputable def split : SplitData 753959 where
  t0 := Elkies28.K28Z012.datum882.translatedRoot
  t1 := Elkies28.K28Z012.datum883.translatedRoot
  t2 := Elkies28.K28Z012.datum884.translatedRoot
  exponent := Elkies28.K28Z012.datum882.exponent
  root0 := Elkies28.K28Z012.datum882.root
  root1 := Elkies28.K28Z012.datum883.root
  root2 := Elkies28.K28Z012.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60299, by decide⟩ ⟨60300, by decide⟩ ⟨60301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143681) = [(60299, 2), (60300, 2), (60301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum882 (mem301 Elkies28.K28Z012.datum882 hm0) ⟨60299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum883 (mem301 Elkies28.K28Z012.datum883 hm1) ⟨60300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum884 (mem301 Elkies28.K28Z012.datum884 hm2) ⟨60301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143681

namespace Row143682
local instance : Fact (Nat.Prime 754073) := ⟨Elkies28.K28Z012.datum887.prime⟩
noncomputable def split : SplitData 754073 where
  t0 := Elkies28.K28Z012.datum887.translatedRoot
  t1 := Elkies28.K28Z012.datum888.translatedRoot
  t2 := Elkies28.K28Z012.datum889.translatedRoot
  exponent := Elkies28.K28Z012.datum887.exponent
  root0 := Elkies28.K28Z012.datum887.root
  root1 := Elkies28.K28Z012.datum888.root
  root2 := Elkies28.K28Z012.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60304, by decide⟩ ⟨60305, by decide⟩ ⟨60306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143682) = [(60304, 2), (60305, 2), (60306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum887 (mem301 Elkies28.K28Z012.datum887 hm0) ⟨60304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum888 (mem301 Elkies28.K28Z012.datum888 hm1) ⟨60305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum889 (mem301 Elkies28.K28Z012.datum889 hm2) ⟨60306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143682

namespace Row143683
local instance : Fact (Nat.Prime 754111) := ⟨Elkies28.K28Z012.datum893.prime⟩
noncomputable def split : SplitData 754111 where
  t0 := Elkies28.K28Z012.datum893.translatedRoot
  t1 := Elkies28.K28Z012.datum894.translatedRoot
  t2 := Elkies28.K28Z012.datum895.translatedRoot
  exponent := Elkies28.K28Z012.datum893.exponent
  root0 := Elkies28.K28Z012.datum893.root
  root1 := Elkies28.K28Z012.datum894.root
  root2 := Elkies28.K28Z012.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60310, by decide⟩ ⟨60311, by decide⟩ ⟨60312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143683) = [(60310, 2), (60311, 2), (60312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum893 (mem301 Elkies28.K28Z012.datum893 hm0) ⟨60310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum894 (mem301 Elkies28.K28Z012.datum894 hm1) ⟨60311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum895 (mem301 Elkies28.K28Z012.datum895 hm2) ⟨60312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143683

namespace Row143684
local instance : Fact (Nat.Prime 754289) := ⟨Elkies28.K28Z012.datum904.prime⟩
noncomputable def split : SplitData 754289 where
  t0 := Elkies28.K28Z012.datum904.translatedRoot
  t1 := Elkies28.K28Z012.datum905.translatedRoot
  t2 := Elkies28.K28Z012.datum906.translatedRoot
  exponent := Elkies28.K28Z012.datum904.exponent
  root0 := Elkies28.K28Z012.datum904.root
  root1 := Elkies28.K28Z012.datum905.root
  root2 := Elkies28.K28Z012.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60321, by decide⟩ ⟨60322, by decide⟩ ⟨60323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143684) = [(60321, 2), (60322, 2), (60323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum904 (mem301 Elkies28.K28Z012.datum904 hm0) ⟨60321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum905 (mem301 Elkies28.K28Z012.datum905 hm1) ⟨60322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum906 (mem301 Elkies28.K28Z012.datum906 hm2) ⟨60323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143684

namespace Row143685
local instance : Fact (Nat.Prime 754399) := ⟨Elkies28.K28Z012.datum915.prime⟩
noncomputable def split : SplitData 754399 where
  t0 := Elkies28.K28Z012.datum915.translatedRoot
  t1 := Elkies28.K28Z012.datum916.translatedRoot
  t2 := Elkies28.K28Z012.datum917.translatedRoot
  exponent := Elkies28.K28Z012.datum915.exponent
  root0 := Elkies28.K28Z012.datum915.root
  root1 := Elkies28.K28Z012.datum916.root
  root2 := Elkies28.K28Z012.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60332, by decide⟩ ⟨60333, by decide⟩ ⟨60334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143685) = [(60332, 2), (60333, 2), (60334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum915 (mem301 Elkies28.K28Z012.datum915 hm0) ⟨60332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum916 (mem301 Elkies28.K28Z012.datum916 hm1) ⟨60333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum917 (mem301 Elkies28.K28Z012.datum917 hm2) ⟨60334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143685

namespace Row143686
local instance : Fact (Nat.Prime 754513) := ⟨Elkies28.K28Z012.datum922.prime⟩
noncomputable def split : SplitData 754513 where
  t0 := Elkies28.K28Z012.datum922.translatedRoot
  t1 := Elkies28.K28Z012.datum923.translatedRoot
  t2 := Elkies28.K28Z012.datum924.translatedRoot
  exponent := Elkies28.K28Z012.datum922.exponent
  root0 := Elkies28.K28Z012.datum922.root
  root1 := Elkies28.K28Z012.datum923.root
  root2 := Elkies28.K28Z012.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60339, by decide⟩ ⟨60340, by decide⟩ ⟨60341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143686) = [(60339, 2), (60340, 2), (60341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum922 (mem301 Elkies28.K28Z012.datum922 hm0) ⟨60339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum923 (mem301 Elkies28.K28Z012.datum923 hm1) ⟨60340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum924 (mem301 Elkies28.K28Z012.datum924 hm2) ⟨60341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143686

namespace Row143687
local instance : Fact (Nat.Prime 754577) := ⟨Elkies28.K28Z012.datum925.prime⟩
noncomputable def split : SplitData 754577 where
  t0 := Elkies28.K28Z012.datum925.translatedRoot
  t1 := Elkies28.K28Z012.datum926.translatedRoot
  t2 := Elkies28.K28Z012.datum927.translatedRoot
  exponent := Elkies28.K28Z012.datum925.exponent
  root0 := Elkies28.K28Z012.datum925.root
  root1 := Elkies28.K28Z012.datum926.root
  root2 := Elkies28.K28Z012.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60342, by decide⟩ ⟨60343, by decide⟩ ⟨60344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143687) = [(60342, 2), (60343, 2), (60344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum925 (mem301 Elkies28.K28Z012.datum925 hm0) ⟨60342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum926 (mem301 Elkies28.K28Z012.datum926 hm1) ⟨60343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum927 (mem301 Elkies28.K28Z012.datum927 hm2) ⟨60344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143687

namespace Row143688
local instance : Fact (Nat.Prime 754627) := ⟨Elkies28.K28Z012.datum930.prime⟩
noncomputable def split : SplitData 754627 where
  t0 := Elkies28.K28Z012.datum930.translatedRoot
  t1 := Elkies28.K28Z012.datum931.translatedRoot
  t2 := Elkies28.K28Z012.datum932.translatedRoot
  exponent := Elkies28.K28Z012.datum930.exponent
  root0 := Elkies28.K28Z012.datum930.root
  root1 := Elkies28.K28Z012.datum931.root
  root2 := Elkies28.K28Z012.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60347, by decide⟩ ⟨60348, by decide⟩ ⟨60349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143688) = [(60347, 2), (60348, 2), (60349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum930 (mem301 Elkies28.K28Z012.datum930 hm0) ⟨60347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum931 (mem301 Elkies28.K28Z012.datum931 hm1) ⟨60348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum932 (mem301 Elkies28.K28Z012.datum932 hm2) ⟨60349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143688

namespace Row143689
local instance : Fact (Nat.Prime 754781) := ⟨Elkies28.K28Z012.datum938.prime⟩
noncomputable def split : SplitData 754781 where
  t0 := Elkies28.K28Z012.datum938.translatedRoot
  t1 := Elkies28.K28Z012.datum939.translatedRoot
  t2 := Elkies28.K28Z012.datum940.translatedRoot
  exponent := Elkies28.K28Z012.datum938.exponent
  root0 := Elkies28.K28Z012.datum938.root
  root1 := Elkies28.K28Z012.datum939.root
  root2 := Elkies28.K28Z012.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60355, by decide⟩ ⟨60356, by decide⟩ ⟨60357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143689) = [(60355, 2), (60356, 2), (60357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum938 (mem301 Elkies28.K28Z012.datum938 hm0) ⟨60355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum939 (mem301 Elkies28.K28Z012.datum939 hm1) ⟨60356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum940 (mem301 Elkies28.K28Z012.datum940 hm2) ⟨60357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143689

namespace Row143690
local instance : Fact (Nat.Prime 754877) := ⟨Elkies28.K28Z012.datum941.prime⟩
noncomputable def split : SplitData 754877 where
  t0 := Elkies28.K28Z012.datum941.translatedRoot
  t1 := Elkies28.K28Z012.datum942.translatedRoot
  t2 := Elkies28.K28Z012.datum943.translatedRoot
  exponent := Elkies28.K28Z012.datum941.exponent
  root0 := Elkies28.K28Z012.datum941.root
  root1 := Elkies28.K28Z012.datum942.root
  root2 := Elkies28.K28Z012.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60358, by decide⟩ ⟨60359, by decide⟩ ⟨60360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143690) = [(60358, 2), (60359, 2), (60360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum941 (mem301 Elkies28.K28Z012.datum941 hm0) ⟨60358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum942 (mem301 Elkies28.K28Z012.datum942 hm1) ⟨60359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum943 (mem301 Elkies28.K28Z012.datum943 hm2) ⟨60360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143690

namespace Row143691
local instance : Fact (Nat.Prime 754907) := ⟨Elkies28.K28Z012.datum946.prime⟩
noncomputable def split : SplitData 754907 where
  t0 := Elkies28.K28Z012.datum946.translatedRoot
  t1 := Elkies28.K28Z012.datum947.translatedRoot
  t2 := Elkies28.K28Z012.datum948.translatedRoot
  exponent := Elkies28.K28Z012.datum946.exponent
  root0 := Elkies28.K28Z012.datum946.root
  root1 := Elkies28.K28Z012.datum947.root
  root2 := Elkies28.K28Z012.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60363, by decide⟩ ⟨60364, by decide⟩ ⟨60365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143691) = [(60363, 2), (60364, 2), (60365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum946 (mem301 Elkies28.K28Z012.datum946 hm0) ⟨60363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum947 (mem301 Elkies28.K28Z012.datum947 hm1) ⟨60364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum948 (mem301 Elkies28.K28Z012.datum948 hm2) ⟨60365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143691

namespace Row143692
local instance : Fact (Nat.Prime 754939) := ⟨Elkies28.K28Z012.datum952.prime⟩
noncomputable def split : SplitData 754939 where
  t0 := Elkies28.K28Z012.datum952.translatedRoot
  t1 := Elkies28.K28Z012.datum953.translatedRoot
  t2 := Elkies28.K28Z012.datum954.translatedRoot
  exponent := Elkies28.K28Z012.datum952.exponent
  root0 := Elkies28.K28Z012.datum952.root
  root1 := Elkies28.K28Z012.datum953.root
  root2 := Elkies28.K28Z012.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60369, by decide⟩ ⟨60370, by decide⟩ ⟨60371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143692) = [(60369, 2), (60370, 2), (60371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum952 (mem301 Elkies28.K28Z012.datum952 hm0) ⟨60369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum953 (mem301 Elkies28.K28Z012.datum953 hm1) ⟨60370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum954 (mem301 Elkies28.K28Z012.datum954 hm2) ⟨60371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143692

namespace Row143693
local instance : Fact (Nat.Prime 755009) := ⟨Elkies28.K28Z012.datum959.prime⟩
noncomputable def split : SplitData 755009 where
  t0 := Elkies28.K28Z012.datum959.translatedRoot
  t1 := Elkies28.K28Z012.datum960.translatedRoot
  t2 := Elkies28.K28Z012.datum961.translatedRoot
  exponent := Elkies28.K28Z012.datum959.exponent
  root0 := Elkies28.K28Z012.datum959.root
  root1 := Elkies28.K28Z012.datum960.root
  root2 := Elkies28.K28Z012.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60376, by decide⟩ ⟨60377, by decide⟩ ⟨60378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143693) = [(60376, 2), (60377, 2), (60378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum959 (mem301 Elkies28.K28Z012.datum959 hm0) ⟨60376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum960 (mem301 Elkies28.K28Z012.datum960 hm1) ⟨60377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum961 (mem301 Elkies28.K28Z012.datum961 hm2) ⟨60378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143693

namespace Row143694
local instance : Fact (Nat.Prime 755087) := ⟨Elkies28.K28Z012.datum966.prime⟩
noncomputable def split : SplitData 755087 where
  t0 := Elkies28.K28Z012.datum966.translatedRoot
  t1 := Elkies28.K28Z012.datum967.translatedRoot
  t2 := Elkies28.K28Z012.datum968.translatedRoot
  exponent := Elkies28.K28Z012.datum966.exponent
  root0 := Elkies28.K28Z012.datum966.root
  root1 := Elkies28.K28Z012.datum967.root
  root2 := Elkies28.K28Z012.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60383, by decide⟩ ⟨60384, by decide⟩ ⟨60385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143694) = [(60383, 2), (60384, 2), (60385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum966 (mem301 Elkies28.K28Z012.datum966 hm0) ⟨60383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum967 (mem301 Elkies28.K28Z012.datum967 hm1) ⟨60384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum968 (mem301 Elkies28.K28Z012.datum968 hm2) ⟨60385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143694

namespace Row143695
local instance : Fact (Nat.Prime 755333) := ⟨Elkies28.K28Z012.datum979.prime⟩
noncomputable def split : SplitData 755333 where
  t0 := Elkies28.K28Z012.datum979.translatedRoot
  t1 := Elkies28.K28Z012.datum980.translatedRoot
  t2 := Elkies28.K28Z012.datum981.translatedRoot
  exponent := Elkies28.K28Z012.datum979.exponent
  root0 := Elkies28.K28Z012.datum979.root
  root1 := Elkies28.K28Z012.datum980.root
  root2 := Elkies28.K28Z012.datum981.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60396, by decide⟩ ⟨60397, by decide⟩ ⟨60398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143695) = [(60396, 2), (60397, 2), (60398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ Elkies28.K28C301.rawData := by simp [Elkies28.K28C301.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum979 (mem301 Elkies28.K28Z012.datum979 hm0) ⟨60396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum980 (mem301 Elkies28.K28Z012.datum980 hm1) ⟨60397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum981 (mem301 Elkies28.K28Z012.datum981 hm2) ⟨60398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143695

namespace Row143696
local instance : Fact (Nat.Prime 755399) := ⟨Elkies28.K28Z012.datum984.prime⟩
noncomputable def split : SplitData 755399 where
  t0 := Elkies28.K28Z012.datum984.translatedRoot
  t1 := Elkies28.K28Z012.datum985.translatedRoot
  t2 := Elkies28.K28Z012.datum986.translatedRoot
  exponent := Elkies28.K28Z012.datum984.exponent
  root0 := Elkies28.K28Z012.datum984.root
  root1 := Elkies28.K28Z012.datum985.root
  root2 := Elkies28.K28Z012.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60401, by decide⟩ ⟨60402, by decide⟩ ⟨60403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143696) = [(60401, 2), (60402, 2), (60403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum984 (mem302 Elkies28.K28Z012.datum984 hm0) ⟨60401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum985 (mem302 Elkies28.K28Z012.datum985 hm1) ⟨60402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum986 (mem302 Elkies28.K28Z012.datum986 hm2) ⟨60403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143696

namespace Row143697
local instance : Fact (Nat.Prime 755437) := ⟨Elkies28.K28Z012.datum989.prime⟩
noncomputable def split : SplitData 755437 where
  t0 := Elkies28.K28Z012.datum989.translatedRoot
  t1 := Elkies28.K28Z012.datum990.translatedRoot
  t2 := Elkies28.K28Z012.datum991.translatedRoot
  exponent := Elkies28.K28Z012.datum989.exponent
  root0 := Elkies28.K28Z012.datum989.root
  root1 := Elkies28.K28Z012.datum990.root
  root2 := Elkies28.K28Z012.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60406, by decide⟩ ⟨60407, by decide⟩ ⟨60408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143697) = [(60406, 2), (60407, 2), (60408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum989 (mem302 Elkies28.K28Z012.datum989 hm0) ⟨60406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum990 (mem302 Elkies28.K28Z012.datum990 hm1) ⟨60407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum991 (mem302 Elkies28.K28Z012.datum991 hm2) ⟨60408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143697

namespace Row143698
local instance : Fact (Nat.Prime 755473) := ⟨Elkies28.K28Z012.datum993.prime⟩
noncomputable def split : SplitData 755473 where
  t0 := Elkies28.K28Z012.datum993.translatedRoot
  t1 := Elkies28.K28Z012.datum994.translatedRoot
  t2 := Elkies28.K28Z012.datum995.translatedRoot
  exponent := Elkies28.K28Z012.datum993.exponent
  root0 := Elkies28.K28Z012.datum993.root
  root1 := Elkies28.K28Z012.datum994.root
  root2 := Elkies28.K28Z012.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60410, by decide⟩ ⟨60411, by decide⟩ ⟨60412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143698) = [(60410, 2), (60411, 2), (60412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum993 (mem302 Elkies28.K28Z012.datum993 hm0) ⟨60410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum994 (mem302 Elkies28.K28Z012.datum994 hm1) ⟨60411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum995 (mem302 Elkies28.K28Z012.datum995 hm2) ⟨60412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143698

namespace Row143699
local instance : Fact (Nat.Prime 755551) := ⟨Elkies28.K28Z012.datum997.prime⟩
noncomputable def split : SplitData 755551 where
  t0 := Elkies28.K28Z012.datum997.translatedRoot
  t1 := Elkies28.K28Z012.datum998.translatedRoot
  t2 := Elkies28.K28Z012.datum999.translatedRoot
  exponent := Elkies28.K28Z012.datum997.exponent
  root0 := Elkies28.K28Z012.datum997.root
  root1 := Elkies28.K28Z012.datum998.root
  root2 := Elkies28.K28Z012.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60414, by decide⟩ ⟨60415, by decide⟩ ⟨60416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143699) = [(60414, 2), (60415, 2), (60416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum997 (mem302 Elkies28.K28Z012.datum997 hm0) ⟨60414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum998 (mem302 Elkies28.K28Z012.datum998 hm1) ⟨60415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum999 (mem302 Elkies28.K28Z012.datum999 hm2) ⟨60416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143699

namespace Row143700
local instance : Fact (Nat.Prime 755561) := ⟨Elkies28.K28Z013.datum000.prime⟩
noncomputable def split : SplitData 755561 where
  t0 := Elkies28.K28Z013.datum000.translatedRoot
  t1 := Elkies28.K28Z013.datum001.translatedRoot
  t2 := Elkies28.K28Z013.datum002.translatedRoot
  exponent := Elkies28.K28Z013.datum000.exponent
  root0 := Elkies28.K28Z013.datum000.root
  root1 := Elkies28.K28Z013.datum001.root
  root2 := Elkies28.K28Z013.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60417, by decide⟩ ⟨60418, by decide⟩ ⟨60419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143700) = [(60417, 2), (60418, 2), (60419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum000 (mem302 Elkies28.K28Z013.datum000 hm0) ⟨60417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum001 (mem302 Elkies28.K28Z013.datum001 hm1) ⟨60418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum002 (mem302 Elkies28.K28Z013.datum002 hm2) ⟨60419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143700

namespace Row143701
local instance : Fact (Nat.Prime 755879) := ⟨Elkies28.K28Z013.datum012.prime⟩
noncomputable def split : SplitData 755879 where
  t0 := Elkies28.K28Z013.datum012.translatedRoot
  t1 := Elkies28.K28Z013.datum013.translatedRoot
  t2 := Elkies28.K28Z013.datum014.translatedRoot
  exponent := Elkies28.K28Z013.datum012.exponent
  root0 := Elkies28.K28Z013.datum012.root
  root1 := Elkies28.K28Z013.datum013.root
  root2 := Elkies28.K28Z013.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60429, by decide⟩ ⟨60430, by decide⟩ ⟨60431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143701) = [(60429, 2), (60430, 2), (60431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum012 (mem302 Elkies28.K28Z013.datum012 hm0) ⟨60429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum013 (mem302 Elkies28.K28Z013.datum013 hm1) ⟨60430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum014 (mem302 Elkies28.K28Z013.datum014 hm2) ⟨60431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143701

namespace Row143702
local instance : Fact (Nat.Prime 755899) := ⟨Elkies28.K28Z013.datum015.prime⟩
noncomputable def split : SplitData 755899 where
  t0 := Elkies28.K28Z013.datum015.translatedRoot
  t1 := Elkies28.K28Z013.datum016.translatedRoot
  t2 := Elkies28.K28Z013.datum017.translatedRoot
  exponent := Elkies28.K28Z013.datum015.exponent
  root0 := Elkies28.K28Z013.datum015.root
  root1 := Elkies28.K28Z013.datum016.root
  root2 := Elkies28.K28Z013.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60432, by decide⟩ ⟨60433, by decide⟩ ⟨60434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143702) = [(60432, 2), (60433, 2), (60434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum015 (mem302 Elkies28.K28Z013.datum015 hm0) ⟨60432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum016 (mem302 Elkies28.K28Z013.datum016 hm1) ⟨60433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum017 (mem302 Elkies28.K28Z013.datum017 hm2) ⟨60434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143702

namespace Row143703
local instance : Fact (Nat.Prime 755903) := ⟨Elkies28.K28Z013.datum018.prime⟩
noncomputable def split : SplitData 755903 where
  t0 := Elkies28.K28Z013.datum018.translatedRoot
  t1 := Elkies28.K28Z013.datum019.translatedRoot
  t2 := Elkies28.K28Z013.datum020.translatedRoot
  exponent := Elkies28.K28Z013.datum018.exponent
  root0 := Elkies28.K28Z013.datum018.root
  root1 := Elkies28.K28Z013.datum019.root
  root2 := Elkies28.K28Z013.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60435, by decide⟩ ⟨60436, by decide⟩ ⟨60437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143703) = [(60435, 2), (60436, 2), (60437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum018 (mem302 Elkies28.K28Z013.datum018 hm0) ⟨60435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum019 (mem302 Elkies28.K28Z013.datum019 hm1) ⟨60436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum020 (mem302 Elkies28.K28Z013.datum020 hm2) ⟨60437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143703

namespace Row143704
local instance : Fact (Nat.Prime 756023) := ⟨Elkies28.K28Z013.datum025.prime⟩
noncomputable def split : SplitData 756023 where
  t0 := Elkies28.K28Z013.datum025.translatedRoot
  t1 := Elkies28.K28Z013.datum026.translatedRoot
  t2 := Elkies28.K28Z013.datum027.translatedRoot
  exponent := Elkies28.K28Z013.datum025.exponent
  root0 := Elkies28.K28Z013.datum025.root
  root1 := Elkies28.K28Z013.datum026.root
  root2 := Elkies28.K28Z013.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60442, by decide⟩ ⟨60443, by decide⟩ ⟨60444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143704) = [(60442, 2), (60443, 2), (60444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum025 (mem302 Elkies28.K28Z013.datum025 hm0) ⟨60442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum026 (mem302 Elkies28.K28Z013.datum026 hm1) ⟨60443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum027 (mem302 Elkies28.K28Z013.datum027 hm2) ⟨60444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143704

namespace Row143705
local instance : Fact (Nat.Prime 756053) := ⟨Elkies28.K28Z013.datum029.prime⟩
noncomputable def split : SplitData 756053 where
  t0 := Elkies28.K28Z013.datum029.translatedRoot
  t1 := Elkies28.K28Z013.datum030.translatedRoot
  t2 := Elkies28.K28Z013.datum031.translatedRoot
  exponent := Elkies28.K28Z013.datum029.exponent
  root0 := Elkies28.K28Z013.datum029.root
  root1 := Elkies28.K28Z013.datum030.root
  root2 := Elkies28.K28Z013.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60446, by decide⟩ ⟨60447, by decide⟩ ⟨60448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143705) = [(60446, 2), (60447, 2), (60448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum029 (mem302 Elkies28.K28Z013.datum029 hm0) ⟨60446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum030 (mem302 Elkies28.K28Z013.datum030 hm1) ⟨60447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum031 (mem302 Elkies28.K28Z013.datum031 hm2) ⟨60448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143705

namespace Row143706
local instance : Fact (Nat.Prime 756253) := ⟨Elkies28.K28Z013.datum038.prime⟩
noncomputable def split : SplitData 756253 where
  t0 := Elkies28.K28Z013.datum038.translatedRoot
  t1 := Elkies28.K28Z013.datum039.translatedRoot
  t2 := Elkies28.K28Z013.datum040.translatedRoot
  exponent := Elkies28.K28Z013.datum038.exponent
  root0 := Elkies28.K28Z013.datum038.root
  root1 := Elkies28.K28Z013.datum039.root
  root2 := Elkies28.K28Z013.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60455, by decide⟩ ⟨60456, by decide⟩ ⟨60457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143706) = [(60455, 2), (60456, 2), (60457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum038 (mem302 Elkies28.K28Z013.datum038 hm0) ⟨60455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum039 (mem302 Elkies28.K28Z013.datum039 hm1) ⟨60456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum040 (mem302 Elkies28.K28Z013.datum040 hm2) ⟨60457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143706

namespace Row143707
local instance : Fact (Nat.Prime 756319) := ⟨Elkies28.K28Z013.datum042.prime⟩
noncomputable def split : SplitData 756319 where
  t0 := Elkies28.K28Z013.datum042.translatedRoot
  t1 := Elkies28.K28Z013.datum043.translatedRoot
  t2 := Elkies28.K28Z013.datum044.translatedRoot
  exponent := Elkies28.K28Z013.datum042.exponent
  root0 := Elkies28.K28Z013.datum042.root
  root1 := Elkies28.K28Z013.datum043.root
  root2 := Elkies28.K28Z013.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60459, by decide⟩ ⟨60460, by decide⟩ ⟨60461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143707) = [(60459, 2), (60460, 2), (60461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum042 (mem302 Elkies28.K28Z013.datum042 hm0) ⟨60459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum043 (mem302 Elkies28.K28Z013.datum043 hm1) ⟨60460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum044 (mem302 Elkies28.K28Z013.datum044 hm2) ⟨60461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143707

namespace Row143708
local instance : Fact (Nat.Prime 756571) := ⟨Elkies28.K28Z013.datum051.prime⟩
noncomputable def split : SplitData 756571 where
  t0 := Elkies28.K28Z013.datum051.translatedRoot
  t1 := Elkies28.K28Z013.datum052.translatedRoot
  t2 := Elkies28.K28Z013.datum053.translatedRoot
  exponent := Elkies28.K28Z013.datum051.exponent
  root0 := Elkies28.K28Z013.datum051.root
  root1 := Elkies28.K28Z013.datum052.root
  root2 := Elkies28.K28Z013.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60468, by decide⟩ ⟨60469, by decide⟩ ⟨60470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143708) = [(60468, 2), (60469, 2), (60470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum051 (mem302 Elkies28.K28Z013.datum051 hm0) ⟨60468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum052 (mem302 Elkies28.K28Z013.datum052 hm1) ⟨60469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum053 (mem302 Elkies28.K28Z013.datum053 hm2) ⟨60470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143708

namespace Row143709
local instance : Fact (Nat.Prime 756641) := ⟨Elkies28.K28Z013.datum057.prime⟩
noncomputable def split : SplitData 756641 where
  t0 := Elkies28.K28Z013.datum057.translatedRoot
  t1 := Elkies28.K28Z013.datum058.translatedRoot
  t2 := Elkies28.K28Z013.datum059.translatedRoot
  exponent := Elkies28.K28Z013.datum057.exponent
  root0 := Elkies28.K28Z013.datum057.root
  root1 := Elkies28.K28Z013.datum058.root
  root2 := Elkies28.K28Z013.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60474, by decide⟩ ⟨60475, by decide⟩ ⟨60476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143709) = [(60474, 2), (60475, 2), (60476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum057 (mem302 Elkies28.K28Z013.datum057 hm0) ⟨60474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum058 (mem302 Elkies28.K28Z013.datum058 hm1) ⟨60475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum059 (mem302 Elkies28.K28Z013.datum059 hm2) ⟨60476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143709

namespace Row143710
local instance : Fact (Nat.Prime 756649) := ⟨Elkies28.K28Z013.datum060.prime⟩
noncomputable def split : SplitData 756649 where
  t0 := Elkies28.K28Z013.datum060.translatedRoot
  t1 := Elkies28.K28Z013.datum061.translatedRoot
  t2 := Elkies28.K28Z013.datum062.translatedRoot
  exponent := Elkies28.K28Z013.datum060.exponent
  root0 := Elkies28.K28Z013.datum060.root
  root1 := Elkies28.K28Z013.datum061.root
  root2 := Elkies28.K28Z013.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60477, by decide⟩ ⟨60478, by decide⟩ ⟨60479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143710) = [(60477, 2), (60478, 2), (60479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum060 (mem302 Elkies28.K28Z013.datum060 hm0) ⟨60477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum061 (mem302 Elkies28.K28Z013.datum061 hm1) ⟨60478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum062 (mem302 Elkies28.K28Z013.datum062 hm2) ⟨60479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143710

namespace Row143711
local instance : Fact (Nat.Prime 756799) := ⟨Elkies28.K28Z013.datum070.prime⟩
noncomputable def split : SplitData 756799 where
  t0 := Elkies28.K28Z013.datum070.translatedRoot
  t1 := Elkies28.K28Z013.datum071.translatedRoot
  t2 := Elkies28.K28Z013.datum072.translatedRoot
  exponent := Elkies28.K28Z013.datum070.exponent
  root0 := Elkies28.K28Z013.datum070.root
  root1 := Elkies28.K28Z013.datum071.root
  root2 := Elkies28.K28Z013.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60487, by decide⟩ ⟨60488, by decide⟩ ⟨60489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143711) = [(60487, 2), (60488, 2), (60489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum070 (mem302 Elkies28.K28Z013.datum070 hm0) ⟨60487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum071 (mem302 Elkies28.K28Z013.datum071 hm1) ⟨60488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum072 (mem302 Elkies28.K28Z013.datum072 hm2) ⟨60489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143711

namespace Row143712
local instance : Fact (Nat.Prime 756919) := ⟨Elkies28.K28Z013.datum078.prime⟩
noncomputable def split : SplitData 756919 where
  t0 := Elkies28.K28Z013.datum078.translatedRoot
  t1 := Elkies28.K28Z013.datum079.translatedRoot
  t2 := Elkies28.K28Z013.datum080.translatedRoot
  exponent := Elkies28.K28Z013.datum078.exponent
  root0 := Elkies28.K28Z013.datum078.root
  root1 := Elkies28.K28Z013.datum079.root
  root2 := Elkies28.K28Z013.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60495, by decide⟩ ⟨60496, by decide⟩ ⟨60497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143712) = [(60495, 2), (60496, 2), (60497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum078 (mem302 Elkies28.K28Z013.datum078 hm0) ⟨60495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum079 (mem302 Elkies28.K28Z013.datum079 hm1) ⟨60496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum080 (mem302 Elkies28.K28Z013.datum080 hm2) ⟨60497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143712

namespace Row143713
local instance : Fact (Nat.Prime 757271) := ⟨Elkies28.K28Z013.datum092.prime⟩
noncomputable def split : SplitData 757271 where
  t0 := Elkies28.K28Z013.datum092.translatedRoot
  t1 := Elkies28.K28Z013.datum093.translatedRoot
  t2 := Elkies28.K28Z013.datum094.translatedRoot
  exponent := Elkies28.K28Z013.datum092.exponent
  root0 := Elkies28.K28Z013.datum092.root
  root1 := Elkies28.K28Z013.datum093.root
  root2 := Elkies28.K28Z013.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60509, by decide⟩ ⟨60510, by decide⟩ ⟨60511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143713) = [(60509, 2), (60510, 2), (60511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum092 (mem302 Elkies28.K28Z013.datum092 hm0) ⟨60509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum093 (mem302 Elkies28.K28Z013.datum093 hm1) ⟨60510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum094 (mem302 Elkies28.K28Z013.datum094 hm2) ⟨60511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143713

namespace Row143714
local instance : Fact (Nat.Prime 757363) := ⟨Elkies28.K28Z013.datum101.prime⟩
noncomputable def split : SplitData 757363 where
  t0 := Elkies28.K28Z013.datum101.translatedRoot
  t1 := Elkies28.K28Z013.datum102.translatedRoot
  t2 := Elkies28.K28Z013.datum103.translatedRoot
  exponent := Elkies28.K28Z013.datum101.exponent
  root0 := Elkies28.K28Z013.datum101.root
  root1 := Elkies28.K28Z013.datum102.root
  root2 := Elkies28.K28Z013.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60518, by decide⟩ ⟨60519, by decide⟩ ⟨60520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143714) = [(60518, 2), (60519, 2), (60520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum101 (mem302 Elkies28.K28Z013.datum101 hm0) ⟨60518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum102 (mem302 Elkies28.K28Z013.datum102 hm1) ⟨60519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum103 (mem302 Elkies28.K28Z013.datum103 hm2) ⟨60520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143714

namespace Row143715
local instance : Fact (Nat.Prime 757387) := ⟨Elkies28.K28Z013.datum105.prime⟩
noncomputable def split : SplitData 757387 where
  t0 := Elkies28.K28Z013.datum105.translatedRoot
  t1 := Elkies28.K28Z013.datum106.translatedRoot
  t2 := Elkies28.K28Z013.datum107.translatedRoot
  exponent := Elkies28.K28Z013.datum105.exponent
  root0 := Elkies28.K28Z013.datum105.root
  root1 := Elkies28.K28Z013.datum106.root
  root2 := Elkies28.K28Z013.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60522, by decide⟩ ⟨60523, by decide⟩ ⟨60524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143715) = [(60522, 2), (60523, 2), (60524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum105 (mem302 Elkies28.K28Z013.datum105 hm0) ⟨60522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum106 (mem302 Elkies28.K28Z013.datum106 hm1) ⟨60523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum107 (mem302 Elkies28.K28Z013.datum107 hm2) ⟨60524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143715

namespace Row143716
local instance : Fact (Nat.Prime 757417) := ⟨Elkies28.K28Z013.datum108.prime⟩
noncomputable def split : SplitData 757417 where
  t0 := Elkies28.K28Z013.datum108.translatedRoot
  t1 := Elkies28.K28Z013.datum109.translatedRoot
  t2 := Elkies28.K28Z013.datum110.translatedRoot
  exponent := Elkies28.K28Z013.datum108.exponent
  root0 := Elkies28.K28Z013.datum108.root
  root1 := Elkies28.K28Z013.datum109.root
  root2 := Elkies28.K28Z013.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60525, by decide⟩ ⟨60526, by decide⟩ ⟨60527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143716) = [(60525, 2), (60526, 2), (60527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum108 (mem302 Elkies28.K28Z013.datum108 hm0) ⟨60525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum109 (mem302 Elkies28.K28Z013.datum109 hm1) ⟨60526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum110 (mem302 Elkies28.K28Z013.datum110 hm2) ⟨60527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143716

namespace Row143717
local instance : Fact (Nat.Prime 757457) := ⟨Elkies28.K28Z013.datum112.prime⟩
noncomputable def split : SplitData 757457 where
  t0 := Elkies28.K28Z013.datum112.translatedRoot
  t1 := Elkies28.K28Z013.datum113.translatedRoot
  t2 := Elkies28.K28Z013.datum114.translatedRoot
  exponent := Elkies28.K28Z013.datum112.exponent
  root0 := Elkies28.K28Z013.datum112.root
  root1 := Elkies28.K28Z013.datum113.root
  root2 := Elkies28.K28Z013.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60529, by decide⟩ ⟨60530, by decide⟩ ⟨60531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143717) = [(60529, 2), (60530, 2), (60531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum112 (mem302 Elkies28.K28Z013.datum112 hm0) ⟨60529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum113 (mem302 Elkies28.K28Z013.datum113 hm1) ⟨60530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum114 (mem302 Elkies28.K28Z013.datum114 hm2) ⟨60531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143717

namespace Row143718
local instance : Fact (Nat.Prime 757487) := ⟨Elkies28.K28Z013.datum116.prime⟩
noncomputable def split : SplitData 757487 where
  t0 := Elkies28.K28Z013.datum116.translatedRoot
  t1 := Elkies28.K28Z013.datum117.translatedRoot
  t2 := Elkies28.K28Z013.datum118.translatedRoot
  exponent := Elkies28.K28Z013.datum116.exponent
  root0 := Elkies28.K28Z013.datum116.root
  root1 := Elkies28.K28Z013.datum117.root
  root2 := Elkies28.K28Z013.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60533, by decide⟩ ⟨60534, by decide⟩ ⟨60535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143718) = [(60533, 2), (60534, 2), (60535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum116 (mem302 Elkies28.K28Z013.datum116 hm0) ⟨60533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum117 (mem302 Elkies28.K28Z013.datum117 hm1) ⟨60534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum118 (mem302 Elkies28.K28Z013.datum118 hm2) ⟨60535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143718

namespace Row143719
local instance : Fact (Nat.Prime 757543) := ⟨Elkies28.K28Z013.datum121.prime⟩
noncomputable def split : SplitData 757543 where
  t0 := Elkies28.K28Z013.datum121.translatedRoot
  t1 := Elkies28.K28Z013.datum122.translatedRoot
  t2 := Elkies28.K28Z013.datum123.translatedRoot
  exponent := Elkies28.K28Z013.datum121.exponent
  root0 := Elkies28.K28Z013.datum121.root
  root1 := Elkies28.K28Z013.datum122.root
  root2 := Elkies28.K28Z013.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60538, by decide⟩ ⟨60539, by decide⟩ ⟨60540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143719) = [(60538, 2), (60539, 2), (60540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum121 (mem302 Elkies28.K28Z013.datum121 hm0) ⟨60538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum122 (mem302 Elkies28.K28Z013.datum122 hm1) ⟨60539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum123 (mem302 Elkies28.K28Z013.datum123 hm2) ⟨60540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143719

namespace Row143720
local instance : Fact (Nat.Prime 757553) := ⟨Elkies28.K28Z013.datum124.prime⟩
noncomputable def split : SplitData 757553 where
  t0 := Elkies28.K28Z013.datum124.translatedRoot
  t1 := Elkies28.K28Z013.datum125.translatedRoot
  t2 := Elkies28.K28Z013.datum126.translatedRoot
  exponent := Elkies28.K28Z013.datum124.exponent
  root0 := Elkies28.K28Z013.datum124.root
  root1 := Elkies28.K28Z013.datum125.root
  root2 := Elkies28.K28Z013.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60541, by decide⟩ ⟨60542, by decide⟩ ⟨60543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143720) = [(60541, 2), (60542, 2), (60543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum124 (mem302 Elkies28.K28Z013.datum124 hm0) ⟨60541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum125 (mem302 Elkies28.K28Z013.datum125 hm1) ⟨60542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum126 (mem302 Elkies28.K28Z013.datum126 hm2) ⟨60543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143720

namespace Row143721
local instance : Fact (Nat.Prime 757579) := ⟨Elkies28.K28Z013.datum128.prime⟩
noncomputable def split : SplitData 757579 where
  t0 := Elkies28.K28Z013.datum128.translatedRoot
  t1 := Elkies28.K28Z013.datum129.translatedRoot
  t2 := Elkies28.K28Z013.datum130.translatedRoot
  exponent := Elkies28.K28Z013.datum128.exponent
  root0 := Elkies28.K28Z013.datum128.root
  root1 := Elkies28.K28Z013.datum129.root
  root2 := Elkies28.K28Z013.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60545, by decide⟩ ⟨60546, by decide⟩ ⟨60547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143721) = [(60545, 2), (60546, 2), (60547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum128 (mem302 Elkies28.K28Z013.datum128 hm0) ⟨60545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum129 (mem302 Elkies28.K28Z013.datum129 hm1) ⟨60546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum130 (mem302 Elkies28.K28Z013.datum130 hm2) ⟨60547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143721

namespace Row143722
local instance : Fact (Nat.Prime 757829) := ⟨Elkies28.K28Z013.datum139.prime⟩
noncomputable def split : SplitData 757829 where
  t0 := Elkies28.K28Z013.datum139.translatedRoot
  t1 := Elkies28.K28Z013.datum140.translatedRoot
  t2 := Elkies28.K28Z013.datum141.translatedRoot
  exponent := Elkies28.K28Z013.datum139.exponent
  root0 := Elkies28.K28Z013.datum139.root
  root1 := Elkies28.K28Z013.datum140.root
  root2 := Elkies28.K28Z013.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60556, by decide⟩ ⟨60557, by decide⟩ ⟨60558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143722) = [(60556, 2), (60557, 2), (60558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum139 (mem302 Elkies28.K28Z013.datum139 hm0) ⟨60556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum140 (mem302 Elkies28.K28Z013.datum140 hm1) ⟨60557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum141 (mem302 Elkies28.K28Z013.datum141 hm2) ⟨60558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143722

namespace Row143723
local instance : Fact (Nat.Prime 758071) := ⟨Elkies28.K28Z013.datum150.prime⟩
noncomputable def split : SplitData 758071 where
  t0 := Elkies28.K28Z013.datum150.translatedRoot
  t1 := Elkies28.K28Z013.datum151.translatedRoot
  t2 := Elkies28.K28Z013.datum152.translatedRoot
  exponent := Elkies28.K28Z013.datum150.exponent
  root0 := Elkies28.K28Z013.datum150.root
  root1 := Elkies28.K28Z013.datum151.root
  root2 := Elkies28.K28Z013.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60567, by decide⟩ ⟨60568, by decide⟩ ⟨60569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143723) = [(60567, 2), (60568, 2), (60569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum150 (mem302 Elkies28.K28Z013.datum150 hm0) ⟨60567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum151 (mem302 Elkies28.K28Z013.datum151 hm1) ⟨60568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum152 (mem302 Elkies28.K28Z013.datum152 hm2) ⟨60569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143723

namespace Row143724
local instance : Fact (Nat.Prime 758179) := ⟨Elkies28.K28Z013.datum159.prime⟩
noncomputable def split : SplitData 758179 where
  t0 := Elkies28.K28Z013.datum159.translatedRoot
  t1 := Elkies28.K28Z013.datum160.translatedRoot
  t2 := Elkies28.K28Z013.datum161.translatedRoot
  exponent := Elkies28.K28Z013.datum159.exponent
  root0 := Elkies28.K28Z013.datum159.root
  root1 := Elkies28.K28Z013.datum160.root
  root2 := Elkies28.K28Z013.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60576, by decide⟩ ⟨60577, by decide⟩ ⟨60578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143724) = [(60576, 2), (60577, 2), (60578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum159 (mem302 Elkies28.K28Z013.datum159 hm0) ⟨60576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum160 (mem302 Elkies28.K28Z013.datum160 hm1) ⟨60577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum161 (mem302 Elkies28.K28Z013.datum161 hm2) ⟨60578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143724

namespace Row143725
local instance : Fact (Nat.Prime 758231) := ⟨Elkies28.K28Z013.datum163.prime⟩
noncomputable def split : SplitData 758231 where
  t0 := Elkies28.K28Z013.datum163.translatedRoot
  t1 := Elkies28.K28Z013.datum164.translatedRoot
  t2 := Elkies28.K28Z013.datum165.translatedRoot
  exponent := Elkies28.K28Z013.datum163.exponent
  root0 := Elkies28.K28Z013.datum163.root
  root1 := Elkies28.K28Z013.datum164.root
  root2 := Elkies28.K28Z013.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60580, by decide⟩ ⟨60581, by decide⟩ ⟨60582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143725) = [(60580, 2), (60581, 2), (60582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum163 (mem302 Elkies28.K28Z013.datum163 hm0) ⟨60580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum164 (mem302 Elkies28.K28Z013.datum164 hm1) ⟨60581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum165 (mem302 Elkies28.K28Z013.datum165 hm2) ⟨60582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143725

namespace Row143726
local instance : Fact (Nat.Prime 758339) := ⟨Elkies28.K28Z013.datum171.prime⟩
noncomputable def split : SplitData 758339 where
  t0 := Elkies28.K28Z013.datum171.translatedRoot
  t1 := Elkies28.K28Z013.datum172.translatedRoot
  t2 := Elkies28.K28Z013.datum173.translatedRoot
  exponent := Elkies28.K28Z013.datum171.exponent
  root0 := Elkies28.K28Z013.datum171.root
  root1 := Elkies28.K28Z013.datum172.root
  root2 := Elkies28.K28Z013.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60588, by decide⟩ ⟨60589, by decide⟩ ⟨60590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143726) = [(60588, 2), (60589, 2), (60590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum171 (mem302 Elkies28.K28Z013.datum171 hm0) ⟨60588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum172 (mem302 Elkies28.K28Z013.datum172 hm1) ⟨60589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum173 (mem302 Elkies28.K28Z013.datum173 hm2) ⟨60590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143726

namespace Row143727
local instance : Fact (Nat.Prime 758431) := ⟨Elkies28.K28Z013.datum176.prime⟩
noncomputable def split : SplitData 758431 where
  t0 := Elkies28.K28Z013.datum176.translatedRoot
  t1 := Elkies28.K28Z013.datum177.translatedRoot
  t2 := Elkies28.K28Z013.datum178.translatedRoot
  exponent := Elkies28.K28Z013.datum176.exponent
  root0 := Elkies28.K28Z013.datum176.root
  root1 := Elkies28.K28Z013.datum177.root
  root2 := Elkies28.K28Z013.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60593, by decide⟩ ⟨60594, by decide⟩ ⟨60595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143727) = [(60593, 2), (60594, 2), (60595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum176 (mem302 Elkies28.K28Z013.datum176 hm0) ⟨60593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum177 (mem302 Elkies28.K28Z013.datum177 hm1) ⟨60594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum178 (mem302 Elkies28.K28Z013.datum178 hm2) ⟨60595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143727

namespace Row143728
local instance : Fact (Nat.Prime 758441) := ⟨Elkies28.K28Z013.datum179.prime⟩
noncomputable def split : SplitData 758441 where
  t0 := Elkies28.K28Z013.datum179.translatedRoot
  t1 := Elkies28.K28Z013.datum180.translatedRoot
  t2 := Elkies28.K28Z013.datum181.translatedRoot
  exponent := Elkies28.K28Z013.datum179.exponent
  root0 := Elkies28.K28Z013.datum179.root
  root1 := Elkies28.K28Z013.datum180.root
  root2 := Elkies28.K28Z013.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60596, by decide⟩ ⟨60597, by decide⟩ ⟨60598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143728) = [(60596, 2), (60597, 2), (60598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ Elkies28.K28C302.rawData := by simp [Elkies28.K28C302.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum179 (mem302 Elkies28.K28Z013.datum179 hm0) ⟨60596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum180 (mem302 Elkies28.K28Z013.datum180 hm1) ⟨60597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum181 (mem302 Elkies28.K28Z013.datum181 hm2) ⟨60598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143728

namespace Row143729
local instance : Fact (Nat.Prime 758561) := ⟨Elkies28.K28Z013.datum186.prime⟩
noncomputable def split : SplitData 758561 where
  t0 := Elkies28.K28Z013.datum186.translatedRoot
  t1 := Elkies28.K28Z013.datum187.translatedRoot
  t2 := Elkies28.K28Z013.datum188.translatedRoot
  exponent := Elkies28.K28Z013.datum186.exponent
  root0 := Elkies28.K28Z013.datum186.root
  root1 := Elkies28.K28Z013.datum187.root
  root2 := Elkies28.K28Z013.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60603, by decide⟩ ⟨60604, by decide⟩ ⟨60605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143729) = [(60603, 2), (60604, 2), (60605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum186 (mem303 Elkies28.K28Z013.datum186 hm0) ⟨60603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum187 (mem303 Elkies28.K28Z013.datum187 hm1) ⟨60604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum188 (mem303 Elkies28.K28Z013.datum188 hm2) ⟨60605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143729

namespace Row143730
local instance : Fact (Nat.Prime 758617) := ⟨Elkies28.K28Z013.datum189.prime⟩
noncomputable def split : SplitData 758617 where
  t0 := Elkies28.K28Z013.datum189.translatedRoot
  t1 := Elkies28.K28Z013.datum190.translatedRoot
  t2 := Elkies28.K28Z013.datum191.translatedRoot
  exponent := Elkies28.K28Z013.datum189.exponent
  root0 := Elkies28.K28Z013.datum189.root
  root1 := Elkies28.K28Z013.datum190.root
  root2 := Elkies28.K28Z013.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60606, by decide⟩ ⟨60607, by decide⟩ ⟨60608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143730) = [(60606, 2), (60607, 2), (60608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum189 (mem303 Elkies28.K28Z013.datum189 hm0) ⟨60606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum190 (mem303 Elkies28.K28Z013.datum190 hm1) ⟨60607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum191 (mem303 Elkies28.K28Z013.datum191 hm2) ⟨60608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143730

namespace Row143731
local instance : Fact (Nat.Prime 758713) := ⟨Elkies28.K28Z013.datum198.prime⟩
noncomputable def split : SplitData 758713 where
  t0 := Elkies28.K28Z013.datum198.translatedRoot
  t1 := Elkies28.K28Z013.datum199.translatedRoot
  t2 := Elkies28.K28Z013.datum200.translatedRoot
  exponent := Elkies28.K28Z013.datum198.exponent
  root0 := Elkies28.K28Z013.datum198.root
  root1 := Elkies28.K28Z013.datum199.root
  root2 := Elkies28.K28Z013.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60615, by decide⟩ ⟨60616, by decide⟩ ⟨60617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143731) = [(60615, 2), (60616, 2), (60617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum198 (mem303 Elkies28.K28Z013.datum198 hm0) ⟨60615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum199 (mem303 Elkies28.K28Z013.datum199 hm1) ⟨60616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum200 (mem303 Elkies28.K28Z013.datum200 hm2) ⟨60617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143731

namespace Row143732
local instance : Fact (Nat.Prime 758743) := ⟨Elkies28.K28Z013.datum204.prime⟩
noncomputable def split : SplitData 758743 where
  t0 := Elkies28.K28Z013.datum204.translatedRoot
  t1 := Elkies28.K28Z013.datum205.translatedRoot
  t2 := Elkies28.K28Z013.datum206.translatedRoot
  exponent := Elkies28.K28Z013.datum204.exponent
  root0 := Elkies28.K28Z013.datum204.root
  root1 := Elkies28.K28Z013.datum205.root
  root2 := Elkies28.K28Z013.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60621, by decide⟩ ⟨60622, by decide⟩ ⟨60623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143732) = [(60621, 2), (60622, 2), (60623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum204 (mem303 Elkies28.K28Z013.datum204 hm0) ⟨60621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum205 (mem303 Elkies28.K28Z013.datum205 hm1) ⟨60622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum206 (mem303 Elkies28.K28Z013.datum206 hm2) ⟨60623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143732

namespace Row143733
local instance : Fact (Nat.Prime 758767) := ⟨Elkies28.K28Z013.datum208.prime⟩
noncomputable def split : SplitData 758767 where
  t0 := Elkies28.K28Z013.datum208.translatedRoot
  t1 := Elkies28.K28Z013.datum209.translatedRoot
  t2 := Elkies28.K28Z013.datum210.translatedRoot
  exponent := Elkies28.K28Z013.datum208.exponent
  root0 := Elkies28.K28Z013.datum208.root
  root1 := Elkies28.K28Z013.datum209.root
  root2 := Elkies28.K28Z013.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60625, by decide⟩ ⟨60626, by decide⟩ ⟨60627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143733) = [(60625, 2), (60626, 2), (60627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum208 (mem303 Elkies28.K28Z013.datum208 hm0) ⟨60625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum209 (mem303 Elkies28.K28Z013.datum209 hm1) ⟨60626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum210 (mem303 Elkies28.K28Z013.datum210 hm2) ⟨60627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143733

namespace Row143734
local instance : Fact (Nat.Prime 758887) := ⟨Elkies28.K28Z013.datum213.prime⟩
noncomputable def split : SplitData 758887 where
  t0 := Elkies28.K28Z013.datum213.translatedRoot
  t1 := Elkies28.K28Z013.datum214.translatedRoot
  t2 := Elkies28.K28Z013.datum215.translatedRoot
  exponent := Elkies28.K28Z013.datum213.exponent
  root0 := Elkies28.K28Z013.datum213.root
  root1 := Elkies28.K28Z013.datum214.root
  root2 := Elkies28.K28Z013.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60630, by decide⟩ ⟨60631, by decide⟩ ⟨60632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143734) = [(60630, 2), (60631, 2), (60632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum213 (mem303 Elkies28.K28Z013.datum213 hm0) ⟨60630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum214 (mem303 Elkies28.K28Z013.datum214 hm1) ⟨60631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum215 (mem303 Elkies28.K28Z013.datum215 hm2) ⟨60632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143734

namespace Row143735
local instance : Fact (Nat.Prime 759001) := ⟨Elkies28.K28Z013.datum223.prime⟩
noncomputable def split : SplitData 759001 where
  t0 := Elkies28.K28Z013.datum223.translatedRoot
  t1 := Elkies28.K28Z013.datum224.translatedRoot
  t2 := Elkies28.K28Z013.datum225.translatedRoot
  exponent := Elkies28.K28Z013.datum223.exponent
  root0 := Elkies28.K28Z013.datum223.root
  root1 := Elkies28.K28Z013.datum224.root
  root2 := Elkies28.K28Z013.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60640, by decide⟩ ⟨60641, by decide⟩ ⟨60642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143735) = [(60640, 2), (60641, 2), (60642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum223 (mem303 Elkies28.K28Z013.datum223 hm0) ⟨60640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum224 (mem303 Elkies28.K28Z013.datum224 hm1) ⟨60641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum225 (mem303 Elkies28.K28Z013.datum225 hm2) ⟨60642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143735

namespace Row143736
local instance : Fact (Nat.Prime 759029) := ⟨Elkies28.K28Z013.datum226.prime⟩
noncomputable def split : SplitData 759029 where
  t0 := Elkies28.K28Z013.datum226.translatedRoot
  t1 := Elkies28.K28Z013.datum227.translatedRoot
  t2 := Elkies28.K28Z013.datum228.translatedRoot
  exponent := Elkies28.K28Z013.datum226.exponent
  root0 := Elkies28.K28Z013.datum226.root
  root1 := Elkies28.K28Z013.datum227.root
  root2 := Elkies28.K28Z013.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60643, by decide⟩ ⟨60644, by decide⟩ ⟨60645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143736) = [(60643, 2), (60644, 2), (60645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum226 (mem303 Elkies28.K28Z013.datum226 hm0) ⟨60643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum227 (mem303 Elkies28.K28Z013.datum227 hm1) ⟨60644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum228 (mem303 Elkies28.K28Z013.datum228 hm2) ⟨60645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143736

namespace Row143737
local instance : Fact (Nat.Prime 759047) := ⟨Elkies28.K28Z013.datum229.prime⟩
noncomputable def split : SplitData 759047 where
  t0 := Elkies28.K28Z013.datum229.translatedRoot
  t1 := Elkies28.K28Z013.datum230.translatedRoot
  t2 := Elkies28.K28Z013.datum231.translatedRoot
  exponent := Elkies28.K28Z013.datum229.exponent
  root0 := Elkies28.K28Z013.datum229.root
  root1 := Elkies28.K28Z013.datum230.root
  root2 := Elkies28.K28Z013.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60646, by decide⟩ ⟨60647, by decide⟩ ⟨60648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143737) = [(60646, 2), (60647, 2), (60648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum229 (mem303 Elkies28.K28Z013.datum229 hm0) ⟨60646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum230 (mem303 Elkies28.K28Z013.datum230 hm1) ⟨60647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum231 (mem303 Elkies28.K28Z013.datum231 hm2) ⟨60648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143737

namespace Row143738
local instance : Fact (Nat.Prime 759089) := ⟨Elkies28.K28Z013.datum232.prime⟩
noncomputable def split : SplitData 759089 where
  t0 := Elkies28.K28Z013.datum232.translatedRoot
  t1 := Elkies28.K28Z013.datum233.translatedRoot
  t2 := Elkies28.K28Z013.datum234.translatedRoot
  exponent := Elkies28.K28Z013.datum232.exponent
  root0 := Elkies28.K28Z013.datum232.root
  root1 := Elkies28.K28Z013.datum233.root
  root2 := Elkies28.K28Z013.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60649, by decide⟩ ⟨60650, by decide⟩ ⟨60651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143738) = [(60649, 2), (60650, 2), (60651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum232 (mem303 Elkies28.K28Z013.datum232 hm0) ⟨60649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum233 (mem303 Elkies28.K28Z013.datum233 hm1) ⟨60650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum234 (mem303 Elkies28.K28Z013.datum234 hm2) ⟨60651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143738

namespace Row143739
local instance : Fact (Nat.Prime 759181) := ⟨Elkies28.K28Z013.datum237.prime⟩
noncomputable def split : SplitData 759181 where
  t0 := Elkies28.K28Z013.datum237.translatedRoot
  t1 := Elkies28.K28Z013.datum238.translatedRoot
  t2 := Elkies28.K28Z013.datum239.translatedRoot
  exponent := Elkies28.K28Z013.datum237.exponent
  root0 := Elkies28.K28Z013.datum237.root
  root1 := Elkies28.K28Z013.datum238.root
  root2 := Elkies28.K28Z013.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60654, by decide⟩ ⟨60655, by decide⟩ ⟨60656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143739) = [(60654, 2), (60655, 2), (60656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum237 (mem303 Elkies28.K28Z013.datum237 hm0) ⟨60654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum238 (mem303 Elkies28.K28Z013.datum238 hm1) ⟨60655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum239 (mem303 Elkies28.K28Z013.datum239 hm2) ⟨60656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143739

namespace Row143740
local instance : Fact (Nat.Prime 759293) := ⟨Elkies28.K28Z013.datum244.prime⟩
noncomputable def split : SplitData 759293 where
  t0 := Elkies28.K28Z013.datum244.translatedRoot
  t1 := Elkies28.K28Z013.datum245.translatedRoot
  t2 := Elkies28.K28Z013.datum246.translatedRoot
  exponent := Elkies28.K28Z013.datum244.exponent
  root0 := Elkies28.K28Z013.datum244.root
  root1 := Elkies28.K28Z013.datum245.root
  root2 := Elkies28.K28Z013.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60661, by decide⟩ ⟨60662, by decide⟩ ⟨60663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143740) = [(60661, 2), (60662, 2), (60663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum244 (mem303 Elkies28.K28Z013.datum244 hm0) ⟨60661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum245 (mem303 Elkies28.K28Z013.datum245 hm1) ⟨60662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum246 (mem303 Elkies28.K28Z013.datum246 hm2) ⟨60663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143740

namespace Row143741
local instance : Fact (Nat.Prime 759377) := ⟨Elkies28.K28Z013.datum250.prime⟩
noncomputable def split : SplitData 759377 where
  t0 := Elkies28.K28Z013.datum250.translatedRoot
  t1 := Elkies28.K28Z013.datum251.translatedRoot
  t2 := Elkies28.K28Z013.datum252.translatedRoot
  exponent := Elkies28.K28Z013.datum250.exponent
  root0 := Elkies28.K28Z013.datum250.root
  root1 := Elkies28.K28Z013.datum251.root
  root2 := Elkies28.K28Z013.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60667, by decide⟩ ⟨60668, by decide⟩ ⟨60669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143741) = [(60667, 2), (60668, 2), (60669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum250 (mem303 Elkies28.K28Z013.datum250 hm0) ⟨60667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum251 (mem303 Elkies28.K28Z013.datum251 hm1) ⟨60668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum252 (mem303 Elkies28.K28Z013.datum252 hm2) ⟨60669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143741

namespace Row143742
local instance : Fact (Nat.Prime 759401) := ⟨Elkies28.K28Z013.datum254.prime⟩
noncomputable def split : SplitData 759401 where
  t0 := Elkies28.K28Z013.datum254.translatedRoot
  t1 := Elkies28.K28Z013.datum255.translatedRoot
  t2 := Elkies28.K28Z013.datum256.translatedRoot
  exponent := Elkies28.K28Z013.datum254.exponent
  root0 := Elkies28.K28Z013.datum254.root
  root1 := Elkies28.K28Z013.datum255.root
  root2 := Elkies28.K28Z013.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60671, by decide⟩ ⟨60672, by decide⟩ ⟨60673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143742) = [(60671, 2), (60672, 2), (60673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum254 (mem303 Elkies28.K28Z013.datum254 hm0) ⟨60671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum255 (mem303 Elkies28.K28Z013.datum255 hm1) ⟨60672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum256 (mem303 Elkies28.K28Z013.datum256 hm2) ⟨60673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143742

namespace Row143743
local instance : Fact (Nat.Prime 759617) := ⟨Elkies28.K28Z013.datum267.prime⟩
noncomputable def split : SplitData 759617 where
  t0 := Elkies28.K28Z013.datum267.translatedRoot
  t1 := Elkies28.K28Z013.datum268.translatedRoot
  t2 := Elkies28.K28Z013.datum269.translatedRoot
  exponent := Elkies28.K28Z013.datum267.exponent
  root0 := Elkies28.K28Z013.datum267.root
  root1 := Elkies28.K28Z013.datum268.root
  root2 := Elkies28.K28Z013.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60684, by decide⟩ ⟨60685, by decide⟩ ⟨60686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143743) = [(60684, 2), (60685, 2), (60686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum267 (mem303 Elkies28.K28Z013.datum267 hm0) ⟨60684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum268 (mem303 Elkies28.K28Z013.datum268 hm1) ⟨60685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum269 (mem303 Elkies28.K28Z013.datum269 hm2) ⟨60686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143743

namespace Row143744
local instance : Fact (Nat.Prime 759641) := ⟨Elkies28.K28Z013.datum273.prime⟩
noncomputable def split : SplitData 759641 where
  t0 := Elkies28.K28Z013.datum273.translatedRoot
  t1 := Elkies28.K28Z013.datum274.translatedRoot
  t2 := Elkies28.K28Z013.datum275.translatedRoot
  exponent := Elkies28.K28Z013.datum273.exponent
  root0 := Elkies28.K28Z013.datum273.root
  root1 := Elkies28.K28Z013.datum274.root
  root2 := Elkies28.K28Z013.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60690, by decide⟩ ⟨60691, by decide⟩ ⟨60692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143744) = [(60690, 2), (60691, 2), (60692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum273 (mem303 Elkies28.K28Z013.datum273 hm0) ⟨60690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum274 (mem303 Elkies28.K28Z013.datum274 hm1) ⟨60691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum275 (mem303 Elkies28.K28Z013.datum275 hm2) ⟨60692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143744

namespace Row143745
local instance : Fact (Nat.Prime 759653) := ⟨Elkies28.K28Z013.datum276.prime⟩
noncomputable def split : SplitData 759653 where
  t0 := Elkies28.K28Z013.datum276.translatedRoot
  t1 := Elkies28.K28Z013.datum277.translatedRoot
  t2 := Elkies28.K28Z013.datum278.translatedRoot
  exponent := Elkies28.K28Z013.datum276.exponent
  root0 := Elkies28.K28Z013.datum276.root
  root1 := Elkies28.K28Z013.datum277.root
  root2 := Elkies28.K28Z013.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60693, by decide⟩ ⟨60694, by decide⟩ ⟨60695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143745) = [(60693, 2), (60694, 2), (60695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum276 (mem303 Elkies28.K28Z013.datum276 hm0) ⟨60693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum277 (mem303 Elkies28.K28Z013.datum277 hm1) ⟨60694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum278 (mem303 Elkies28.K28Z013.datum278 hm2) ⟨60695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143745

namespace Row143746
local instance : Fact (Nat.Prime 759659) := ⟨Elkies28.K28Z013.datum279.prime⟩
noncomputable def split : SplitData 759659 where
  t0 := Elkies28.K28Z013.datum279.translatedRoot
  t1 := Elkies28.K28Z013.datum280.translatedRoot
  t2 := Elkies28.K28Z013.datum281.translatedRoot
  exponent := Elkies28.K28Z013.datum279.exponent
  root0 := Elkies28.K28Z013.datum279.root
  root1 := Elkies28.K28Z013.datum280.root
  root2 := Elkies28.K28Z013.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60696, by decide⟩ ⟨60697, by decide⟩ ⟨60698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143746) = [(60696, 2), (60697, 2), (60698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum279 (mem303 Elkies28.K28Z013.datum279 hm0) ⟨60696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum280 (mem303 Elkies28.K28Z013.datum280 hm1) ⟨60697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum281 (mem303 Elkies28.K28Z013.datum281 hm2) ⟨60698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143746

namespace Row143747
local instance : Fact (Nat.Prime 759701) := ⟨Elkies28.K28Z013.datum284.prime⟩
noncomputable def split : SplitData 759701 where
  t0 := Elkies28.K28Z013.datum284.translatedRoot
  t1 := Elkies28.K28Z013.datum285.translatedRoot
  t2 := Elkies28.K28Z013.datum286.translatedRoot
  exponent := Elkies28.K28Z013.datum284.exponent
  root0 := Elkies28.K28Z013.datum284.root
  root1 := Elkies28.K28Z013.datum285.root
  root2 := Elkies28.K28Z013.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60701, by decide⟩ ⟨60702, by decide⟩ ⟨60703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143747) = [(60701, 2), (60702, 2), (60703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum284 (mem303 Elkies28.K28Z013.datum284 hm0) ⟨60701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum285 (mem303 Elkies28.K28Z013.datum285 hm1) ⟨60702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum286 (mem303 Elkies28.K28Z013.datum286 hm2) ⟨60703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143747

def part000 : List (Fin 149155) := [rowFin 143648, rowFin 143649, rowFin 143650, rowFin 143651, rowFin 143652, rowFin 143653, rowFin 143654, rowFin 143655, rowFin 143656, rowFin 143657]

def part001 : List (Fin 149155) := [rowFin 143658, rowFin 143659, rowFin 143660, rowFin 143661, rowFin 143662, rowFin 143663, rowFin 143664, rowFin 143665, rowFin 143666, rowFin 143667]

def part002 : List (Fin 149155) := [rowFin 143668, rowFin 143669, rowFin 143670, rowFin 143671, rowFin 143672, rowFin 143673, rowFin 143674, rowFin 143675, rowFin 143676, rowFin 143677]

def part003 : List (Fin 149155) := [rowFin 143678, rowFin 143679, rowFin 143680, rowFin 143681, rowFin 143682, rowFin 143683, rowFin 143684, rowFin 143685, rowFin 143686, rowFin 143687]

def part004 : List (Fin 149155) := [rowFin 143688, rowFin 143689, rowFin 143690, rowFin 143691, rowFin 143692, rowFin 143693, rowFin 143694, rowFin 143695, rowFin 143696, rowFin 143697]

def part005 : List (Fin 149155) := [rowFin 143698, rowFin 143699, rowFin 143700, rowFin 143701, rowFin 143702, rowFin 143703, rowFin 143704, rowFin 143705, rowFin 143706, rowFin 143707]

def part006 : List (Fin 149155) := [rowFin 143708, rowFin 143709, rowFin 143710, rowFin 143711, rowFin 143712, rowFin 143713, rowFin 143714, rowFin 143715, rowFin 143716, rowFin 143717]

def part007 : List (Fin 149155) := [rowFin 143718, rowFin 143719, rowFin 143720, rowFin 143721, rowFin 143722, rowFin 143723, rowFin 143724, rowFin 143725, rowFin 143726, rowFin 143727]

def part008 : List (Fin 149155) := [rowFin 143728, rowFin 143729, rowFin 143730, rowFin 143731, rowFin 143732, rowFin 143733, rowFin 143734, rowFin 143735, rowFin 143736, rowFin 143737]

def part009 : List (Fin 149155) := [rowFin 143738, rowFin 143739, rowFin 143740, rowFin 143741, rowFin 143742, rowFin 143743, rowFin 143744, rowFin 143745, rowFin 143746, rowFin 143747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143648.done (And.intro Row143649.done (And.intro Row143650.done (And.intro Row143651.done (And.intro Row143652.done (And.intro Row143653.done (And.intro Row143654.done (And.intro Row143655.done (And.intro Row143656.done (Row143657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143658.done (And.intro Row143659.done (And.intro Row143660.done (And.intro Row143661.done (And.intro Row143662.done (And.intro Row143663.done (And.intro Row143664.done (And.intro Row143665.done (And.intro Row143666.done (Row143667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143668.done (And.intro Row143669.done (And.intro Row143670.done (And.intro Row143671.done (And.intro Row143672.done (And.intro Row143673.done (And.intro Row143674.done (And.intro Row143675.done (And.intro Row143676.done (Row143677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143678.done (And.intro Row143679.done (And.intro Row143680.done (And.intro Row143681.done (And.intro Row143682.done (And.intro Row143683.done (And.intro Row143684.done (And.intro Row143685.done (And.intro Row143686.done (Row143687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143688.done (And.intro Row143689.done (And.intro Row143690.done (And.intro Row143691.done (And.intro Row143692.done (And.intro Row143693.done (And.intro Row143694.done (And.intro Row143695.done (And.intro Row143696.done (Row143697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143698.done (And.intro Row143699.done (And.intro Row143700.done (And.intro Row143701.done (And.intro Row143702.done (And.intro Row143703.done (And.intro Row143704.done (And.intro Row143705.done (And.intro Row143706.done (Row143707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143708.done (And.intro Row143709.done (And.intro Row143710.done (And.intro Row143711.done (And.intro Row143712.done (And.intro Row143713.done (And.intro Row143714.done (And.intro Row143715.done (And.intro Row143716.done (Row143717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143718.done (And.intro Row143719.done (And.intro Row143720.done (And.intro Row143721.done (And.intro Row143722.done (And.intro Row143723.done (And.intro Row143724.done (And.intro Row143725.done (And.intro Row143726.done (Row143727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143728.done (And.intro Row143729.done (And.intro Row143730.done (And.intro Row143731.done (And.intro Row143732.done (And.intro Row143733.done (And.intro Row143734.done (And.intro Row143735.done (And.intro Row143736.done (Row143737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143738.done (And.intro Row143739.done (And.intro Row143740.done (And.intro Row143741.done (And.intro Row143742.done (And.intro Row143743.done (And.intro Row143744.done (And.intro Row143745.done (And.intro Row143746.done (Row143747.done)))))))))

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
end Elkies28.ScalarShards.G101
