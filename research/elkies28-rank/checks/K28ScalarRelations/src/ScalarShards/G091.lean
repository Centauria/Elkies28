import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z006
import roots.K28Z007

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G091
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem270 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C270.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem271 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C271.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

private lemma mem272 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C272.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem273 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C273.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row142648
local instance : Fact (Nat.Prime 669121) := ⟨Elkies28.K28Z006.datum635.prime⟩
noncomputable def split : SplitData 669121 where
  t0 := Elkies28.K28Z006.datum635.translatedRoot
  t1 := Elkies28.K28Z006.datum636.translatedRoot
  t2 := Elkies28.K28Z006.datum637.translatedRoot
  exponent := Elkies28.K28Z006.datum635.exponent
  root0 := Elkies28.K28Z006.datum635.root
  root1 := Elkies28.K28Z006.datum636.root
  root2 := Elkies28.K28Z006.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54052, by decide⟩ ⟨54053, by decide⟩ ⟨54054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142648) = [(54052, 2), (54053, 2), (54054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum635 (mem270 Elkies28.K28Z006.datum635 hm0) ⟨54052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum636 (mem270 Elkies28.K28Z006.datum636 hm1) ⟨54053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum637 (mem270 Elkies28.K28Z006.datum637 hm2) ⟨54054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142648

namespace Row142649
local instance : Fact (Nat.Prime 669329) := ⟨Elkies28.K28Z006.datum647.prime⟩
noncomputable def split : SplitData 669329 where
  t0 := Elkies28.K28Z006.datum647.translatedRoot
  t1 := Elkies28.K28Z006.datum648.translatedRoot
  t2 := Elkies28.K28Z006.datum649.translatedRoot
  exponent := Elkies28.K28Z006.datum647.exponent
  root0 := Elkies28.K28Z006.datum647.root
  root1 := Elkies28.K28Z006.datum648.root
  root2 := Elkies28.K28Z006.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54064, by decide⟩ ⟨54065, by decide⟩ ⟨54066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142649) = [(54064, 2), (54065, 2), (54066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum647 (mem270 Elkies28.K28Z006.datum647 hm0) ⟨54064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum648 (mem270 Elkies28.K28Z006.datum648 hm1) ⟨54065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum649 (mem270 Elkies28.K28Z006.datum649 hm2) ⟨54066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142649

namespace Row142650
local instance : Fact (Nat.Prime 669359) := ⟨Elkies28.K28Z006.datum650.prime⟩
noncomputable def split : SplitData 669359 where
  t0 := Elkies28.K28Z006.datum650.translatedRoot
  t1 := Elkies28.K28Z006.datum651.translatedRoot
  t2 := Elkies28.K28Z006.datum652.translatedRoot
  exponent := Elkies28.K28Z006.datum650.exponent
  root0 := Elkies28.K28Z006.datum650.root
  root1 := Elkies28.K28Z006.datum651.root
  root2 := Elkies28.K28Z006.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54067, by decide⟩ ⟨54068, by decide⟩ ⟨54069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142650) = [(54067, 2), (54068, 2), (54069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum650 (mem270 Elkies28.K28Z006.datum650 hm0) ⟨54067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum651 (mem270 Elkies28.K28Z006.datum651 hm1) ⟨54068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum652 (mem270 Elkies28.K28Z006.datum652 hm2) ⟨54069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142650

namespace Row142651
local instance : Fact (Nat.Prime 669419) := ⟨Elkies28.K28Z006.datum657.prime⟩
noncomputable def split : SplitData 669419 where
  t0 := Elkies28.K28Z006.datum657.translatedRoot
  t1 := Elkies28.K28Z006.datum658.translatedRoot
  t2 := Elkies28.K28Z006.datum659.translatedRoot
  exponent := Elkies28.K28Z006.datum657.exponent
  root0 := Elkies28.K28Z006.datum657.root
  root1 := Elkies28.K28Z006.datum658.root
  root2 := Elkies28.K28Z006.datum659.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54074, by decide⟩ ⟨54075, by decide⟩ ⟨54076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142651) = [(54074, 2), (54075, 2), (54076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum657 (mem270 Elkies28.K28Z006.datum657 hm0) ⟨54074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum658 (mem270 Elkies28.K28Z006.datum658 hm1) ⟨54075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum659 (mem270 Elkies28.K28Z006.datum659 hm2) ⟨54076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142651

namespace Row142652
local instance : Fact (Nat.Prime 669437) := ⟨Elkies28.K28Z006.datum661.prime⟩
noncomputable def split : SplitData 669437 where
  t0 := Elkies28.K28Z006.datum661.translatedRoot
  t1 := Elkies28.K28Z006.datum662.translatedRoot
  t2 := Elkies28.K28Z006.datum663.translatedRoot
  exponent := Elkies28.K28Z006.datum661.exponent
  root0 := Elkies28.K28Z006.datum661.root
  root1 := Elkies28.K28Z006.datum662.root
  root2 := Elkies28.K28Z006.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54078, by decide⟩ ⟨54079, by decide⟩ ⟨54080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142652) = [(54078, 2), (54079, 2), (54080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum661 (mem270 Elkies28.K28Z006.datum661 hm0) ⟨54078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum662 (mem270 Elkies28.K28Z006.datum662 hm1) ⟨54079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum663 (mem270 Elkies28.K28Z006.datum663 hm2) ⟨54080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142652

namespace Row142653
local instance : Fact (Nat.Prime 669577) := ⟨Elkies28.K28Z006.datum669.prime⟩
noncomputable def split : SplitData 669577 where
  t0 := Elkies28.K28Z006.datum669.translatedRoot
  t1 := Elkies28.K28Z006.datum670.translatedRoot
  t2 := Elkies28.K28Z006.datum671.translatedRoot
  exponent := Elkies28.K28Z006.datum669.exponent
  root0 := Elkies28.K28Z006.datum669.root
  root1 := Elkies28.K28Z006.datum670.root
  root2 := Elkies28.K28Z006.datum671.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54086, by decide⟩ ⟨54087, by decide⟩ ⟨54088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142653) = [(54086, 2), (54087, 2), (54088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum669 (mem270 Elkies28.K28Z006.datum669 hm0) ⟨54086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum670 (mem270 Elkies28.K28Z006.datum670 hm1) ⟨54087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum671 (mem270 Elkies28.K28Z006.datum671 hm2) ⟨54088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142653

namespace Row142654
local instance : Fact (Nat.Prime 669659) := ⟨Elkies28.K28Z006.datum675.prime⟩
noncomputable def split : SplitData 669659 where
  t0 := Elkies28.K28Z006.datum675.translatedRoot
  t1 := Elkies28.K28Z006.datum676.translatedRoot
  t2 := Elkies28.K28Z006.datum677.translatedRoot
  exponent := Elkies28.K28Z006.datum675.exponent
  root0 := Elkies28.K28Z006.datum675.root
  root1 := Elkies28.K28Z006.datum676.root
  root2 := Elkies28.K28Z006.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54092, by decide⟩ ⟨54093, by decide⟩ ⟨54094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142654) = [(54092, 2), (54093, 2), (54094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum675 (mem270 Elkies28.K28Z006.datum675 hm0) ⟨54092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum676 (mem270 Elkies28.K28Z006.datum676 hm1) ⟨54093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum677 (mem270 Elkies28.K28Z006.datum677 hm2) ⟨54094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142654

namespace Row142655
local instance : Fact (Nat.Prime 669869) := ⟨Elkies28.K28Z006.datum690.prime⟩
noncomputable def split : SplitData 669869 where
  t0 := Elkies28.K28Z006.datum690.translatedRoot
  t1 := Elkies28.K28Z006.datum691.translatedRoot
  t2 := Elkies28.K28Z006.datum692.translatedRoot
  exponent := Elkies28.K28Z006.datum690.exponent
  root0 := Elkies28.K28Z006.datum690.root
  root1 := Elkies28.K28Z006.datum691.root
  root2 := Elkies28.K28Z006.datum692.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54107, by decide⟩ ⟨54108, by decide⟩ ⟨54109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142655) = [(54107, 2), (54108, 2), (54109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum690 (mem270 Elkies28.K28Z006.datum690 hm0) ⟨54107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum691 (mem270 Elkies28.K28Z006.datum691 hm1) ⟨54108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum692 (mem270 Elkies28.K28Z006.datum692 hm2) ⟨54109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142655

namespace Row142656
local instance : Fact (Nat.Prime 669901) := ⟨Elkies28.K28Z006.datum693.prime⟩
noncomputable def split : SplitData 669901 where
  t0 := Elkies28.K28Z006.datum693.translatedRoot
  t1 := Elkies28.K28Z006.datum694.translatedRoot
  t2 := Elkies28.K28Z006.datum695.translatedRoot
  exponent := Elkies28.K28Z006.datum693.exponent
  root0 := Elkies28.K28Z006.datum693.root
  root1 := Elkies28.K28Z006.datum694.root
  root2 := Elkies28.K28Z006.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54110, by decide⟩ ⟨54111, by decide⟩ ⟨54112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142656) = [(54110, 2), (54111, 2), (54112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum693 (mem270 Elkies28.K28Z006.datum693 hm0) ⟨54110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum694 (mem270 Elkies28.K28Z006.datum694 hm1) ⟨54111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum695 (mem270 Elkies28.K28Z006.datum695 hm2) ⟨54112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142656

namespace Row142657
local instance : Fact (Nat.Prime 669937) := ⟨Elkies28.K28Z006.datum699.prime⟩
noncomputable def split : SplitData 669937 where
  t0 := Elkies28.K28Z006.datum699.translatedRoot
  t1 := Elkies28.K28Z006.datum700.translatedRoot
  t2 := Elkies28.K28Z006.datum701.translatedRoot
  exponent := Elkies28.K28Z006.datum699.exponent
  root0 := Elkies28.K28Z006.datum699.root
  root1 := Elkies28.K28Z006.datum700.root
  root2 := Elkies28.K28Z006.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54116, by decide⟩ ⟨54117, by decide⟩ ⟨54118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142657) = [(54116, 2), (54117, 2), (54118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum699 (mem270 Elkies28.K28Z006.datum699 hm0) ⟨54116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum700 (mem270 Elkies28.K28Z006.datum700 hm1) ⟨54117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum701 (mem270 Elkies28.K28Z006.datum701 hm2) ⟨54118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142657

namespace Row142658
local instance : Fact (Nat.Prime 669943) := ⟨Elkies28.K28Z006.datum702.prime⟩
noncomputable def split : SplitData 669943 where
  t0 := Elkies28.K28Z006.datum702.translatedRoot
  t1 := Elkies28.K28Z006.datum703.translatedRoot
  t2 := Elkies28.K28Z006.datum704.translatedRoot
  exponent := Elkies28.K28Z006.datum702.exponent
  root0 := Elkies28.K28Z006.datum702.root
  root1 := Elkies28.K28Z006.datum703.root
  root2 := Elkies28.K28Z006.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54119, by decide⟩ ⟨54120, by decide⟩ ⟨54121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142658) = [(54119, 2), (54120, 2), (54121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum702 (mem270 Elkies28.K28Z006.datum702 hm0) ⟨54119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum703 (mem270 Elkies28.K28Z006.datum703 hm1) ⟨54120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum704 (mem270 Elkies28.K28Z006.datum704 hm2) ⟨54121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142658

namespace Row142659
local instance : Fact (Nat.Prime 670001) := ⟨Elkies28.K28Z006.datum705.prime⟩
noncomputable def split : SplitData 670001 where
  t0 := Elkies28.K28Z006.datum705.translatedRoot
  t1 := Elkies28.K28Z006.datum706.translatedRoot
  t2 := Elkies28.K28Z006.datum707.translatedRoot
  exponent := Elkies28.K28Z006.datum705.exponent
  root0 := Elkies28.K28Z006.datum705.root
  root1 := Elkies28.K28Z006.datum706.root
  root2 := Elkies28.K28Z006.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54122, by decide⟩ ⟨54123, by decide⟩ ⟨54124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142659) = [(54122, 2), (54123, 2), (54124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum705 (mem270 Elkies28.K28Z006.datum705 hm0) ⟨54122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum706 (mem270 Elkies28.K28Z006.datum706 hm1) ⟨54123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum707 (mem270 Elkies28.K28Z006.datum707 hm2) ⟨54124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142659

namespace Row142660
local instance : Fact (Nat.Prime 670031) := ⟨Elkies28.K28Z006.datum708.prime⟩
noncomputable def split : SplitData 670031 where
  t0 := Elkies28.K28Z006.datum708.translatedRoot
  t1 := Elkies28.K28Z006.datum709.translatedRoot
  t2 := Elkies28.K28Z006.datum710.translatedRoot
  exponent := Elkies28.K28Z006.datum708.exponent
  root0 := Elkies28.K28Z006.datum708.root
  root1 := Elkies28.K28Z006.datum709.root
  root2 := Elkies28.K28Z006.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54125, by decide⟩ ⟨54126, by decide⟩ ⟨54127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142660) = [(54125, 2), (54126, 2), (54127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum708 (mem270 Elkies28.K28Z006.datum708 hm0) ⟨54125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum709 (mem270 Elkies28.K28Z006.datum709 hm1) ⟨54126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum710 (mem270 Elkies28.K28Z006.datum710 hm2) ⟨54127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142660

namespace Row142661
local instance : Fact (Nat.Prime 670231) := ⟨Elkies28.K28Z006.datum722.prime⟩
noncomputable def split : SplitData 670231 where
  t0 := Elkies28.K28Z006.datum722.translatedRoot
  t1 := Elkies28.K28Z006.datum723.translatedRoot
  t2 := Elkies28.K28Z006.datum724.translatedRoot
  exponent := Elkies28.K28Z006.datum722.exponent
  root0 := Elkies28.K28Z006.datum722.root
  root1 := Elkies28.K28Z006.datum723.root
  root2 := Elkies28.K28Z006.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54139, by decide⟩ ⟨54140, by decide⟩ ⟨54141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142661) = [(54139, 2), (54140, 2), (54141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum722 (mem270 Elkies28.K28Z006.datum722 hm0) ⟨54139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum723 (mem270 Elkies28.K28Z006.datum723 hm1) ⟨54140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum724 (mem270 Elkies28.K28Z006.datum724 hm2) ⟨54141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142661

namespace Row142662
local instance : Fact (Nat.Prime 670379) := ⟨Elkies28.K28Z006.datum733.prime⟩
noncomputable def split : SplitData 670379 where
  t0 := Elkies28.K28Z006.datum733.translatedRoot
  t1 := Elkies28.K28Z006.datum734.translatedRoot
  t2 := Elkies28.K28Z006.datum735.translatedRoot
  exponent := Elkies28.K28Z006.datum733.exponent
  root0 := Elkies28.K28Z006.datum733.root
  root1 := Elkies28.K28Z006.datum734.root
  root2 := Elkies28.K28Z006.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54150, by decide⟩ ⟨54151, by decide⟩ ⟨54152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142662) = [(54150, 2), (54151, 2), (54152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum733 (mem270 Elkies28.K28Z006.datum733 hm0) ⟨54150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum734 (mem270 Elkies28.K28Z006.datum734 hm1) ⟨54151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum735 (mem270 Elkies28.K28Z006.datum735 hm2) ⟨54152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142662

namespace Row142663
local instance : Fact (Nat.Prime 670541) := ⟨Elkies28.K28Z006.datum743.prime⟩
noncomputable def split : SplitData 670541 where
  t0 := Elkies28.K28Z006.datum743.translatedRoot
  t1 := Elkies28.K28Z006.datum744.translatedRoot
  t2 := Elkies28.K28Z006.datum745.translatedRoot
  exponent := Elkies28.K28Z006.datum743.exponent
  root0 := Elkies28.K28Z006.datum743.root
  root1 := Elkies28.K28Z006.datum744.root
  root2 := Elkies28.K28Z006.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54160, by decide⟩ ⟨54161, by decide⟩ ⟨54162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142663) = [(54160, 2), (54161, 2), (54162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum743 (mem270 Elkies28.K28Z006.datum743 hm0) ⟨54160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum744 (mem270 Elkies28.K28Z006.datum744 hm1) ⟨54161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum745 (mem270 Elkies28.K28Z006.datum745 hm2) ⟨54162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142663

namespace Row142664
local instance : Fact (Nat.Prime 670577) := ⟨Elkies28.K28Z006.datum748.prime⟩
noncomputable def split : SplitData 670577 where
  t0 := Elkies28.K28Z006.datum748.translatedRoot
  t1 := Elkies28.K28Z006.datum749.translatedRoot
  t2 := Elkies28.K28Z006.datum750.translatedRoot
  exponent := Elkies28.K28Z006.datum748.exponent
  root0 := Elkies28.K28Z006.datum748.root
  root1 := Elkies28.K28Z006.datum749.root
  root2 := Elkies28.K28Z006.datum750.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54165, by decide⟩ ⟨54166, by decide⟩ ⟨54167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142664) = [(54165, 2), (54166, 2), (54167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum748 (mem270 Elkies28.K28Z006.datum748 hm0) ⟨54165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum749 (mem270 Elkies28.K28Z006.datum749 hm1) ⟨54166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum750 (mem270 Elkies28.K28Z006.datum750 hm2) ⟨54167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142664

namespace Row142665
local instance : Fact (Nat.Prime 670711) := ⟨Elkies28.K28Z006.datum757.prime⟩
noncomputable def split : SplitData 670711 where
  t0 := Elkies28.K28Z006.datum757.translatedRoot
  t1 := Elkies28.K28Z006.datum758.translatedRoot
  t2 := Elkies28.K28Z006.datum759.translatedRoot
  exponent := Elkies28.K28Z006.datum757.exponent
  root0 := Elkies28.K28Z006.datum757.root
  root1 := Elkies28.K28Z006.datum758.root
  root2 := Elkies28.K28Z006.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54174, by decide⟩ ⟨54175, by decide⟩ ⟨54176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142665) = [(54174, 2), (54175, 2), (54176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum757 (mem270 Elkies28.K28Z006.datum757 hm0) ⟨54174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum758 (mem270 Elkies28.K28Z006.datum758 hm1) ⟨54175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum759 (mem270 Elkies28.K28Z006.datum759 hm2) ⟨54176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142665

namespace Row142666
local instance : Fact (Nat.Prime 670811) := ⟨Elkies28.K28Z006.datum761.prime⟩
noncomputable def split : SplitData 670811 where
  t0 := Elkies28.K28Z006.datum761.translatedRoot
  t1 := Elkies28.K28Z006.datum762.translatedRoot
  t2 := Elkies28.K28Z006.datum763.translatedRoot
  exponent := Elkies28.K28Z006.datum761.exponent
  root0 := Elkies28.K28Z006.datum761.root
  root1 := Elkies28.K28Z006.datum762.root
  root2 := Elkies28.K28Z006.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54178, by decide⟩ ⟨54179, by decide⟩ ⟨54180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142666) = [(54178, 2), (54179, 2), (54180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum761 (mem270 Elkies28.K28Z006.datum761 hm0) ⟨54178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum762 (mem270 Elkies28.K28Z006.datum762 hm1) ⟨54179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum763 (mem270 Elkies28.K28Z006.datum763 hm2) ⟨54180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142666

namespace Row142667
local instance : Fact (Nat.Prime 670931) := ⟨Elkies28.K28Z006.datum769.prime⟩
noncomputable def split : SplitData 670931 where
  t0 := Elkies28.K28Z006.datum769.translatedRoot
  t1 := Elkies28.K28Z006.datum770.translatedRoot
  t2 := Elkies28.K28Z006.datum771.translatedRoot
  exponent := Elkies28.K28Z006.datum769.exponent
  root0 := Elkies28.K28Z006.datum769.root
  root1 := Elkies28.K28Z006.datum770.root
  root2 := Elkies28.K28Z006.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54186, by decide⟩ ⟨54187, by decide⟩ ⟨54188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142667) = [(54186, 2), (54187, 2), (54188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum769 (mem270 Elkies28.K28Z006.datum769 hm0) ⟨54186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum770 (mem270 Elkies28.K28Z006.datum770 hm1) ⟨54187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum771 (mem270 Elkies28.K28Z006.datum771 hm2) ⟨54188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142667

namespace Row142668
local instance : Fact (Nat.Prime 670991) := ⟨Elkies28.K28Z006.datum773.prime⟩
noncomputable def split : SplitData 670991 where
  t0 := Elkies28.K28Z006.datum773.translatedRoot
  t1 := Elkies28.K28Z006.datum774.translatedRoot
  t2 := Elkies28.K28Z006.datum775.translatedRoot
  exponent := Elkies28.K28Z006.datum773.exponent
  root0 := Elkies28.K28Z006.datum773.root
  root1 := Elkies28.K28Z006.datum774.root
  root2 := Elkies28.K28Z006.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54190, by decide⟩ ⟨54191, by decide⟩ ⟨54192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142668) = [(54190, 2), (54191, 2), (54192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum773 (mem270 Elkies28.K28Z006.datum773 hm0) ⟨54190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum774 (mem270 Elkies28.K28Z006.datum774 hm1) ⟨54191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum775 (mem270 Elkies28.K28Z006.datum775 hm2) ⟨54192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142668

namespace Row142669
local instance : Fact (Nat.Prime 671219) := ⟨Elkies28.K28Z006.datum782.prime⟩
noncomputable def split : SplitData 671219 where
  t0 := Elkies28.K28Z006.datum782.translatedRoot
  t1 := Elkies28.K28Z006.datum783.translatedRoot
  t2 := Elkies28.K28Z006.datum784.translatedRoot
  exponent := Elkies28.K28Z006.datum782.exponent
  root0 := Elkies28.K28Z006.datum782.root
  root1 := Elkies28.K28Z006.datum783.root
  root2 := Elkies28.K28Z006.datum784.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54199, by decide⟩ ⟨54200, by decide⟩ ⟨54201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142669) = [(54199, 2), (54200, 2), (54201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum782 (mem270 Elkies28.K28Z006.datum782 hm0) ⟨54199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum783 (mem271 Elkies28.K28Z006.datum783 hm1) ⟨54200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum784 (mem271 Elkies28.K28Z006.datum784 hm2) ⟨54201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142669

namespace Row142670
local instance : Fact (Nat.Prime 671233) := ⟨Elkies28.K28Z006.datum785.prime⟩
noncomputable def split : SplitData 671233 where
  t0 := Elkies28.K28Z006.datum785.translatedRoot
  t1 := Elkies28.K28Z006.datum786.translatedRoot
  t2 := Elkies28.K28Z006.datum787.translatedRoot
  exponent := Elkies28.K28Z006.datum785.exponent
  root0 := Elkies28.K28Z006.datum785.root
  root1 := Elkies28.K28Z006.datum786.root
  root2 := Elkies28.K28Z006.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54202, by decide⟩ ⟨54203, by decide⟩ ⟨54204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142670) = [(54202, 2), (54203, 2), (54204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum785 (mem271 Elkies28.K28Z006.datum785 hm0) ⟨54202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum786 (mem271 Elkies28.K28Z006.datum786 hm1) ⟨54203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum787 (mem271 Elkies28.K28Z006.datum787 hm2) ⟨54204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142670

namespace Row142671
local instance : Fact (Nat.Prime 671303) := ⟨Elkies28.K28Z006.datum791.prime⟩
noncomputable def split : SplitData 671303 where
  t0 := Elkies28.K28Z006.datum791.translatedRoot
  t1 := Elkies28.K28Z006.datum792.translatedRoot
  t2 := Elkies28.K28Z006.datum793.translatedRoot
  exponent := Elkies28.K28Z006.datum791.exponent
  root0 := Elkies28.K28Z006.datum791.root
  root1 := Elkies28.K28Z006.datum792.root
  root2 := Elkies28.K28Z006.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54208, by decide⟩ ⟨54209, by decide⟩ ⟨54210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142671) = [(54208, 2), (54209, 2), (54210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum791 (mem271 Elkies28.K28Z006.datum791 hm0) ⟨54208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum792 (mem271 Elkies28.K28Z006.datum792 hm1) ⟨54209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum793 (mem271 Elkies28.K28Z006.datum793 hm2) ⟨54210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142671

namespace Row142672
local instance : Fact (Nat.Prime 671417) := ⟨Elkies28.K28Z006.datum801.prime⟩
noncomputable def split : SplitData 671417 where
  t0 := Elkies28.K28Z006.datum801.translatedRoot
  t1 := Elkies28.K28Z006.datum802.translatedRoot
  t2 := Elkies28.K28Z006.datum803.translatedRoot
  exponent := Elkies28.K28Z006.datum801.exponent
  root0 := Elkies28.K28Z006.datum801.root
  root1 := Elkies28.K28Z006.datum802.root
  root2 := Elkies28.K28Z006.datum803.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54218, by decide⟩ ⟨54219, by decide⟩ ⟨54220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142672) = [(54218, 2), (54219, 2), (54220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum801 (mem271 Elkies28.K28Z006.datum801 hm0) ⟨54218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum802 (mem271 Elkies28.K28Z006.datum802 hm1) ⟨54219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum803 (mem271 Elkies28.K28Z006.datum803 hm2) ⟨54220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142672

namespace Row142673
local instance : Fact (Nat.Prime 671519) := ⟨Elkies28.K28Z006.datum807.prime⟩
noncomputable def split : SplitData 671519 where
  t0 := Elkies28.K28Z006.datum807.translatedRoot
  t1 := Elkies28.K28Z006.datum808.translatedRoot
  t2 := Elkies28.K28Z006.datum809.translatedRoot
  exponent := Elkies28.K28Z006.datum807.exponent
  root0 := Elkies28.K28Z006.datum807.root
  root1 := Elkies28.K28Z006.datum808.root
  root2 := Elkies28.K28Z006.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54224, by decide⟩ ⟨54225, by decide⟩ ⟨54226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142673) = [(54224, 2), (54225, 2), (54226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum807 (mem271 Elkies28.K28Z006.datum807 hm0) ⟨54224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum808 (mem271 Elkies28.K28Z006.datum808 hm1) ⟨54225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum809 (mem271 Elkies28.K28Z006.datum809 hm2) ⟨54226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142673

namespace Row142674
local instance : Fact (Nat.Prime 671701) := ⟨Elkies28.K28Z006.datum818.prime⟩
noncomputable def split : SplitData 671701 where
  t0 := Elkies28.K28Z006.datum818.translatedRoot
  t1 := Elkies28.K28Z006.datum819.translatedRoot
  t2 := Elkies28.K28Z006.datum820.translatedRoot
  exponent := Elkies28.K28Z006.datum818.exponent
  root0 := Elkies28.K28Z006.datum818.root
  root1 := Elkies28.K28Z006.datum819.root
  root2 := Elkies28.K28Z006.datum820.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54235, by decide⟩ ⟨54236, by decide⟩ ⟨54237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142674) = [(54235, 2), (54236, 2), (54237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum818 (mem271 Elkies28.K28Z006.datum818 hm0) ⟨54235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum819 (mem271 Elkies28.K28Z006.datum819 hm1) ⟨54236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum820 (mem271 Elkies28.K28Z006.datum820 hm2) ⟨54237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142674

namespace Row142675
local instance : Fact (Nat.Prime 671917) := ⟨Elkies28.K28Z006.datum830.prime⟩
noncomputable def split : SplitData 671917 where
  t0 := Elkies28.K28Z006.datum830.translatedRoot
  t1 := Elkies28.K28Z006.datum831.translatedRoot
  t2 := Elkies28.K28Z006.datum832.translatedRoot
  exponent := Elkies28.K28Z006.datum830.exponent
  root0 := Elkies28.K28Z006.datum830.root
  root1 := Elkies28.K28Z006.datum831.root
  root2 := Elkies28.K28Z006.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54247, by decide⟩ ⟨54248, by decide⟩ ⟨54249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142675) = [(54247, 2), (54248, 2), (54249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum830 (mem271 Elkies28.K28Z006.datum830 hm0) ⟨54247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum831 (mem271 Elkies28.K28Z006.datum831 hm1) ⟨54248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum832 (mem271 Elkies28.K28Z006.datum832 hm2) ⟨54249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142675

namespace Row142676
local instance : Fact (Nat.Prime 671939) := ⟨Elkies28.K28Z006.datum835.prime⟩
noncomputable def split : SplitData 671939 where
  t0 := Elkies28.K28Z006.datum835.translatedRoot
  t1 := Elkies28.K28Z006.datum836.translatedRoot
  t2 := Elkies28.K28Z006.datum837.translatedRoot
  exponent := Elkies28.K28Z006.datum835.exponent
  root0 := Elkies28.K28Z006.datum835.root
  root1 := Elkies28.K28Z006.datum836.root
  root2 := Elkies28.K28Z006.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54252, by decide⟩ ⟨54253, by decide⟩ ⟨54254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142676) = [(54252, 2), (54253, 2), (54254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum835 (mem271 Elkies28.K28Z006.datum835 hm0) ⟨54252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum836 (mem271 Elkies28.K28Z006.datum836 hm1) ⟨54253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum837 (mem271 Elkies28.K28Z006.datum837 hm2) ⟨54254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142676

namespace Row142677
local instance : Fact (Nat.Prime 671941) := ⟨Elkies28.K28Z006.datum838.prime⟩
noncomputable def split : SplitData 671941 where
  t0 := Elkies28.K28Z006.datum838.translatedRoot
  t1 := Elkies28.K28Z006.datum839.translatedRoot
  t2 := Elkies28.K28Z006.datum840.translatedRoot
  exponent := Elkies28.K28Z006.datum838.exponent
  root0 := Elkies28.K28Z006.datum838.root
  root1 := Elkies28.K28Z006.datum839.root
  root2 := Elkies28.K28Z006.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54255, by decide⟩ ⟨54256, by decide⟩ ⟨54257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142677) = [(54255, 2), (54256, 2), (54257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum838 (mem271 Elkies28.K28Z006.datum838 hm0) ⟨54255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum839 (mem271 Elkies28.K28Z006.datum839 hm1) ⟨54256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum840 (mem271 Elkies28.K28Z006.datum840 hm2) ⟨54257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142677

namespace Row142678
local instance : Fact (Nat.Prime 672107) := ⟨Elkies28.K28Z006.datum851.prime⟩
noncomputable def split : SplitData 672107 where
  t0 := Elkies28.K28Z006.datum851.translatedRoot
  t1 := Elkies28.K28Z006.datum852.translatedRoot
  t2 := Elkies28.K28Z006.datum853.translatedRoot
  exponent := Elkies28.K28Z006.datum851.exponent
  root0 := Elkies28.K28Z006.datum851.root
  root1 := Elkies28.K28Z006.datum852.root
  root2 := Elkies28.K28Z006.datum853.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54268, by decide⟩ ⟨54269, by decide⟩ ⟨54270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142678) = [(54268, 2), (54269, 2), (54270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum851 (mem271 Elkies28.K28Z006.datum851 hm0) ⟨54268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum852 (mem271 Elkies28.K28Z006.datum852 hm1) ⟨54269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum853 (mem271 Elkies28.K28Z006.datum853 hm2) ⟨54270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142678

namespace Row142679
local instance : Fact (Nat.Prime 672127) := ⟨Elkies28.K28Z006.datum854.prime⟩
noncomputable def split : SplitData 672127 where
  t0 := Elkies28.K28Z006.datum854.translatedRoot
  t1 := Elkies28.K28Z006.datum855.translatedRoot
  t2 := Elkies28.K28Z006.datum856.translatedRoot
  exponent := Elkies28.K28Z006.datum854.exponent
  root0 := Elkies28.K28Z006.datum854.root
  root1 := Elkies28.K28Z006.datum855.root
  root2 := Elkies28.K28Z006.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54271, by decide⟩ ⟨54272, by decide⟩ ⟨54273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142679) = [(54271, 2), (54272, 2), (54273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum854 (mem271 Elkies28.K28Z006.datum854 hm0) ⟨54271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum855 (mem271 Elkies28.K28Z006.datum855 hm1) ⟨54272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum856 (mem271 Elkies28.K28Z006.datum856 hm2) ⟨54273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142679

namespace Row142680
local instance : Fact (Nat.Prime 672167) := ⟨Elkies28.K28Z006.datum859.prime⟩
noncomputable def split : SplitData 672167 where
  t0 := Elkies28.K28Z006.datum859.translatedRoot
  t1 := Elkies28.K28Z006.datum860.translatedRoot
  t2 := Elkies28.K28Z006.datum861.translatedRoot
  exponent := Elkies28.K28Z006.datum859.exponent
  root0 := Elkies28.K28Z006.datum859.root
  root1 := Elkies28.K28Z006.datum860.root
  root2 := Elkies28.K28Z006.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54276, by decide⟩ ⟨54277, by decide⟩ ⟨54278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142680) = [(54276, 2), (54277, 2), (54278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum859 (mem271 Elkies28.K28Z006.datum859 hm0) ⟨54276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum860 (mem271 Elkies28.K28Z006.datum860 hm1) ⟨54277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum861 (mem271 Elkies28.K28Z006.datum861 hm2) ⟨54278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142680

namespace Row142681
local instance : Fact (Nat.Prime 672169) := ⟨Elkies28.K28Z006.datum862.prime⟩
noncomputable def split : SplitData 672169 where
  t0 := Elkies28.K28Z006.datum862.translatedRoot
  t1 := Elkies28.K28Z006.datum863.translatedRoot
  t2 := Elkies28.K28Z006.datum864.translatedRoot
  exponent := Elkies28.K28Z006.datum862.exponent
  root0 := Elkies28.K28Z006.datum862.root
  root1 := Elkies28.K28Z006.datum863.root
  root2 := Elkies28.K28Z006.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54279, by decide⟩ ⟨54280, by decide⟩ ⟨54281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142681) = [(54279, 2), (54280, 2), (54281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum862 (mem271 Elkies28.K28Z006.datum862 hm0) ⟨54279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum863 (mem271 Elkies28.K28Z006.datum863 hm1) ⟨54280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum864 (mem271 Elkies28.K28Z006.datum864 hm2) ⟨54281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142681

namespace Row142682
local instance : Fact (Nat.Prime 672223) := ⟨Elkies28.K28Z006.datum867.prime⟩
noncomputable def split : SplitData 672223 where
  t0 := Elkies28.K28Z006.datum867.translatedRoot
  t1 := Elkies28.K28Z006.datum868.translatedRoot
  t2 := Elkies28.K28Z006.datum869.translatedRoot
  exponent := Elkies28.K28Z006.datum867.exponent
  root0 := Elkies28.K28Z006.datum867.root
  root1 := Elkies28.K28Z006.datum868.root
  root2 := Elkies28.K28Z006.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54284, by decide⟩ ⟨54285, by decide⟩ ⟨54286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142682) = [(54284, 2), (54285, 2), (54286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum867 (mem271 Elkies28.K28Z006.datum867 hm0) ⟨54284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum868 (mem271 Elkies28.K28Z006.datum868 hm1) ⟨54285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum869 (mem271 Elkies28.K28Z006.datum869 hm2) ⟨54286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142682

namespace Row142683
local instance : Fact (Nat.Prime 672293) := ⟨Elkies28.K28Z006.datum873.prime⟩
noncomputable def split : SplitData 672293 where
  t0 := Elkies28.K28Z006.datum873.translatedRoot
  t1 := Elkies28.K28Z006.datum874.translatedRoot
  t2 := Elkies28.K28Z006.datum875.translatedRoot
  exponent := Elkies28.K28Z006.datum873.exponent
  root0 := Elkies28.K28Z006.datum873.root
  root1 := Elkies28.K28Z006.datum874.root
  root2 := Elkies28.K28Z006.datum875.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54290, by decide⟩ ⟨54291, by decide⟩ ⟨54292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142683) = [(54290, 2), (54291, 2), (54292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum873 (mem271 Elkies28.K28Z006.datum873 hm0) ⟨54290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum874 (mem271 Elkies28.K28Z006.datum874 hm1) ⟨54291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum875 (mem271 Elkies28.K28Z006.datum875 hm2) ⟨54292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142683

namespace Row142684
local instance : Fact (Nat.Prime 672493) := ⟨Elkies28.K28Z006.datum884.prime⟩
noncomputable def split : SplitData 672493 where
  t0 := Elkies28.K28Z006.datum884.translatedRoot
  t1 := Elkies28.K28Z006.datum885.translatedRoot
  t2 := Elkies28.K28Z006.datum886.translatedRoot
  exponent := Elkies28.K28Z006.datum884.exponent
  root0 := Elkies28.K28Z006.datum884.root
  root1 := Elkies28.K28Z006.datum885.root
  root2 := Elkies28.K28Z006.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54301, by decide⟩ ⟨54302, by decide⟩ ⟨54303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142684) = [(54301, 2), (54302, 2), (54303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum884 (mem271 Elkies28.K28Z006.datum884 hm0) ⟨54301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum885 (mem271 Elkies28.K28Z006.datum885 hm1) ⟨54302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum886 (mem271 Elkies28.K28Z006.datum886 hm2) ⟨54303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142684

namespace Row142685
local instance : Fact (Nat.Prime 672521) := ⟨Elkies28.K28Z006.datum888.prime⟩
noncomputable def split : SplitData 672521 where
  t0 := Elkies28.K28Z006.datum888.translatedRoot
  t1 := Elkies28.K28Z006.datum889.translatedRoot
  t2 := Elkies28.K28Z006.datum890.translatedRoot
  exponent := Elkies28.K28Z006.datum888.exponent
  root0 := Elkies28.K28Z006.datum888.root
  root1 := Elkies28.K28Z006.datum889.root
  root2 := Elkies28.K28Z006.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54305, by decide⟩ ⟨54306, by decide⟩ ⟨54307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142685) = [(54305, 2), (54306, 2), (54307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum888 (mem271 Elkies28.K28Z006.datum888 hm0) ⟨54305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum889 (mem271 Elkies28.K28Z006.datum889 hm1) ⟨54306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum890 (mem271 Elkies28.K28Z006.datum890 hm2) ⟨54307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142685

namespace Row142686
local instance : Fact (Nat.Prime 672557) := ⟨Elkies28.K28Z006.datum891.prime⟩
noncomputable def split : SplitData 672557 where
  t0 := Elkies28.K28Z006.datum891.translatedRoot
  t1 := Elkies28.K28Z006.datum892.translatedRoot
  t2 := Elkies28.K28Z006.datum893.translatedRoot
  exponent := Elkies28.K28Z006.datum891.exponent
  root0 := Elkies28.K28Z006.datum891.root
  root1 := Elkies28.K28Z006.datum892.root
  root2 := Elkies28.K28Z006.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54308, by decide⟩ ⟨54309, by decide⟩ ⟨54310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142686) = [(54308, 2), (54309, 2), (54310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum891 (mem271 Elkies28.K28Z006.datum891 hm0) ⟨54308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum892 (mem271 Elkies28.K28Z006.datum892 hm1) ⟨54309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum893 (mem271 Elkies28.K28Z006.datum893 hm2) ⟨54310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142686

namespace Row142687
local instance : Fact (Nat.Prime 672757) := ⟨Elkies28.K28Z006.datum899.prime⟩
noncomputable def split : SplitData 672757 where
  t0 := Elkies28.K28Z006.datum899.translatedRoot
  t1 := Elkies28.K28Z006.datum900.translatedRoot
  t2 := Elkies28.K28Z006.datum901.translatedRoot
  exponent := Elkies28.K28Z006.datum899.exponent
  root0 := Elkies28.K28Z006.datum899.root
  root1 := Elkies28.K28Z006.datum900.root
  root2 := Elkies28.K28Z006.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54316, by decide⟩ ⟨54317, by decide⟩ ⟨54318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142687) = [(54316, 2), (54317, 2), (54318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum899 (mem271 Elkies28.K28Z006.datum899 hm0) ⟨54316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum900 (mem271 Elkies28.K28Z006.datum900 hm1) ⟨54317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum901 (mem271 Elkies28.K28Z006.datum901 hm2) ⟨54318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142687

namespace Row142688
local instance : Fact (Nat.Prime 672803) := ⟨Elkies28.K28Z006.datum905.prime⟩
noncomputable def split : SplitData 672803 where
  t0 := Elkies28.K28Z006.datum905.translatedRoot
  t1 := Elkies28.K28Z006.datum906.translatedRoot
  t2 := Elkies28.K28Z006.datum907.translatedRoot
  exponent := Elkies28.K28Z006.datum905.exponent
  root0 := Elkies28.K28Z006.datum905.root
  root1 := Elkies28.K28Z006.datum906.root
  root2 := Elkies28.K28Z006.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54322, by decide⟩ ⟨54323, by decide⟩ ⟨54324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142688) = [(54322, 2), (54323, 2), (54324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum905 (mem271 Elkies28.K28Z006.datum905 hm0) ⟨54322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum906 (mem271 Elkies28.K28Z006.datum906 hm1) ⟨54323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum907 (mem271 Elkies28.K28Z006.datum907 hm2) ⟨54324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142688

namespace Row142689
local instance : Fact (Nat.Prime 672863) := ⟨Elkies28.K28Z006.datum909.prime⟩
noncomputable def split : SplitData 672863 where
  t0 := Elkies28.K28Z006.datum909.translatedRoot
  t1 := Elkies28.K28Z006.datum910.translatedRoot
  t2 := Elkies28.K28Z006.datum911.translatedRoot
  exponent := Elkies28.K28Z006.datum909.exponent
  root0 := Elkies28.K28Z006.datum909.root
  root1 := Elkies28.K28Z006.datum910.root
  root2 := Elkies28.K28Z006.datum911.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54326, by decide⟩ ⟨54327, by decide⟩ ⟨54328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142689) = [(54326, 2), (54327, 2), (54328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum909 (mem271 Elkies28.K28Z006.datum909 hm0) ⟨54326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum910 (mem271 Elkies28.K28Z006.datum910 hm1) ⟨54327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum911 (mem271 Elkies28.K28Z006.datum911 hm2) ⟨54328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142689

namespace Row142690
local instance : Fact (Nat.Prime 672977) := ⟨Elkies28.K28Z006.datum918.prime⟩
noncomputable def split : SplitData 672977 where
  t0 := Elkies28.K28Z006.datum918.translatedRoot
  t1 := Elkies28.K28Z006.datum919.translatedRoot
  t2 := Elkies28.K28Z006.datum920.translatedRoot
  exponent := Elkies28.K28Z006.datum918.exponent
  root0 := Elkies28.K28Z006.datum918.root
  root1 := Elkies28.K28Z006.datum919.root
  root2 := Elkies28.K28Z006.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54335, by decide⟩ ⟨54336, by decide⟩ ⟨54337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142690) = [(54335, 2), (54336, 2), (54337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum918 (mem271 Elkies28.K28Z006.datum918 hm0) ⟨54335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum919 (mem271 Elkies28.K28Z006.datum919 hm1) ⟨54336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum920 (mem271 Elkies28.K28Z006.datum920 hm2) ⟨54337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142690

namespace Row142691
local instance : Fact (Nat.Prime 672983) := ⟨Elkies28.K28Z006.datum921.prime⟩
noncomputable def split : SplitData 672983 where
  t0 := Elkies28.K28Z006.datum921.translatedRoot
  t1 := Elkies28.K28Z006.datum922.translatedRoot
  t2 := Elkies28.K28Z006.datum923.translatedRoot
  exponent := Elkies28.K28Z006.datum921.exponent
  root0 := Elkies28.K28Z006.datum921.root
  root1 := Elkies28.K28Z006.datum922.root
  root2 := Elkies28.K28Z006.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54338, by decide⟩ ⟨54339, by decide⟩ ⟨54340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142691) = [(54338, 2), (54339, 2), (54340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum921 (mem271 Elkies28.K28Z006.datum921 hm0) ⟨54338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum922 (mem271 Elkies28.K28Z006.datum922 hm1) ⟨54339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum923 (mem271 Elkies28.K28Z006.datum923 hm2) ⟨54340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142691

namespace Row142692
local instance : Fact (Nat.Prime 673117) := ⟨Elkies28.K28Z006.datum929.prime⟩
noncomputable def split : SplitData 673117 where
  t0 := Elkies28.K28Z006.datum929.translatedRoot
  t1 := Elkies28.K28Z006.datum930.translatedRoot
  t2 := Elkies28.K28Z006.datum931.translatedRoot
  exponent := Elkies28.K28Z006.datum929.exponent
  root0 := Elkies28.K28Z006.datum929.root
  root1 := Elkies28.K28Z006.datum930.root
  root2 := Elkies28.K28Z006.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54346, by decide⟩ ⟨54347, by decide⟩ ⟨54348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142692) = [(54346, 2), (54347, 2), (54348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum929 (mem271 Elkies28.K28Z006.datum929 hm0) ⟨54346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum930 (mem271 Elkies28.K28Z006.datum930 hm1) ⟨54347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum931 (mem271 Elkies28.K28Z006.datum931 hm2) ⟨54348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142692

namespace Row142693
local instance : Fact (Nat.Prime 673201) := ⟨Elkies28.K28Z006.datum935.prime⟩
noncomputable def split : SplitData 673201 where
  t0 := Elkies28.K28Z006.datum935.translatedRoot
  t1 := Elkies28.K28Z006.datum936.translatedRoot
  t2 := Elkies28.K28Z006.datum937.translatedRoot
  exponent := Elkies28.K28Z006.datum935.exponent
  root0 := Elkies28.K28Z006.datum935.root
  root1 := Elkies28.K28Z006.datum936.root
  root2 := Elkies28.K28Z006.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54352, by decide⟩ ⟨54353, by decide⟩ ⟨54354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142693) = [(54352, 2), (54353, 2), (54354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum935 (mem271 Elkies28.K28Z006.datum935 hm0) ⟨54352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum936 (mem271 Elkies28.K28Z006.datum936 hm1) ⟨54353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum937 (mem271 Elkies28.K28Z006.datum937 hm2) ⟨54354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142693

namespace Row142694
local instance : Fact (Nat.Prime 673241) := ⟨Elkies28.K28Z006.datum940.prime⟩
noncomputable def split : SplitData 673241 where
  t0 := Elkies28.K28Z006.datum940.translatedRoot
  t1 := Elkies28.K28Z006.datum941.translatedRoot
  t2 := Elkies28.K28Z006.datum942.translatedRoot
  exponent := Elkies28.K28Z006.datum940.exponent
  root0 := Elkies28.K28Z006.datum940.root
  root1 := Elkies28.K28Z006.datum941.root
  root2 := Elkies28.K28Z006.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54357, by decide⟩ ⟨54358, by decide⟩ ⟨54359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142694) = [(54357, 2), (54358, 2), (54359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum940 (mem271 Elkies28.K28Z006.datum940 hm0) ⟨54357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum941 (mem271 Elkies28.K28Z006.datum941 hm1) ⟨54358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum942 (mem271 Elkies28.K28Z006.datum942 hm2) ⟨54359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142694

namespace Row142695
local instance : Fact (Nat.Prime 673247) := ⟨Elkies28.K28Z006.datum943.prime⟩
noncomputable def split : SplitData 673247 where
  t0 := Elkies28.K28Z006.datum943.translatedRoot
  t1 := Elkies28.K28Z006.datum944.translatedRoot
  t2 := Elkies28.K28Z006.datum945.translatedRoot
  exponent := Elkies28.K28Z006.datum943.exponent
  root0 := Elkies28.K28Z006.datum943.root
  root1 := Elkies28.K28Z006.datum944.root
  root2 := Elkies28.K28Z006.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54360, by decide⟩ ⟨54361, by decide⟩ ⟨54362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142695) = [(54360, 2), (54361, 2), (54362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum943 (mem271 Elkies28.K28Z006.datum943 hm0) ⟨54360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum944 (mem271 Elkies28.K28Z006.datum944 hm1) ⟨54361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum945 (mem271 Elkies28.K28Z006.datum945 hm2) ⟨54362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142695

namespace Row142696
local instance : Fact (Nat.Prime 673313) := ⟨Elkies28.K28Z006.datum949.prime⟩
noncomputable def split : SplitData 673313 where
  t0 := Elkies28.K28Z006.datum949.translatedRoot
  t1 := Elkies28.K28Z006.datum950.translatedRoot
  t2 := Elkies28.K28Z006.datum951.translatedRoot
  exponent := Elkies28.K28Z006.datum949.exponent
  root0 := Elkies28.K28Z006.datum949.root
  root1 := Elkies28.K28Z006.datum950.root
  root2 := Elkies28.K28Z006.datum951.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54366, by decide⟩ ⟨54367, by decide⟩ ⟨54368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142696) = [(54366, 2), (54367, 2), (54368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum949 (mem271 Elkies28.K28Z006.datum949 hm0) ⟨54366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum950 (mem271 Elkies28.K28Z006.datum950 hm1) ⟨54367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum951 (mem271 Elkies28.K28Z006.datum951 hm2) ⟨54368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142696

namespace Row142697
local instance : Fact (Nat.Prime 673327) := ⟨Elkies28.K28Z006.datum952.prime⟩
noncomputable def split : SplitData 673327 where
  t0 := Elkies28.K28Z006.datum952.translatedRoot
  t1 := Elkies28.K28Z006.datum953.translatedRoot
  t2 := Elkies28.K28Z006.datum954.translatedRoot
  exponent := Elkies28.K28Z006.datum952.exponent
  root0 := Elkies28.K28Z006.datum952.root
  root1 := Elkies28.K28Z006.datum953.root
  root2 := Elkies28.K28Z006.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54369, by decide⟩ ⟨54370, by decide⟩ ⟨54371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142697) = [(54369, 2), (54370, 2), (54371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum952 (mem271 Elkies28.K28Z006.datum952 hm0) ⟨54369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum953 (mem271 Elkies28.K28Z006.datum953 hm1) ⟨54370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum954 (mem271 Elkies28.K28Z006.datum954 hm2) ⟨54371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142697

namespace Row142698
local instance : Fact (Nat.Prime 673403) := ⟨Elkies28.K28Z006.datum959.prime⟩
noncomputable def split : SplitData 673403 where
  t0 := Elkies28.K28Z006.datum959.translatedRoot
  t1 := Elkies28.K28Z006.datum960.translatedRoot
  t2 := Elkies28.K28Z006.datum961.translatedRoot
  exponent := Elkies28.K28Z006.datum959.exponent
  root0 := Elkies28.K28Z006.datum959.root
  root1 := Elkies28.K28Z006.datum960.root
  root2 := Elkies28.K28Z006.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54376, by decide⟩ ⟨54377, by decide⟩ ⟨54378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142698) = [(54376, 2), (54377, 2), (54378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum959 (mem271 Elkies28.K28Z006.datum959 hm0) ⟨54376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum960 (mem271 Elkies28.K28Z006.datum960 hm1) ⟨54377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum961 (mem271 Elkies28.K28Z006.datum961 hm2) ⟨54378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142698

namespace Row142699
local instance : Fact (Nat.Prime 673499) := ⟨Elkies28.K28Z006.datum968.prime⟩
noncomputable def split : SplitData 673499 where
  t0 := Elkies28.K28Z006.datum968.translatedRoot
  t1 := Elkies28.K28Z006.datum969.translatedRoot
  t2 := Elkies28.K28Z006.datum970.translatedRoot
  exponent := Elkies28.K28Z006.datum968.exponent
  root0 := Elkies28.K28Z006.datum968.root
  root1 := Elkies28.K28Z006.datum969.root
  root2 := Elkies28.K28Z006.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54385, by decide⟩ ⟨54386, by decide⟩ ⟨54387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142699) = [(54385, 2), (54386, 2), (54387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum968 (mem271 Elkies28.K28Z006.datum968 hm0) ⟨54385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum969 (mem271 Elkies28.K28Z006.datum969 hm1) ⟨54386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum970 (mem271 Elkies28.K28Z006.datum970 hm2) ⟨54387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142699

namespace Row142700
local instance : Fact (Nat.Prime 673613) := ⟨Elkies28.K28Z006.datum977.prime⟩
noncomputable def split : SplitData 673613 where
  t0 := Elkies28.K28Z006.datum977.translatedRoot
  t1 := Elkies28.K28Z006.datum978.translatedRoot
  t2 := Elkies28.K28Z006.datum979.translatedRoot
  exponent := Elkies28.K28Z006.datum977.exponent
  root0 := Elkies28.K28Z006.datum977.root
  root1 := Elkies28.K28Z006.datum978.root
  root2 := Elkies28.K28Z006.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54394, by decide⟩ ⟨54395, by decide⟩ ⟨54396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142700) = [(54394, 2), (54395, 2), (54396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum977 (mem271 Elkies28.K28Z006.datum977 hm0) ⟨54394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum978 (mem271 Elkies28.K28Z006.datum978 hm1) ⟨54395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum979 (mem271 Elkies28.K28Z006.datum979 hm2) ⟨54396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142700

namespace Row142701
local instance : Fact (Nat.Prime 673619) := ⟨Elkies28.K28Z006.datum980.prime⟩
noncomputable def split : SplitData 673619 where
  t0 := Elkies28.K28Z006.datum980.translatedRoot
  t1 := Elkies28.K28Z006.datum981.translatedRoot
  t2 := Elkies28.K28Z006.datum982.translatedRoot
  exponent := Elkies28.K28Z006.datum980.exponent
  root0 := Elkies28.K28Z006.datum980.root
  root1 := Elkies28.K28Z006.datum981.root
  root2 := Elkies28.K28Z006.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54397, by decide⟩ ⟨54398, by decide⟩ ⟨54399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142701) = [(54397, 2), (54398, 2), (54399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ Elkies28.K28C271.rawData := by simp [Elkies28.K28C271.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum980 (mem271 Elkies28.K28Z006.datum980 hm0) ⟨54397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum981 (mem271 Elkies28.K28Z006.datum981 hm1) ⟨54398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum982 (mem271 Elkies28.K28Z006.datum982 hm2) ⟨54399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142701

namespace Row142702
local instance : Fact (Nat.Prime 673637) := ⟨Elkies28.K28Z006.datum983.prime⟩
noncomputable def split : SplitData 673637 where
  t0 := Elkies28.K28Z006.datum983.translatedRoot
  t1 := Elkies28.K28Z006.datum984.translatedRoot
  t2 := Elkies28.K28Z006.datum985.translatedRoot
  exponent := Elkies28.K28Z006.datum983.exponent
  root0 := Elkies28.K28Z006.datum983.root
  root1 := Elkies28.K28Z006.datum984.root
  root2 := Elkies28.K28Z006.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54400, by decide⟩ ⟨54401, by decide⟩ ⟨54402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142702) = [(54400, 2), (54401, 2), (54402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum983 (mem272 Elkies28.K28Z006.datum983 hm0) ⟨54400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum984 (mem272 Elkies28.K28Z006.datum984 hm1) ⟨54401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum985 (mem272 Elkies28.K28Z006.datum985 hm2) ⟨54402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142702

namespace Row142703
local instance : Fact (Nat.Prime 673639) := ⟨Elkies28.K28Z006.datum986.prime⟩
noncomputable def split : SplitData 673639 where
  t0 := Elkies28.K28Z006.datum986.translatedRoot
  t1 := Elkies28.K28Z006.datum987.translatedRoot
  t2 := Elkies28.K28Z006.datum988.translatedRoot
  exponent := Elkies28.K28Z006.datum986.exponent
  root0 := Elkies28.K28Z006.datum986.root
  root1 := Elkies28.K28Z006.datum987.root
  root2 := Elkies28.K28Z006.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54403, by decide⟩ ⟨54404, by decide⟩ ⟨54405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142703) = [(54403, 2), (54404, 2), (54405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum986 (mem272 Elkies28.K28Z006.datum986 hm0) ⟨54403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum987 (mem272 Elkies28.K28Z006.datum987 hm1) ⟨54404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum988 (mem272 Elkies28.K28Z006.datum988 hm2) ⟨54405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142703

namespace Row142704
local instance : Fact (Nat.Prime 673787) := ⟨Elkies28.K28Z006.datum993.prime⟩
noncomputable def split : SplitData 673787 where
  t0 := Elkies28.K28Z006.datum993.translatedRoot
  t1 := Elkies28.K28Z006.datum994.translatedRoot
  t2 := Elkies28.K28Z006.datum995.translatedRoot
  exponent := Elkies28.K28Z006.datum993.exponent
  root0 := Elkies28.K28Z006.datum993.root
  root1 := Elkies28.K28Z006.datum994.root
  root2 := Elkies28.K28Z006.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54410, by decide⟩ ⟨54411, by decide⟩ ⟨54412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142704) = [(54410, 2), (54411, 2), (54412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum993 (mem272 Elkies28.K28Z006.datum993 hm0) ⟨54410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum994 (mem272 Elkies28.K28Z006.datum994 hm1) ⟨54411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum995 (mem272 Elkies28.K28Z006.datum995 hm2) ⟨54412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142704

namespace Row142705
local instance : Fact (Nat.Prime 673811) := ⟨Elkies28.K28Z006.datum997.prime⟩
noncomputable def split : SplitData 673811 where
  t0 := Elkies28.K28Z006.datum997.translatedRoot
  t1 := Elkies28.K28Z006.datum998.translatedRoot
  t2 := Elkies28.K28Z006.datum999.translatedRoot
  exponent := Elkies28.K28Z006.datum997.exponent
  root0 := Elkies28.K28Z006.datum997.root
  root1 := Elkies28.K28Z006.datum998.root
  root2 := Elkies28.K28Z006.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54414, by decide⟩ ⟨54415, by decide⟩ ⟨54416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142705) = [(54414, 2), (54415, 2), (54416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum997 (mem272 Elkies28.K28Z006.datum997 hm0) ⟨54414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum998 (mem272 Elkies28.K28Z006.datum998 hm1) ⟨54415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum999 (mem272 Elkies28.K28Z006.datum999 hm2) ⟨54416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142705

namespace Row142706
local instance : Fact (Nat.Prime 674269) := ⟨Elkies28.K28Z007.datum020.prime⟩
noncomputable def split : SplitData 674269 where
  t0 := Elkies28.K28Z007.datum020.translatedRoot
  t1 := Elkies28.K28Z007.datum021.translatedRoot
  t2 := Elkies28.K28Z007.datum022.translatedRoot
  exponent := Elkies28.K28Z007.datum020.exponent
  root0 := Elkies28.K28Z007.datum020.root
  root1 := Elkies28.K28Z007.datum021.root
  root2 := Elkies28.K28Z007.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54437, by decide⟩ ⟨54438, by decide⟩ ⟨54439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142706) = [(54437, 2), (54438, 2), (54439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum020 (mem272 Elkies28.K28Z007.datum020 hm0) ⟨54437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum021 (mem272 Elkies28.K28Z007.datum021 hm1) ⟨54438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum022 (mem272 Elkies28.K28Z007.datum022 hm2) ⟨54439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142706

namespace Row142707
local instance : Fact (Nat.Prime 674321) := ⟨Elkies28.K28Z007.datum023.prime⟩
noncomputable def split : SplitData 674321 where
  t0 := Elkies28.K28Z007.datum023.translatedRoot
  t1 := Elkies28.K28Z007.datum024.translatedRoot
  t2 := Elkies28.K28Z007.datum025.translatedRoot
  exponent := Elkies28.K28Z007.datum023.exponent
  root0 := Elkies28.K28Z007.datum023.root
  root1 := Elkies28.K28Z007.datum024.root
  root2 := Elkies28.K28Z007.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54440, by decide⟩ ⟨54441, by decide⟩ ⟨54442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142707) = [(54440, 2), (54441, 2), (54442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum023 (mem272 Elkies28.K28Z007.datum023 hm0) ⟨54440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum024 (mem272 Elkies28.K28Z007.datum024 hm1) ⟨54441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum025 (mem272 Elkies28.K28Z007.datum025 hm2) ⟨54442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142707

namespace Row142708
local instance : Fact (Nat.Prime 674371) := ⟨Elkies28.K28Z007.datum028.prime⟩
noncomputable def split : SplitData 674371 where
  t0 := Elkies28.K28Z007.datum028.translatedRoot
  t1 := Elkies28.K28Z007.datum029.translatedRoot
  t2 := Elkies28.K28Z007.datum030.translatedRoot
  exponent := Elkies28.K28Z007.datum028.exponent
  root0 := Elkies28.K28Z007.datum028.root
  root1 := Elkies28.K28Z007.datum029.root
  root2 := Elkies28.K28Z007.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54445, by decide⟩ ⟨54446, by decide⟩ ⟨54447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142708) = [(54445, 2), (54446, 2), (54447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum028 (mem272 Elkies28.K28Z007.datum028 hm0) ⟨54445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum029 (mem272 Elkies28.K28Z007.datum029 hm1) ⟨54446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum030 (mem272 Elkies28.K28Z007.datum030 hm2) ⟨54447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142708

namespace Row142709
local instance : Fact (Nat.Prime 674483) := ⟨Elkies28.K28Z007.datum033.prime⟩
noncomputable def split : SplitData 674483 where
  t0 := Elkies28.K28Z007.datum033.translatedRoot
  t1 := Elkies28.K28Z007.datum034.translatedRoot
  t2 := Elkies28.K28Z007.datum035.translatedRoot
  exponent := Elkies28.K28Z007.datum033.exponent
  root0 := Elkies28.K28Z007.datum033.root
  root1 := Elkies28.K28Z007.datum034.root
  root2 := Elkies28.K28Z007.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54450, by decide⟩ ⟨54451, by decide⟩ ⟨54452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142709) = [(54450, 2), (54451, 2), (54452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum033 (mem272 Elkies28.K28Z007.datum033 hm0) ⟨54450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum034 (mem272 Elkies28.K28Z007.datum034 hm1) ⟨54451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum035 (mem272 Elkies28.K28Z007.datum035 hm2) ⟨54452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142709

namespace Row142710
local instance : Fact (Nat.Prime 674533) := ⟨Elkies28.K28Z007.datum036.prime⟩
noncomputable def split : SplitData 674533 where
  t0 := Elkies28.K28Z007.datum036.translatedRoot
  t1 := Elkies28.K28Z007.datum037.translatedRoot
  t2 := Elkies28.K28Z007.datum038.translatedRoot
  exponent := Elkies28.K28Z007.datum036.exponent
  root0 := Elkies28.K28Z007.datum036.root
  root1 := Elkies28.K28Z007.datum037.root
  root2 := Elkies28.K28Z007.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54453, by decide⟩ ⟨54454, by decide⟩ ⟨54455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142710) = [(54453, 2), (54454, 2), (54455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum036 (mem272 Elkies28.K28Z007.datum036 hm0) ⟨54453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum037 (mem272 Elkies28.K28Z007.datum037 hm1) ⟨54454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum038 (mem272 Elkies28.K28Z007.datum038 hm2) ⟨54455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142710

namespace Row142711
local instance : Fact (Nat.Prime 674537) := ⟨Elkies28.K28Z007.datum039.prime⟩
noncomputable def split : SplitData 674537 where
  t0 := Elkies28.K28Z007.datum039.translatedRoot
  t1 := Elkies28.K28Z007.datum040.translatedRoot
  t2 := Elkies28.K28Z007.datum041.translatedRoot
  exponent := Elkies28.K28Z007.datum039.exponent
  root0 := Elkies28.K28Z007.datum039.root
  root1 := Elkies28.K28Z007.datum040.root
  root2 := Elkies28.K28Z007.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54456, by decide⟩ ⟨54457, by decide⟩ ⟨54458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142711) = [(54456, 2), (54457, 2), (54458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum039 (mem272 Elkies28.K28Z007.datum039 hm0) ⟨54456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum040 (mem272 Elkies28.K28Z007.datum040 hm1) ⟨54457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum041 (mem272 Elkies28.K28Z007.datum041 hm2) ⟨54458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142711

namespace Row142712
local instance : Fact (Nat.Prime 674647) := ⟨Elkies28.K28Z007.datum043.prime⟩
noncomputable def split : SplitData 674647 where
  t0 := Elkies28.K28Z007.datum043.translatedRoot
  t1 := Elkies28.K28Z007.datum044.translatedRoot
  t2 := Elkies28.K28Z007.datum045.translatedRoot
  exponent := Elkies28.K28Z007.datum043.exponent
  root0 := Elkies28.K28Z007.datum043.root
  root1 := Elkies28.K28Z007.datum044.root
  root2 := Elkies28.K28Z007.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54460, by decide⟩ ⟨54461, by decide⟩ ⟨54462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142712) = [(54460, 2), (54461, 2), (54462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum043 (mem272 Elkies28.K28Z007.datum043 hm0) ⟨54460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum044 (mem272 Elkies28.K28Z007.datum044 hm1) ⟨54461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum045 (mem272 Elkies28.K28Z007.datum045 hm2) ⟨54462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142712

namespace Row142713
local instance : Fact (Nat.Prime 674717) := ⟨Elkies28.K28Z007.datum051.prime⟩
noncomputable def split : SplitData 674717 where
  t0 := Elkies28.K28Z007.datum051.translatedRoot
  t1 := Elkies28.K28Z007.datum052.translatedRoot
  t2 := Elkies28.K28Z007.datum053.translatedRoot
  exponent := Elkies28.K28Z007.datum051.exponent
  root0 := Elkies28.K28Z007.datum051.root
  root1 := Elkies28.K28Z007.datum052.root
  root2 := Elkies28.K28Z007.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54468, by decide⟩ ⟨54469, by decide⟩ ⟨54470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142713) = [(54468, 2), (54469, 2), (54470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum051 (mem272 Elkies28.K28Z007.datum051 hm0) ⟨54468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum052 (mem272 Elkies28.K28Z007.datum052 hm1) ⟨54469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum053 (mem272 Elkies28.K28Z007.datum053 hm2) ⟨54470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142713

namespace Row142714
local instance : Fact (Nat.Prime 674731) := ⟨Elkies28.K28Z007.datum054.prime⟩
noncomputable def split : SplitData 674731 where
  t0 := Elkies28.K28Z007.datum054.translatedRoot
  t1 := Elkies28.K28Z007.datum055.translatedRoot
  t2 := Elkies28.K28Z007.datum056.translatedRoot
  exponent := Elkies28.K28Z007.datum054.exponent
  root0 := Elkies28.K28Z007.datum054.root
  root1 := Elkies28.K28Z007.datum055.root
  root2 := Elkies28.K28Z007.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54471, by decide⟩ ⟨54472, by decide⟩ ⟨54473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142714) = [(54471, 2), (54472, 2), (54473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum054 (mem272 Elkies28.K28Z007.datum054 hm0) ⟨54471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum055 (mem272 Elkies28.K28Z007.datum055 hm1) ⟨54472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum056 (mem272 Elkies28.K28Z007.datum056 hm2) ⟨54473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142714

namespace Row142715
local instance : Fact (Nat.Prime 674759) := ⟨Elkies28.K28Z007.datum058.prime⟩
noncomputable def split : SplitData 674759 where
  t0 := Elkies28.K28Z007.datum058.translatedRoot
  t1 := Elkies28.K28Z007.datum059.translatedRoot
  t2 := Elkies28.K28Z007.datum060.translatedRoot
  exponent := Elkies28.K28Z007.datum058.exponent
  root0 := Elkies28.K28Z007.datum058.root
  root1 := Elkies28.K28Z007.datum059.root
  root2 := Elkies28.K28Z007.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54475, by decide⟩ ⟨54476, by decide⟩ ⟨54477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142715) = [(54475, 2), (54476, 2), (54477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum058 (mem272 Elkies28.K28Z007.datum058 hm0) ⟨54475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum059 (mem272 Elkies28.K28Z007.datum059 hm1) ⟨54476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum060 (mem272 Elkies28.K28Z007.datum060 hm2) ⟨54477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142715

namespace Row142716
local instance : Fact (Nat.Prime 674833) := ⟨Elkies28.K28Z007.datum065.prime⟩
noncomputable def split : SplitData 674833 where
  t0 := Elkies28.K28Z007.datum065.translatedRoot
  t1 := Elkies28.K28Z007.datum066.translatedRoot
  t2 := Elkies28.K28Z007.datum067.translatedRoot
  exponent := Elkies28.K28Z007.datum065.exponent
  root0 := Elkies28.K28Z007.datum065.root
  root1 := Elkies28.K28Z007.datum066.root
  root2 := Elkies28.K28Z007.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54482, by decide⟩ ⟨54483, by decide⟩ ⟨54484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142716) = [(54482, 2), (54483, 2), (54484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum065 (mem272 Elkies28.K28Z007.datum065 hm0) ⟨54482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum066 (mem272 Elkies28.K28Z007.datum066 hm1) ⟨54483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum067 (mem272 Elkies28.K28Z007.datum067 hm2) ⟨54484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142716

namespace Row142717
local instance : Fact (Nat.Prime 674837) := ⟨Elkies28.K28Z007.datum068.prime⟩
noncomputable def split : SplitData 674837 where
  t0 := Elkies28.K28Z007.datum068.translatedRoot
  t1 := Elkies28.K28Z007.datum069.translatedRoot
  t2 := Elkies28.K28Z007.datum070.translatedRoot
  exponent := Elkies28.K28Z007.datum068.exponent
  root0 := Elkies28.K28Z007.datum068.root
  root1 := Elkies28.K28Z007.datum069.root
  root2 := Elkies28.K28Z007.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54485, by decide⟩ ⟨54486, by decide⟩ ⟨54487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142717) = [(54485, 2), (54486, 2), (54487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum068 (mem272 Elkies28.K28Z007.datum068 hm0) ⟨54485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum069 (mem272 Elkies28.K28Z007.datum069 hm1) ⟨54486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum070 (mem272 Elkies28.K28Z007.datum070 hm2) ⟨54487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142717

namespace Row142718
local instance : Fact (Nat.Prime 674987) := ⟨Elkies28.K28Z007.datum077.prime⟩
noncomputable def split : SplitData 674987 where
  t0 := Elkies28.K28Z007.datum077.translatedRoot
  t1 := Elkies28.K28Z007.datum078.translatedRoot
  t2 := Elkies28.K28Z007.datum079.translatedRoot
  exponent := Elkies28.K28Z007.datum077.exponent
  root0 := Elkies28.K28Z007.datum077.root
  root1 := Elkies28.K28Z007.datum078.root
  root2 := Elkies28.K28Z007.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54494, by decide⟩ ⟨54495, by decide⟩ ⟨54496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142718) = [(54494, 2), (54495, 2), (54496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum077 (mem272 Elkies28.K28Z007.datum077 hm0) ⟨54494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum078 (mem272 Elkies28.K28Z007.datum078 hm1) ⟨54495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum079 (mem272 Elkies28.K28Z007.datum079 hm2) ⟨54496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142718

namespace Row142719
local instance : Fact (Nat.Prime 675313) := ⟨Elkies28.K28Z007.datum091.prime⟩
noncomputable def split : SplitData 675313 where
  t0 := Elkies28.K28Z007.datum091.translatedRoot
  t1 := Elkies28.K28Z007.datum092.translatedRoot
  t2 := Elkies28.K28Z007.datum093.translatedRoot
  exponent := Elkies28.K28Z007.datum091.exponent
  root0 := Elkies28.K28Z007.datum091.root
  root1 := Elkies28.K28Z007.datum092.root
  root2 := Elkies28.K28Z007.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54508, by decide⟩ ⟨54509, by decide⟩ ⟨54510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142719) = [(54508, 2), (54509, 2), (54510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum091 (mem272 Elkies28.K28Z007.datum091 hm0) ⟨54508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum092 (mem272 Elkies28.K28Z007.datum092 hm1) ⟨54509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum093 (mem272 Elkies28.K28Z007.datum093 hm2) ⟨54510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142719

namespace Row142720
local instance : Fact (Nat.Prime 675413) := ⟨Elkies28.K28Z007.datum098.prime⟩
noncomputable def split : SplitData 675413 where
  t0 := Elkies28.K28Z007.datum098.translatedRoot
  t1 := Elkies28.K28Z007.datum099.translatedRoot
  t2 := Elkies28.K28Z007.datum100.translatedRoot
  exponent := Elkies28.K28Z007.datum098.exponent
  root0 := Elkies28.K28Z007.datum098.root
  root1 := Elkies28.K28Z007.datum099.root
  root2 := Elkies28.K28Z007.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54515, by decide⟩ ⟨54516, by decide⟩ ⟨54517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142720) = [(54515, 2), (54516, 2), (54517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum098 (mem272 Elkies28.K28Z007.datum098 hm0) ⟨54515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum099 (mem272 Elkies28.K28Z007.datum099 hm1) ⟨54516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum100 (mem272 Elkies28.K28Z007.datum100 hm2) ⟨54517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142720

namespace Row142721
local instance : Fact (Nat.Prime 675511) := ⟨Elkies28.K28Z007.datum105.prime⟩
noncomputable def split : SplitData 675511 where
  t0 := Elkies28.K28Z007.datum105.translatedRoot
  t1 := Elkies28.K28Z007.datum106.translatedRoot
  t2 := Elkies28.K28Z007.datum107.translatedRoot
  exponent := Elkies28.K28Z007.datum105.exponent
  root0 := Elkies28.K28Z007.datum105.root
  root1 := Elkies28.K28Z007.datum106.root
  root2 := Elkies28.K28Z007.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54522, by decide⟩ ⟨54523, by decide⟩ ⟨54524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142721) = [(54522, 2), (54523, 2), (54524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum105 (mem272 Elkies28.K28Z007.datum105 hm0) ⟨54522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum106 (mem272 Elkies28.K28Z007.datum106 hm1) ⟨54523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum107 (mem272 Elkies28.K28Z007.datum107 hm2) ⟨54524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142721

namespace Row142722
local instance : Fact (Nat.Prime 675551) := ⟨Elkies28.K28Z007.datum109.prime⟩
noncomputable def split : SplitData 675551 where
  t0 := Elkies28.K28Z007.datum109.translatedRoot
  t1 := Elkies28.K28Z007.datum110.translatedRoot
  t2 := Elkies28.K28Z007.datum111.translatedRoot
  exponent := Elkies28.K28Z007.datum109.exponent
  root0 := Elkies28.K28Z007.datum109.root
  root1 := Elkies28.K28Z007.datum110.root
  root2 := Elkies28.K28Z007.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54526, by decide⟩ ⟨54527, by decide⟩ ⟨54528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142722) = [(54526, 2), (54527, 2), (54528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum109 (mem272 Elkies28.K28Z007.datum109 hm0) ⟨54526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum110 (mem272 Elkies28.K28Z007.datum110 hm1) ⟨54527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum111 (mem272 Elkies28.K28Z007.datum111 hm2) ⟨54528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142722

namespace Row142723
local instance : Fact (Nat.Prime 675607) := ⟨Elkies28.K28Z007.datum116.prime⟩
noncomputable def split : SplitData 675607 where
  t0 := Elkies28.K28Z007.datum116.translatedRoot
  t1 := Elkies28.K28Z007.datum117.translatedRoot
  t2 := Elkies28.K28Z007.datum118.translatedRoot
  exponent := Elkies28.K28Z007.datum116.exponent
  root0 := Elkies28.K28Z007.datum116.root
  root1 := Elkies28.K28Z007.datum117.root
  root2 := Elkies28.K28Z007.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54533, by decide⟩ ⟨54534, by decide⟩ ⟨54535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142723) = [(54533, 2), (54534, 2), (54535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum116 (mem272 Elkies28.K28Z007.datum116 hm0) ⟨54533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum117 (mem272 Elkies28.K28Z007.datum117 hm1) ⟨54534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum118 (mem272 Elkies28.K28Z007.datum118 hm2) ⟨54535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142723

namespace Row142724
local instance : Fact (Nat.Prime 675823) := ⟨Elkies28.K28Z007.datum126.prime⟩
noncomputable def split : SplitData 675823 where
  t0 := Elkies28.K28Z007.datum126.translatedRoot
  t1 := Elkies28.K28Z007.datum127.translatedRoot
  t2 := Elkies28.K28Z007.datum128.translatedRoot
  exponent := Elkies28.K28Z007.datum126.exponent
  root0 := Elkies28.K28Z007.datum126.root
  root1 := Elkies28.K28Z007.datum127.root
  root2 := Elkies28.K28Z007.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54543, by decide⟩ ⟨54544, by decide⟩ ⟨54545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142724) = [(54543, 2), (54544, 2), (54545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum126 (mem272 Elkies28.K28Z007.datum126 hm0) ⟨54543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum127 (mem272 Elkies28.K28Z007.datum127 hm1) ⟨54544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum128 (mem272 Elkies28.K28Z007.datum128 hm2) ⟨54545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142724

namespace Row142725
local instance : Fact (Nat.Prime 675839) := ⟨Elkies28.K28Z007.datum130.prime⟩
noncomputable def split : SplitData 675839 where
  t0 := Elkies28.K28Z007.datum130.translatedRoot
  t1 := Elkies28.K28Z007.datum131.translatedRoot
  t2 := Elkies28.K28Z007.datum132.translatedRoot
  exponent := Elkies28.K28Z007.datum130.exponent
  root0 := Elkies28.K28Z007.datum130.root
  root1 := Elkies28.K28Z007.datum131.root
  root2 := Elkies28.K28Z007.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54547, by decide⟩ ⟨54548, by decide⟩ ⟨54549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142725) = [(54547, 2), (54548, 2), (54549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum130 (mem272 Elkies28.K28Z007.datum130 hm0) ⟨54547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum131 (mem272 Elkies28.K28Z007.datum131 hm1) ⟨54548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum132 (mem272 Elkies28.K28Z007.datum132 hm2) ⟨54549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142725

namespace Row142726
local instance : Fact (Nat.Prime 675841) := ⟨Elkies28.K28Z007.datum133.prime⟩
noncomputable def split : SplitData 675841 where
  t0 := Elkies28.K28Z007.datum133.translatedRoot
  t1 := Elkies28.K28Z007.datum134.translatedRoot
  t2 := Elkies28.K28Z007.datum135.translatedRoot
  exponent := Elkies28.K28Z007.datum133.exponent
  root0 := Elkies28.K28Z007.datum133.root
  root1 := Elkies28.K28Z007.datum134.root
  root2 := Elkies28.K28Z007.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54550, by decide⟩ ⟨54551, by decide⟩ ⟨54552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142726) = [(54550, 2), (54551, 2), (54552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum133 (mem272 Elkies28.K28Z007.datum133 hm0) ⟨54550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum134 (mem272 Elkies28.K28Z007.datum134 hm1) ⟨54551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum135 (mem272 Elkies28.K28Z007.datum135 hm2) ⟨54552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142726

namespace Row142727
local instance : Fact (Nat.Prime 675889) := ⟨Elkies28.K28Z007.datum138.prime⟩
noncomputable def split : SplitData 675889 where
  t0 := Elkies28.K28Z007.datum138.translatedRoot
  t1 := Elkies28.K28Z007.datum139.translatedRoot
  t2 := Elkies28.K28Z007.datum140.translatedRoot
  exponent := Elkies28.K28Z007.datum138.exponent
  root0 := Elkies28.K28Z007.datum138.root
  root1 := Elkies28.K28Z007.datum139.root
  root2 := Elkies28.K28Z007.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54555, by decide⟩ ⟨54556, by decide⟩ ⟨54557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142727) = [(54555, 2), (54556, 2), (54557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum138 (mem272 Elkies28.K28Z007.datum138 hm0) ⟨54555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum139 (mem272 Elkies28.K28Z007.datum139 hm1) ⟨54556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum140 (mem272 Elkies28.K28Z007.datum140 hm2) ⟨54557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142727

namespace Row142728
local instance : Fact (Nat.Prime 675929) := ⟨Elkies28.K28Z007.datum141.prime⟩
noncomputable def split : SplitData 675929 where
  t0 := Elkies28.K28Z007.datum141.translatedRoot
  t1 := Elkies28.K28Z007.datum142.translatedRoot
  t2 := Elkies28.K28Z007.datum143.translatedRoot
  exponent := Elkies28.K28Z007.datum141.exponent
  root0 := Elkies28.K28Z007.datum141.root
  root1 := Elkies28.K28Z007.datum142.root
  root2 := Elkies28.K28Z007.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54558, by decide⟩ ⟨54559, by decide⟩ ⟨54560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142728) = [(54558, 2), (54559, 2), (54560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum141 (mem272 Elkies28.K28Z007.datum141 hm0) ⟨54558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum142 (mem272 Elkies28.K28Z007.datum142 hm1) ⟨54559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum143 (mem272 Elkies28.K28Z007.datum143 hm2) ⟨54560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142728

namespace Row142729
local instance : Fact (Nat.Prime 675979) := ⟨Elkies28.K28Z007.datum146.prime⟩
noncomputable def split : SplitData 675979 where
  t0 := Elkies28.K28Z007.datum146.translatedRoot
  t1 := Elkies28.K28Z007.datum147.translatedRoot
  t2 := Elkies28.K28Z007.datum148.translatedRoot
  exponent := Elkies28.K28Z007.datum146.exponent
  root0 := Elkies28.K28Z007.datum146.root
  root1 := Elkies28.K28Z007.datum147.root
  root2 := Elkies28.K28Z007.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54563, by decide⟩ ⟨54564, by decide⟩ ⟨54565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142729) = [(54563, 2), (54564, 2), (54565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum146 (mem272 Elkies28.K28Z007.datum146 hm0) ⟨54563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum147 (mem272 Elkies28.K28Z007.datum147 hm1) ⟨54564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum148 (mem272 Elkies28.K28Z007.datum148 hm2) ⟨54565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142729

namespace Row142730
local instance : Fact (Nat.Prime 676007) := ⟨Elkies28.K28Z007.datum149.prime⟩
noncomputable def split : SplitData 676007 where
  t0 := Elkies28.K28Z007.datum149.translatedRoot
  t1 := Elkies28.K28Z007.datum150.translatedRoot
  t2 := Elkies28.K28Z007.datum151.translatedRoot
  exponent := Elkies28.K28Z007.datum149.exponent
  root0 := Elkies28.K28Z007.datum149.root
  root1 := Elkies28.K28Z007.datum150.root
  root2 := Elkies28.K28Z007.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54566, by decide⟩ ⟨54567, by decide⟩ ⟨54568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142730) = [(54566, 2), (54567, 2), (54568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum149 (mem272 Elkies28.K28Z007.datum149 hm0) ⟨54566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum150 (mem272 Elkies28.K28Z007.datum150 hm1) ⟨54567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum151 (mem272 Elkies28.K28Z007.datum151 hm2) ⟨54568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142730

namespace Row142731
local instance : Fact (Nat.Prime 676037) := ⟨Elkies28.K28Z007.datum153.prime⟩
noncomputable def split : SplitData 676037 where
  t0 := Elkies28.K28Z007.datum153.translatedRoot
  t1 := Elkies28.K28Z007.datum154.translatedRoot
  t2 := Elkies28.K28Z007.datum155.translatedRoot
  exponent := Elkies28.K28Z007.datum153.exponent
  root0 := Elkies28.K28Z007.datum153.root
  root1 := Elkies28.K28Z007.datum154.root
  root2 := Elkies28.K28Z007.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54570, by decide⟩ ⟨54571, by decide⟩ ⟨54572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142731) = [(54570, 2), (54571, 2), (54572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum153 (mem272 Elkies28.K28Z007.datum153 hm0) ⟨54570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum154 (mem272 Elkies28.K28Z007.datum154 hm1) ⟨54571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum155 (mem272 Elkies28.K28Z007.datum155 hm2) ⟨54572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142731

namespace Row142732
local instance : Fact (Nat.Prime 676111) := ⟨Elkies28.K28Z007.datum161.prime⟩
noncomputable def split : SplitData 676111 where
  t0 := Elkies28.K28Z007.datum161.translatedRoot
  t1 := Elkies28.K28Z007.datum162.translatedRoot
  t2 := Elkies28.K28Z007.datum163.translatedRoot
  exponent := Elkies28.K28Z007.datum161.exponent
  root0 := Elkies28.K28Z007.datum161.root
  root1 := Elkies28.K28Z007.datum162.root
  root2 := Elkies28.K28Z007.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54578, by decide⟩ ⟨54579, by decide⟩ ⟨54580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142732) = [(54578, 2), (54579, 2), (54580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum161 (mem272 Elkies28.K28Z007.datum161 hm0) ⟨54578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum162 (mem272 Elkies28.K28Z007.datum162 hm1) ⟨54579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum163 (mem272 Elkies28.K28Z007.datum163 hm2) ⟨54580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142732

namespace Row142733
local instance : Fact (Nat.Prime 676171) := ⟨Elkies28.K28Z007.datum164.prime⟩
noncomputable def split : SplitData 676171 where
  t0 := Elkies28.K28Z007.datum164.translatedRoot
  t1 := Elkies28.K28Z007.datum165.translatedRoot
  t2 := Elkies28.K28Z007.datum166.translatedRoot
  exponent := Elkies28.K28Z007.datum164.exponent
  root0 := Elkies28.K28Z007.datum164.root
  root1 := Elkies28.K28Z007.datum165.root
  root2 := Elkies28.K28Z007.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54581, by decide⟩ ⟨54582, by decide⟩ ⟨54583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142733) = [(54581, 2), (54582, 2), (54583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum164 (mem272 Elkies28.K28Z007.datum164 hm0) ⟨54581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum165 (mem272 Elkies28.K28Z007.datum165 hm1) ⟨54582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum166 (mem272 Elkies28.K28Z007.datum166 hm2) ⟨54583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142733

namespace Row142734
local instance : Fact (Nat.Prime 676217) := ⟨Elkies28.K28Z007.datum168.prime⟩
noncomputable def split : SplitData 676217 where
  t0 := Elkies28.K28Z007.datum168.translatedRoot
  t1 := Elkies28.K28Z007.datum169.translatedRoot
  t2 := Elkies28.K28Z007.datum170.translatedRoot
  exponent := Elkies28.K28Z007.datum168.exponent
  root0 := Elkies28.K28Z007.datum168.root
  root1 := Elkies28.K28Z007.datum169.root
  root2 := Elkies28.K28Z007.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54585, by decide⟩ ⟨54586, by decide⟩ ⟨54587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142734) = [(54585, 2), (54586, 2), (54587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum168 (mem272 Elkies28.K28Z007.datum168 hm0) ⟨54585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum169 (mem272 Elkies28.K28Z007.datum169 hm1) ⟨54586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum170 (mem272 Elkies28.K28Z007.datum170 hm2) ⟨54587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142734

namespace Row142735
local instance : Fact (Nat.Prime 676241) := ⟨Elkies28.K28Z007.datum172.prime⟩
noncomputable def split : SplitData 676241 where
  t0 := Elkies28.K28Z007.datum172.translatedRoot
  t1 := Elkies28.K28Z007.datum173.translatedRoot
  t2 := Elkies28.K28Z007.datum174.translatedRoot
  exponent := Elkies28.K28Z007.datum172.exponent
  root0 := Elkies28.K28Z007.datum172.root
  root1 := Elkies28.K28Z007.datum173.root
  root2 := Elkies28.K28Z007.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54589, by decide⟩ ⟨54590, by decide⟩ ⟨54591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142735) = [(54589, 2), (54590, 2), (54591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum172 (mem272 Elkies28.K28Z007.datum172 hm0) ⟨54589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum173 (mem272 Elkies28.K28Z007.datum173 hm1) ⟨54590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum174 (mem272 Elkies28.K28Z007.datum174 hm2) ⟨54591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142735

namespace Row142736
local instance : Fact (Nat.Prime 676259) := ⟨Elkies28.K28Z007.datum175.prime⟩
noncomputable def split : SplitData 676259 where
  t0 := Elkies28.K28Z007.datum175.translatedRoot
  t1 := Elkies28.K28Z007.datum176.translatedRoot
  t2 := Elkies28.K28Z007.datum177.translatedRoot
  exponent := Elkies28.K28Z007.datum175.exponent
  root0 := Elkies28.K28Z007.datum175.root
  root1 := Elkies28.K28Z007.datum176.root
  root2 := Elkies28.K28Z007.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54592, by decide⟩ ⟨54593, by decide⟩ ⟨54594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142736) = [(54592, 2), (54593, 2), (54594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum175 (mem272 Elkies28.K28Z007.datum175 hm0) ⟨54592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum176 (mem272 Elkies28.K28Z007.datum176 hm1) ⟨54593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum177 (mem272 Elkies28.K28Z007.datum177 hm2) ⟨54594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142736

namespace Row142737
local instance : Fact (Nat.Prime 676289) := ⟨Elkies28.K28Z007.datum179.prime⟩
noncomputable def split : SplitData 676289 where
  t0 := Elkies28.K28Z007.datum179.translatedRoot
  t1 := Elkies28.K28Z007.datum180.translatedRoot
  t2 := Elkies28.K28Z007.datum181.translatedRoot
  exponent := Elkies28.K28Z007.datum179.exponent
  root0 := Elkies28.K28Z007.datum179.root
  root1 := Elkies28.K28Z007.datum180.root
  root2 := Elkies28.K28Z007.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54596, by decide⟩ ⟨54597, by decide⟩ ⟨54598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142737) = [(54596, 2), (54597, 2), (54598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ Elkies28.K28C272.rawData := by simp [Elkies28.K28C272.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum179 (mem272 Elkies28.K28Z007.datum179 hm0) ⟨54596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum180 (mem272 Elkies28.K28Z007.datum180 hm1) ⟨54597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum181 (mem272 Elkies28.K28Z007.datum181 hm2) ⟨54598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142737

namespace Row142738
local instance : Fact (Nat.Prime 676339) := ⟨Elkies28.K28Z007.datum184.prime⟩
noncomputable def split : SplitData 676339 where
  t0 := Elkies28.K28Z007.datum184.translatedRoot
  t1 := Elkies28.K28Z007.datum185.translatedRoot
  t2 := Elkies28.K28Z007.datum186.translatedRoot
  exponent := Elkies28.K28Z007.datum184.exponent
  root0 := Elkies28.K28Z007.datum184.root
  root1 := Elkies28.K28Z007.datum185.root
  root2 := Elkies28.K28Z007.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54601, by decide⟩ ⟨54602, by decide⟩ ⟨54603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142738) = [(54601, 2), (54602, 2), (54603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum184 (mem273 Elkies28.K28Z007.datum184 hm0) ⟨54601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum185 (mem273 Elkies28.K28Z007.datum185 hm1) ⟨54602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum186 (mem273 Elkies28.K28Z007.datum186 hm2) ⟨54603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142738

namespace Row142739
local instance : Fact (Nat.Prime 676363) := ⟨Elkies28.K28Z007.datum187.prime⟩
noncomputable def split : SplitData 676363 where
  t0 := Elkies28.K28Z007.datum187.translatedRoot
  t1 := Elkies28.K28Z007.datum188.translatedRoot
  t2 := Elkies28.K28Z007.datum189.translatedRoot
  exponent := Elkies28.K28Z007.datum187.exponent
  root0 := Elkies28.K28Z007.datum187.root
  root1 := Elkies28.K28Z007.datum188.root
  root2 := Elkies28.K28Z007.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54604, by decide⟩ ⟨54605, by decide⟩ ⟨54606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142739) = [(54604, 2), (54605, 2), (54606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum187 (mem273 Elkies28.K28Z007.datum187 hm0) ⟨54604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum188 (mem273 Elkies28.K28Z007.datum188 hm1) ⟨54605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum189 (mem273 Elkies28.K28Z007.datum189 hm2) ⟨54606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142739

namespace Row142740
local instance : Fact (Nat.Prime 676409) := ⟨Elkies28.K28Z007.datum191.prime⟩
noncomputable def split : SplitData 676409 where
  t0 := Elkies28.K28Z007.datum191.translatedRoot
  t1 := Elkies28.K28Z007.datum192.translatedRoot
  t2 := Elkies28.K28Z007.datum193.translatedRoot
  exponent := Elkies28.K28Z007.datum191.exponent
  root0 := Elkies28.K28Z007.datum191.root
  root1 := Elkies28.K28Z007.datum192.root
  root2 := Elkies28.K28Z007.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54608, by decide⟩ ⟨54609, by decide⟩ ⟨54610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142740) = [(54608, 2), (54609, 2), (54610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum191 (mem273 Elkies28.K28Z007.datum191 hm0) ⟨54608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum192 (mem273 Elkies28.K28Z007.datum192 hm1) ⟨54609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum193 (mem273 Elkies28.K28Z007.datum193 hm2) ⟨54610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142740

namespace Row142741
local instance : Fact (Nat.Prime 676703) := ⟨Elkies28.K28Z007.datum201.prime⟩
noncomputable def split : SplitData 676703 where
  t0 := Elkies28.K28Z007.datum201.translatedRoot
  t1 := Elkies28.K28Z007.datum202.translatedRoot
  t2 := Elkies28.K28Z007.datum203.translatedRoot
  exponent := Elkies28.K28Z007.datum201.exponent
  root0 := Elkies28.K28Z007.datum201.root
  root1 := Elkies28.K28Z007.datum202.root
  root2 := Elkies28.K28Z007.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54618, by decide⟩ ⟨54619, by decide⟩ ⟨54620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142741) = [(54618, 2), (54619, 2), (54620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum201 (mem273 Elkies28.K28Z007.datum201 hm0) ⟨54618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum202 (mem273 Elkies28.K28Z007.datum202 hm1) ⟨54619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum203 (mem273 Elkies28.K28Z007.datum203 hm2) ⟨54620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142741

namespace Row142742
local instance : Fact (Nat.Prime 676751) := ⟨Elkies28.K28Z007.datum207.prime⟩
noncomputable def split : SplitData 676751 where
  t0 := Elkies28.K28Z007.datum207.translatedRoot
  t1 := Elkies28.K28Z007.datum208.translatedRoot
  t2 := Elkies28.K28Z007.datum209.translatedRoot
  exponent := Elkies28.K28Z007.datum207.exponent
  root0 := Elkies28.K28Z007.datum207.root
  root1 := Elkies28.K28Z007.datum208.root
  root2 := Elkies28.K28Z007.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54624, by decide⟩ ⟨54625, by decide⟩ ⟨54626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142742) = [(54624, 2), (54625, 2), (54626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum207 (mem273 Elkies28.K28Z007.datum207 hm0) ⟨54624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum208 (mem273 Elkies28.K28Z007.datum208 hm1) ⟨54625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum209 (mem273 Elkies28.K28Z007.datum209 hm2) ⟨54626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142742

namespace Row142743
local instance : Fact (Nat.Prime 676763) := ⟨Elkies28.K28Z007.datum210.prime⟩
noncomputable def split : SplitData 676763 where
  t0 := Elkies28.K28Z007.datum210.translatedRoot
  t1 := Elkies28.K28Z007.datum211.translatedRoot
  t2 := Elkies28.K28Z007.datum212.translatedRoot
  exponent := Elkies28.K28Z007.datum210.exponent
  root0 := Elkies28.K28Z007.datum210.root
  root1 := Elkies28.K28Z007.datum211.root
  root2 := Elkies28.K28Z007.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54627, by decide⟩ ⟨54628, by decide⟩ ⟨54629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142743) = [(54627, 2), (54628, 2), (54629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum210 (mem273 Elkies28.K28Z007.datum210 hm0) ⟨54627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum211 (mem273 Elkies28.K28Z007.datum211 hm1) ⟨54628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum212 (mem273 Elkies28.K28Z007.datum212 hm2) ⟨54629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142743

namespace Row142744
local instance : Fact (Nat.Prime 676771) := ⟨Elkies28.K28Z007.datum213.prime⟩
noncomputable def split : SplitData 676771 where
  t0 := Elkies28.K28Z007.datum213.translatedRoot
  t1 := Elkies28.K28Z007.datum214.translatedRoot
  t2 := Elkies28.K28Z007.datum215.translatedRoot
  exponent := Elkies28.K28Z007.datum213.exponent
  root0 := Elkies28.K28Z007.datum213.root
  root1 := Elkies28.K28Z007.datum214.root
  root2 := Elkies28.K28Z007.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54630, by decide⟩ ⟨54631, by decide⟩ ⟨54632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142744) = [(54630, 2), (54631, 2), (54632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum213 (mem273 Elkies28.K28Z007.datum213 hm0) ⟨54630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum214 (mem273 Elkies28.K28Z007.datum214 hm1) ⟨54631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum215 (mem273 Elkies28.K28Z007.datum215 hm2) ⟨54632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142744

namespace Row142745
local instance : Fact (Nat.Prime 676903) := ⟨Elkies28.K28Z007.datum219.prime⟩
noncomputable def split : SplitData 676903 where
  t0 := Elkies28.K28Z007.datum219.translatedRoot
  t1 := Elkies28.K28Z007.datum220.translatedRoot
  t2 := Elkies28.K28Z007.datum221.translatedRoot
  exponent := Elkies28.K28Z007.datum219.exponent
  root0 := Elkies28.K28Z007.datum219.root
  root1 := Elkies28.K28Z007.datum220.root
  root2 := Elkies28.K28Z007.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54636, by decide⟩ ⟨54637, by decide⟩ ⟨54638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142745) = [(54636, 2), (54637, 2), (54638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum219 (mem273 Elkies28.K28Z007.datum219 hm0) ⟨54636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum220 (mem273 Elkies28.K28Z007.datum220 hm1) ⟨54637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum221 (mem273 Elkies28.K28Z007.datum221 hm2) ⟨54638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142745

namespace Row142746
local instance : Fact (Nat.Prime 676909) := ⟨Elkies28.K28Z007.datum222.prime⟩
noncomputable def split : SplitData 676909 where
  t0 := Elkies28.K28Z007.datum222.translatedRoot
  t1 := Elkies28.K28Z007.datum223.translatedRoot
  t2 := Elkies28.K28Z007.datum224.translatedRoot
  exponent := Elkies28.K28Z007.datum222.exponent
  root0 := Elkies28.K28Z007.datum222.root
  root1 := Elkies28.K28Z007.datum223.root
  root2 := Elkies28.K28Z007.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54639, by decide⟩ ⟨54640, by decide⟩ ⟨54641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142746) = [(54639, 2), (54640, 2), (54641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum222 (mem273 Elkies28.K28Z007.datum222 hm0) ⟨54639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum223 (mem273 Elkies28.K28Z007.datum223 hm1) ⟨54640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum224 (mem273 Elkies28.K28Z007.datum224 hm2) ⟨54641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142746

namespace Row142747
local instance : Fact (Nat.Prime 676943) := ⟨Elkies28.K28Z007.datum227.prime⟩
noncomputable def split : SplitData 676943 where
  t0 := Elkies28.K28Z007.datum227.translatedRoot
  t1 := Elkies28.K28Z007.datum228.translatedRoot
  t2 := Elkies28.K28Z007.datum229.translatedRoot
  exponent := Elkies28.K28Z007.datum227.exponent
  root0 := Elkies28.K28Z007.datum227.root
  root1 := Elkies28.K28Z007.datum228.root
  root2 := Elkies28.K28Z007.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54644, by decide⟩ ⟨54645, by decide⟩ ⟨54646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142747) = [(54644, 2), (54645, 2), (54646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum227 (mem273 Elkies28.K28Z007.datum227 hm0) ⟨54644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum228 (mem273 Elkies28.K28Z007.datum228 hm1) ⟨54645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum229 (mem273 Elkies28.K28Z007.datum229 hm2) ⟨54646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142747

def part000 : List (Fin 149155) := [rowFin 142648, rowFin 142649, rowFin 142650, rowFin 142651, rowFin 142652, rowFin 142653, rowFin 142654, rowFin 142655, rowFin 142656, rowFin 142657]

def part001 : List (Fin 149155) := [rowFin 142658, rowFin 142659, rowFin 142660, rowFin 142661, rowFin 142662, rowFin 142663, rowFin 142664, rowFin 142665, rowFin 142666, rowFin 142667]

def part002 : List (Fin 149155) := [rowFin 142668, rowFin 142669, rowFin 142670, rowFin 142671, rowFin 142672, rowFin 142673, rowFin 142674, rowFin 142675, rowFin 142676, rowFin 142677]

def part003 : List (Fin 149155) := [rowFin 142678, rowFin 142679, rowFin 142680, rowFin 142681, rowFin 142682, rowFin 142683, rowFin 142684, rowFin 142685, rowFin 142686, rowFin 142687]

def part004 : List (Fin 149155) := [rowFin 142688, rowFin 142689, rowFin 142690, rowFin 142691, rowFin 142692, rowFin 142693, rowFin 142694, rowFin 142695, rowFin 142696, rowFin 142697]

def part005 : List (Fin 149155) := [rowFin 142698, rowFin 142699, rowFin 142700, rowFin 142701, rowFin 142702, rowFin 142703, rowFin 142704, rowFin 142705, rowFin 142706, rowFin 142707]

def part006 : List (Fin 149155) := [rowFin 142708, rowFin 142709, rowFin 142710, rowFin 142711, rowFin 142712, rowFin 142713, rowFin 142714, rowFin 142715, rowFin 142716, rowFin 142717]

def part007 : List (Fin 149155) := [rowFin 142718, rowFin 142719, rowFin 142720, rowFin 142721, rowFin 142722, rowFin 142723, rowFin 142724, rowFin 142725, rowFin 142726, rowFin 142727]

def part008 : List (Fin 149155) := [rowFin 142728, rowFin 142729, rowFin 142730, rowFin 142731, rowFin 142732, rowFin 142733, rowFin 142734, rowFin 142735, rowFin 142736, rowFin 142737]

def part009 : List (Fin 149155) := [rowFin 142738, rowFin 142739, rowFin 142740, rowFin 142741, rowFin 142742, rowFin 142743, rowFin 142744, rowFin 142745, rowFin 142746, rowFin 142747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142648.done (And.intro Row142649.done (And.intro Row142650.done (And.intro Row142651.done (And.intro Row142652.done (And.intro Row142653.done (And.intro Row142654.done (And.intro Row142655.done (And.intro Row142656.done (Row142657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142658.done (And.intro Row142659.done (And.intro Row142660.done (And.intro Row142661.done (And.intro Row142662.done (And.intro Row142663.done (And.intro Row142664.done (And.intro Row142665.done (And.intro Row142666.done (Row142667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142668.done (And.intro Row142669.done (And.intro Row142670.done (And.intro Row142671.done (And.intro Row142672.done (And.intro Row142673.done (And.intro Row142674.done (And.intro Row142675.done (And.intro Row142676.done (Row142677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142678.done (And.intro Row142679.done (And.intro Row142680.done (And.intro Row142681.done (And.intro Row142682.done (And.intro Row142683.done (And.intro Row142684.done (And.intro Row142685.done (And.intro Row142686.done (Row142687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142688.done (And.intro Row142689.done (And.intro Row142690.done (And.intro Row142691.done (And.intro Row142692.done (And.intro Row142693.done (And.intro Row142694.done (And.intro Row142695.done (And.intro Row142696.done (Row142697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142698.done (And.intro Row142699.done (And.intro Row142700.done (And.intro Row142701.done (And.intro Row142702.done (And.intro Row142703.done (And.intro Row142704.done (And.intro Row142705.done (And.intro Row142706.done (Row142707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142708.done (And.intro Row142709.done (And.intro Row142710.done (And.intro Row142711.done (And.intro Row142712.done (And.intro Row142713.done (And.intro Row142714.done (And.intro Row142715.done (And.intro Row142716.done (Row142717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142718.done (And.intro Row142719.done (And.intro Row142720.done (And.intro Row142721.done (And.intro Row142722.done (And.intro Row142723.done (And.intro Row142724.done (And.intro Row142725.done (And.intro Row142726.done (Row142727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142728.done (And.intro Row142729.done (And.intro Row142730.done (And.intro Row142731.done (And.intro Row142732.done (And.intro Row142733.done (And.intro Row142734.done (And.intro Row142735.done (And.intro Row142736.done (Row142737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142738.done (And.intro Row142739.done (And.intro Row142740.done (And.intro Row142741.done (And.intro Row142742.done (And.intro Row142743.done (And.intro Row142744.done (And.intro Row142745.done (And.intro Row142746.done (Row142747.done)))))))))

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
end Elkies28.ScalarShards.G091
