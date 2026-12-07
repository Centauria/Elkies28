import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z038
import roots.K28Z039

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G145
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem431 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C431.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))

private lemma mem432 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C432.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))

private lemma mem433 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C433.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row148048
local instance : Fact (Nat.Prime 1107319) := ⟨Elkies28.K28Z038.datum785.prime⟩
noncomputable def split : SplitData 1107319 where
  t0 := Elkies28.K28Z038.datum785.translatedRoot
  t1 := Elkies28.K28Z038.datum786.translatedRoot
  t2 := Elkies28.K28Z038.datum787.translatedRoot
  exponent := Elkies28.K28Z038.datum785.exponent
  root0 := Elkies28.K28Z038.datum785.root
  root1 := Elkies28.K28Z038.datum786.root
  root2 := Elkies28.K28Z038.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86202, by decide⟩ ⟨86203, by decide⟩ ⟨86204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148048) = [(86202, 2), (86203, 2), (86204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum785 (mem431 Elkies28.K28Z038.datum785 hm0) ⟨86202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum786 (mem431 Elkies28.K28Z038.datum786 hm1) ⟨86203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum787 (mem431 Elkies28.K28Z038.datum787 hm2) ⟨86204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148048

namespace Row148049
local instance : Fact (Nat.Prime 1107439) := ⟨Elkies28.K28Z038.datum794.prime⟩
noncomputable def split : SplitData 1107439 where
  t0 := Elkies28.K28Z038.datum794.translatedRoot
  t1 := Elkies28.K28Z038.datum795.translatedRoot
  t2 := Elkies28.K28Z038.datum796.translatedRoot
  exponent := Elkies28.K28Z038.datum794.exponent
  root0 := Elkies28.K28Z038.datum794.root
  root1 := Elkies28.K28Z038.datum795.root
  root2 := Elkies28.K28Z038.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86211, by decide⟩ ⟨86212, by decide⟩ ⟨86213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148049) = [(86211, 2), (86212, 2), (86213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum794 (mem431 Elkies28.K28Z038.datum794 hm0) ⟨86211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum795 (mem431 Elkies28.K28Z038.datum795 hm1) ⟨86212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum796 (mem431 Elkies28.K28Z038.datum796 hm2) ⟨86213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148049

namespace Row148050
local instance : Fact (Nat.Prime 1107583) := ⟨Elkies28.K28Z038.datum802.prime⟩
noncomputable def split : SplitData 1107583 where
  t0 := Elkies28.K28Z038.datum802.translatedRoot
  t1 := Elkies28.K28Z038.datum803.translatedRoot
  t2 := Elkies28.K28Z038.datum804.translatedRoot
  exponent := Elkies28.K28Z038.datum802.exponent
  root0 := Elkies28.K28Z038.datum802.root
  root1 := Elkies28.K28Z038.datum803.root
  root2 := Elkies28.K28Z038.datum804.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86219, by decide⟩ ⟨86220, by decide⟩ ⟨86221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148050) = [(86219, 2), (86220, 2), (86221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum802 (mem431 Elkies28.K28Z038.datum802 hm0) ⟨86219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum803 (mem431 Elkies28.K28Z038.datum803 hm1) ⟨86220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum804 (mem431 Elkies28.K28Z038.datum804 hm2) ⟨86221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148050

namespace Row148051
local instance : Fact (Nat.Prime 1107677) := ⟨Elkies28.K28Z038.datum807.prime⟩
noncomputable def split : SplitData 1107677 where
  t0 := Elkies28.K28Z038.datum807.translatedRoot
  t1 := Elkies28.K28Z038.datum808.translatedRoot
  t2 := Elkies28.K28Z038.datum809.translatedRoot
  exponent := Elkies28.K28Z038.datum807.exponent
  root0 := Elkies28.K28Z038.datum807.root
  root1 := Elkies28.K28Z038.datum808.root
  root2 := Elkies28.K28Z038.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86224, by decide⟩ ⟨86225, by decide⟩ ⟨86226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148051) = [(86224, 2), (86225, 2), (86226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum807 (mem431 Elkies28.K28Z038.datum807 hm0) ⟨86224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum808 (mem431 Elkies28.K28Z038.datum808 hm1) ⟨86225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum809 (mem431 Elkies28.K28Z038.datum809 hm2) ⟨86226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148051

namespace Row148052
local instance : Fact (Nat.Prime 1107881) := ⟨Elkies28.K28Z038.datum821.prime⟩
noncomputable def split : SplitData 1107881 where
  t0 := Elkies28.K28Z038.datum821.translatedRoot
  t1 := Elkies28.K28Z038.datum822.translatedRoot
  t2 := Elkies28.K28Z038.datum823.translatedRoot
  exponent := Elkies28.K28Z038.datum821.exponent
  root0 := Elkies28.K28Z038.datum821.root
  root1 := Elkies28.K28Z038.datum822.root
  root2 := Elkies28.K28Z038.datum823.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86238, by decide⟩ ⟨86239, by decide⟩ ⟨86240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148052) = [(86238, 2), (86239, 2), (86240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum821 (mem431 Elkies28.K28Z038.datum821 hm0) ⟨86238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum822 (mem431 Elkies28.K28Z038.datum822 hm1) ⟨86239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum823 (mem431 Elkies28.K28Z038.datum823 hm2) ⟨86240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148052

namespace Row148053
local instance : Fact (Nat.Prime 1107913) := ⟨Elkies28.K28Z038.datum825.prime⟩
noncomputable def split : SplitData 1107913 where
  t0 := Elkies28.K28Z038.datum825.translatedRoot
  t1 := Elkies28.K28Z038.datum826.translatedRoot
  t2 := Elkies28.K28Z038.datum827.translatedRoot
  exponent := Elkies28.K28Z038.datum825.exponent
  root0 := Elkies28.K28Z038.datum825.root
  root1 := Elkies28.K28Z038.datum826.root
  root2 := Elkies28.K28Z038.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86242, by decide⟩ ⟨86243, by decide⟩ ⟨86244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148053) = [(86242, 2), (86243, 2), (86244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum825 (mem431 Elkies28.K28Z038.datum825 hm0) ⟨86242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum826 (mem431 Elkies28.K28Z038.datum826 hm1) ⟨86243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum827 (mem431 Elkies28.K28Z038.datum827 hm2) ⟨86244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148053

namespace Row148054
local instance : Fact (Nat.Prime 1107917) := ⟨Elkies28.K28Z038.datum828.prime⟩
noncomputable def split : SplitData 1107917 where
  t0 := Elkies28.K28Z038.datum828.translatedRoot
  t1 := Elkies28.K28Z038.datum829.translatedRoot
  t2 := Elkies28.K28Z038.datum830.translatedRoot
  exponent := Elkies28.K28Z038.datum828.exponent
  root0 := Elkies28.K28Z038.datum828.root
  root1 := Elkies28.K28Z038.datum829.root
  root2 := Elkies28.K28Z038.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86245, by decide⟩ ⟨86246, by decide⟩ ⟨86247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148054) = [(86245, 2), (86246, 2), (86247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum828 (mem431 Elkies28.K28Z038.datum828 hm0) ⟨86245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum829 (mem431 Elkies28.K28Z038.datum829 hm1) ⟨86246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum830 (mem431 Elkies28.K28Z038.datum830 hm2) ⟨86247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148054

namespace Row148055
local instance : Fact (Nat.Prime 1108007) := ⟨Elkies28.K28Z038.datum835.prime⟩
noncomputable def split : SplitData 1108007 where
  t0 := Elkies28.K28Z038.datum835.translatedRoot
  t1 := Elkies28.K28Z038.datum836.translatedRoot
  t2 := Elkies28.K28Z038.datum837.translatedRoot
  exponent := Elkies28.K28Z038.datum835.exponent
  root0 := Elkies28.K28Z038.datum835.root
  root1 := Elkies28.K28Z038.datum836.root
  root2 := Elkies28.K28Z038.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86252, by decide⟩ ⟨86253, by decide⟩ ⟨86254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148055) = [(86252, 2), (86253, 2), (86254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum835 (mem431 Elkies28.K28Z038.datum835 hm0) ⟨86252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum836 (mem431 Elkies28.K28Z038.datum836 hm1) ⟨86253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum837 (mem431 Elkies28.K28Z038.datum837 hm2) ⟨86254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148055

namespace Row148056
local instance : Fact (Nat.Prime 1108171) := ⟨Elkies28.K28Z038.datum845.prime⟩
noncomputable def split : SplitData 1108171 where
  t0 := Elkies28.K28Z038.datum845.translatedRoot
  t1 := Elkies28.K28Z038.datum846.translatedRoot
  t2 := Elkies28.K28Z038.datum847.translatedRoot
  exponent := Elkies28.K28Z038.datum845.exponent
  root0 := Elkies28.K28Z038.datum845.root
  root1 := Elkies28.K28Z038.datum846.root
  root2 := Elkies28.K28Z038.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86262, by decide⟩ ⟨86263, by decide⟩ ⟨86264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148056) = [(86262, 2), (86263, 2), (86264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum845 (mem431 Elkies28.K28Z038.datum845 hm0) ⟨86262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum846 (mem431 Elkies28.K28Z038.datum846 hm1) ⟨86263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum847 (mem431 Elkies28.K28Z038.datum847 hm2) ⟨86264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148056

namespace Row148057
local instance : Fact (Nat.Prime 1108241) := ⟨Elkies28.K28Z038.datum850.prime⟩
noncomputable def split : SplitData 1108241 where
  t0 := Elkies28.K28Z038.datum850.translatedRoot
  t1 := Elkies28.K28Z038.datum851.translatedRoot
  t2 := Elkies28.K28Z038.datum852.translatedRoot
  exponent := Elkies28.K28Z038.datum850.exponent
  root0 := Elkies28.K28Z038.datum850.root
  root1 := Elkies28.K28Z038.datum851.root
  root2 := Elkies28.K28Z038.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86267, by decide⟩ ⟨86268, by decide⟩ ⟨86269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148057) = [(86267, 2), (86268, 2), (86269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum850 (mem431 Elkies28.K28Z038.datum850 hm0) ⟨86267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum851 (mem431 Elkies28.K28Z038.datum851 hm1) ⟨86268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum852 (mem431 Elkies28.K28Z038.datum852 hm2) ⟨86269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148057

namespace Row148058
local instance : Fact (Nat.Prime 1108321) := ⟨Elkies28.K28Z038.datum856.prime⟩
noncomputable def split : SplitData 1108321 where
  t0 := Elkies28.K28Z038.datum856.translatedRoot
  t1 := Elkies28.K28Z038.datum857.translatedRoot
  t2 := Elkies28.K28Z038.datum858.translatedRoot
  exponent := Elkies28.K28Z038.datum856.exponent
  root0 := Elkies28.K28Z038.datum856.root
  root1 := Elkies28.K28Z038.datum857.root
  root2 := Elkies28.K28Z038.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86273, by decide⟩ ⟨86274, by decide⟩ ⟨86275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148058) = [(86273, 2), (86274, 2), (86275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum856 (mem431 Elkies28.K28Z038.datum856 hm0) ⟨86273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum857 (mem431 Elkies28.K28Z038.datum857 hm1) ⟨86274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum858 (mem431 Elkies28.K28Z038.datum858 hm2) ⟨86275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148058

namespace Row148059
local instance : Fact (Nat.Prime 1108469) := ⟨Elkies28.K28Z038.datum867.prime⟩
noncomputable def split : SplitData 1108469 where
  t0 := Elkies28.K28Z038.datum867.translatedRoot
  t1 := Elkies28.K28Z038.datum868.translatedRoot
  t2 := Elkies28.K28Z038.datum869.translatedRoot
  exponent := Elkies28.K28Z038.datum867.exponent
  root0 := Elkies28.K28Z038.datum867.root
  root1 := Elkies28.K28Z038.datum868.root
  root2 := Elkies28.K28Z038.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86284, by decide⟩ ⟨86285, by decide⟩ ⟨86286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148059) = [(86284, 2), (86285, 2), (86286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum867 (mem431 Elkies28.K28Z038.datum867 hm0) ⟨86284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum868 (mem431 Elkies28.K28Z038.datum868 hm1) ⟨86285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum869 (mem431 Elkies28.K28Z038.datum869 hm2) ⟨86286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148059

namespace Row148060
local instance : Fact (Nat.Prime 1108489) := ⟨Elkies28.K28Z038.datum872.prime⟩
noncomputable def split : SplitData 1108489 where
  t0 := Elkies28.K28Z038.datum872.translatedRoot
  t1 := Elkies28.K28Z038.datum873.translatedRoot
  t2 := Elkies28.K28Z038.datum874.translatedRoot
  exponent := Elkies28.K28Z038.datum872.exponent
  root0 := Elkies28.K28Z038.datum872.root
  root1 := Elkies28.K28Z038.datum873.root
  root2 := Elkies28.K28Z038.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86289, by decide⟩ ⟨86290, by decide⟩ ⟨86291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148060) = [(86289, 2), (86290, 2), (86291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum872 (mem431 Elkies28.K28Z038.datum872 hm0) ⟨86289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum873 (mem431 Elkies28.K28Z038.datum873 hm1) ⟨86290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum874 (mem431 Elkies28.K28Z038.datum874 hm2) ⟨86291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148060

namespace Row148061
local instance : Fact (Nat.Prime 1108579) := ⟨Elkies28.K28Z038.datum879.prime⟩
noncomputable def split : SplitData 1108579 where
  t0 := Elkies28.K28Z038.datum879.translatedRoot
  t1 := Elkies28.K28Z038.datum880.translatedRoot
  t2 := Elkies28.K28Z038.datum881.translatedRoot
  exponent := Elkies28.K28Z038.datum879.exponent
  root0 := Elkies28.K28Z038.datum879.root
  root1 := Elkies28.K28Z038.datum880.root
  root2 := Elkies28.K28Z038.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86296, by decide⟩ ⟨86297, by decide⟩ ⟨86298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148061) = [(86296, 2), (86297, 2), (86298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum879 (mem431 Elkies28.K28Z038.datum879 hm0) ⟨86296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum880 (mem431 Elkies28.K28Z038.datum880 hm1) ⟨86297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum881 (mem431 Elkies28.K28Z038.datum881 hm2) ⟨86298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148061

namespace Row148062
local instance : Fact (Nat.Prime 1108609) := ⟨Elkies28.K28Z038.datum883.prime⟩
noncomputable def split : SplitData 1108609 where
  t0 := Elkies28.K28Z038.datum883.translatedRoot
  t1 := Elkies28.K28Z038.datum884.translatedRoot
  t2 := Elkies28.K28Z038.datum885.translatedRoot
  exponent := Elkies28.K28Z038.datum883.exponent
  root0 := Elkies28.K28Z038.datum883.root
  root1 := Elkies28.K28Z038.datum884.root
  root2 := Elkies28.K28Z038.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86300, by decide⟩ ⟨86301, by decide⟩ ⟨86302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148062) = [(86300, 2), (86301, 2), (86302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum883 (mem431 Elkies28.K28Z038.datum883 hm0) ⟨86300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum884 (mem431 Elkies28.K28Z038.datum884 hm1) ⟨86301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum885 (mem431 Elkies28.K28Z038.datum885 hm2) ⟨86302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148062

namespace Row148063
local instance : Fact (Nat.Prime 1108619) := ⟨Elkies28.K28Z038.datum886.prime⟩
noncomputable def split : SplitData 1108619 where
  t0 := Elkies28.K28Z038.datum886.translatedRoot
  t1 := Elkies28.K28Z038.datum887.translatedRoot
  t2 := Elkies28.K28Z038.datum888.translatedRoot
  exponent := Elkies28.K28Z038.datum886.exponent
  root0 := Elkies28.K28Z038.datum886.root
  root1 := Elkies28.K28Z038.datum887.root
  root2 := Elkies28.K28Z038.datum888.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86303, by decide⟩ ⟨86304, by decide⟩ ⟨86305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148063) = [(86303, 2), (86304, 2), (86305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum886 (mem431 Elkies28.K28Z038.datum886 hm0) ⟨86303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum887 (mem431 Elkies28.K28Z038.datum887 hm1) ⟨86304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum888 (mem431 Elkies28.K28Z038.datum888 hm2) ⟨86305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148063

namespace Row148064
local instance : Fact (Nat.Prime 1108717) := ⟨Elkies28.K28Z038.datum891.prime⟩
noncomputable def split : SplitData 1108717 where
  t0 := Elkies28.K28Z038.datum891.translatedRoot
  t1 := Elkies28.K28Z038.datum892.translatedRoot
  t2 := Elkies28.K28Z038.datum893.translatedRoot
  exponent := Elkies28.K28Z038.datum891.exponent
  root0 := Elkies28.K28Z038.datum891.root
  root1 := Elkies28.K28Z038.datum892.root
  root2 := Elkies28.K28Z038.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86308, by decide⟩ ⟨86309, by decide⟩ ⟨86310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148064) = [(86308, 2), (86309, 2), (86310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum891 (mem431 Elkies28.K28Z038.datum891 hm0) ⟨86308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum892 (mem431 Elkies28.K28Z038.datum892 hm1) ⟨86309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum893 (mem431 Elkies28.K28Z038.datum893 hm2) ⟨86310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148064

namespace Row148065
local instance : Fact (Nat.Prime 1108903) := ⟨Elkies28.K28Z038.datum903.prime⟩
noncomputable def split : SplitData 1108903 where
  t0 := Elkies28.K28Z038.datum903.translatedRoot
  t1 := Elkies28.K28Z038.datum904.translatedRoot
  t2 := Elkies28.K28Z038.datum905.translatedRoot
  exponent := Elkies28.K28Z038.datum903.exponent
  root0 := Elkies28.K28Z038.datum903.root
  root1 := Elkies28.K28Z038.datum904.root
  root2 := Elkies28.K28Z038.datum905.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86320, by decide⟩ ⟨86321, by decide⟩ ⟨86322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148065) = [(86320, 2), (86321, 2), (86322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum903 (mem431 Elkies28.K28Z038.datum903 hm0) ⟨86320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum904 (mem431 Elkies28.K28Z038.datum904 hm1) ⟨86321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum905 (mem431 Elkies28.K28Z038.datum905 hm2) ⟨86322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148065

namespace Row148066
local instance : Fact (Nat.Prime 1108909) := ⟨Elkies28.K28Z038.datum906.prime⟩
noncomputable def split : SplitData 1108909 where
  t0 := Elkies28.K28Z038.datum906.translatedRoot
  t1 := Elkies28.K28Z038.datum907.translatedRoot
  t2 := Elkies28.K28Z038.datum908.translatedRoot
  exponent := Elkies28.K28Z038.datum906.exponent
  root0 := Elkies28.K28Z038.datum906.root
  root1 := Elkies28.K28Z038.datum907.root
  root2 := Elkies28.K28Z038.datum908.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86323, by decide⟩ ⟨86324, by decide⟩ ⟨86325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148066) = [(86323, 2), (86324, 2), (86325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum906 (mem431 Elkies28.K28Z038.datum906 hm0) ⟨86323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum907 (mem431 Elkies28.K28Z038.datum907 hm1) ⟨86324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum908 (mem431 Elkies28.K28Z038.datum908 hm2) ⟨86325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148066

namespace Row148067
local instance : Fact (Nat.Prime 1109281) := ⟨Elkies28.K28Z038.datum924.prime⟩
noncomputable def split : SplitData 1109281 where
  t0 := Elkies28.K28Z038.datum924.translatedRoot
  t1 := Elkies28.K28Z038.datum925.translatedRoot
  t2 := Elkies28.K28Z038.datum926.translatedRoot
  exponent := Elkies28.K28Z038.datum924.exponent
  root0 := Elkies28.K28Z038.datum924.root
  root1 := Elkies28.K28Z038.datum925.root
  root2 := Elkies28.K28Z038.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86341, by decide⟩ ⟨86342, by decide⟩ ⟨86343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148067) = [(86341, 2), (86342, 2), (86343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum924 (mem431 Elkies28.K28Z038.datum924 hm0) ⟨86341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum925 (mem431 Elkies28.K28Z038.datum925 hm1) ⟨86342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum926 (mem431 Elkies28.K28Z038.datum926 hm2) ⟨86343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148067

namespace Row148068
local instance : Fact (Nat.Prime 1109363) := ⟨Elkies28.K28Z038.datum930.prime⟩
noncomputable def split : SplitData 1109363 where
  t0 := Elkies28.K28Z038.datum930.translatedRoot
  t1 := Elkies28.K28Z038.datum931.translatedRoot
  t2 := Elkies28.K28Z038.datum932.translatedRoot
  exponent := Elkies28.K28Z038.datum930.exponent
  root0 := Elkies28.K28Z038.datum930.root
  root1 := Elkies28.K28Z038.datum931.root
  root2 := Elkies28.K28Z038.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86347, by decide⟩ ⟨86348, by decide⟩ ⟨86349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148068) = [(86347, 2), (86348, 2), (86349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum930 (mem431 Elkies28.K28Z038.datum930 hm0) ⟨86347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum931 (mem431 Elkies28.K28Z038.datum931 hm1) ⟨86348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum932 (mem431 Elkies28.K28Z038.datum932 hm2) ⟨86349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148068

namespace Row148069
local instance : Fact (Nat.Prime 1109431) := ⟨Elkies28.K28Z038.datum937.prime⟩
noncomputable def split : SplitData 1109431 where
  t0 := Elkies28.K28Z038.datum937.translatedRoot
  t1 := Elkies28.K28Z038.datum938.translatedRoot
  t2 := Elkies28.K28Z038.datum939.translatedRoot
  exponent := Elkies28.K28Z038.datum937.exponent
  root0 := Elkies28.K28Z038.datum937.root
  root1 := Elkies28.K28Z038.datum938.root
  root2 := Elkies28.K28Z038.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86354, by decide⟩ ⟨86355, by decide⟩ ⟨86356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148069) = [(86354, 2), (86355, 2), (86356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum937 (mem431 Elkies28.K28Z038.datum937 hm0) ⟨86354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum938 (mem431 Elkies28.K28Z038.datum938 hm1) ⟨86355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum939 (mem431 Elkies28.K28Z038.datum939 hm2) ⟨86356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148069

namespace Row148070
local instance : Fact (Nat.Prime 1109477) := ⟨Elkies28.K28Z038.datum941.prime⟩
noncomputable def split : SplitData 1109477 where
  t0 := Elkies28.K28Z038.datum941.translatedRoot
  t1 := Elkies28.K28Z038.datum942.translatedRoot
  t2 := Elkies28.K28Z038.datum943.translatedRoot
  exponent := Elkies28.K28Z038.datum941.exponent
  root0 := Elkies28.K28Z038.datum941.root
  root1 := Elkies28.K28Z038.datum942.root
  root2 := Elkies28.K28Z038.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86358, by decide⟩ ⟨86359, by decide⟩ ⟨86360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148070) = [(86358, 2), (86359, 2), (86360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum941 (mem431 Elkies28.K28Z038.datum941 hm0) ⟨86358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum942 (mem431 Elkies28.K28Z038.datum942 hm1) ⟨86359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum943 (mem431 Elkies28.K28Z038.datum943 hm2) ⟨86360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148070

namespace Row148071
local instance : Fact (Nat.Prime 1109723) := ⟨Elkies28.K28Z038.datum953.prime⟩
noncomputable def split : SplitData 1109723 where
  t0 := Elkies28.K28Z038.datum953.translatedRoot
  t1 := Elkies28.K28Z038.datum954.translatedRoot
  t2 := Elkies28.K28Z038.datum955.translatedRoot
  exponent := Elkies28.K28Z038.datum953.exponent
  root0 := Elkies28.K28Z038.datum953.root
  root1 := Elkies28.K28Z038.datum954.root
  root2 := Elkies28.K28Z038.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86370, by decide⟩ ⟨86371, by decide⟩ ⟨86372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148071) = [(86370, 2), (86371, 2), (86372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum953 (mem431 Elkies28.K28Z038.datum953 hm0) ⟨86370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum954 (mem431 Elkies28.K28Z038.datum954 hm1) ⟨86371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum955 (mem431 Elkies28.K28Z038.datum955 hm2) ⟨86372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148071

namespace Row148072
local instance : Fact (Nat.Prime 1110041) := ⟨Elkies28.K28Z038.datum969.prime⟩
noncomputable def split : SplitData 1110041 where
  t0 := Elkies28.K28Z038.datum969.translatedRoot
  t1 := Elkies28.K28Z038.datum970.translatedRoot
  t2 := Elkies28.K28Z038.datum971.translatedRoot
  exponent := Elkies28.K28Z038.datum969.exponent
  root0 := Elkies28.K28Z038.datum969.root
  root1 := Elkies28.K28Z038.datum970.root
  root2 := Elkies28.K28Z038.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86386, by decide⟩ ⟨86387, by decide⟩ ⟨86388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148072) = [(86386, 2), (86387, 2), (86388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum969 (mem431 Elkies28.K28Z038.datum969 hm0) ⟨86386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum970 (mem431 Elkies28.K28Z038.datum970 hm1) ⟨86387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum971 (mem431 Elkies28.K28Z038.datum971 hm2) ⟨86388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148072

namespace Row148073
local instance : Fact (Nat.Prime 1110223) := ⟨Elkies28.K28Z038.datum977.prime⟩
noncomputable def split : SplitData 1110223 where
  t0 := Elkies28.K28Z038.datum977.translatedRoot
  t1 := Elkies28.K28Z038.datum978.translatedRoot
  t2 := Elkies28.K28Z038.datum979.translatedRoot
  exponent := Elkies28.K28Z038.datum977.exponent
  root0 := Elkies28.K28Z038.datum977.root
  root1 := Elkies28.K28Z038.datum978.root
  root2 := Elkies28.K28Z038.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86394, by decide⟩ ⟨86395, by decide⟩ ⟨86396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148073) = [(86394, 2), (86395, 2), (86396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ Elkies28.K28C431.rawData := by simp [Elkies28.K28C431.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum977 (mem431 Elkies28.K28Z038.datum977 hm0) ⟨86394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum978 (mem431 Elkies28.K28Z038.datum978 hm1) ⟨86395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum979 (mem431 Elkies28.K28Z038.datum979 hm2) ⟨86396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148073

namespace Row148074
local instance : Fact (Nat.Prime 1110313) := ⟨Elkies28.K28Z038.datum983.prime⟩
noncomputable def split : SplitData 1110313 where
  t0 := Elkies28.K28Z038.datum983.translatedRoot
  t1 := Elkies28.K28Z038.datum984.translatedRoot
  t2 := Elkies28.K28Z038.datum985.translatedRoot
  exponent := Elkies28.K28Z038.datum983.exponent
  root0 := Elkies28.K28Z038.datum983.root
  root1 := Elkies28.K28Z038.datum984.root
  root2 := Elkies28.K28Z038.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86400, by decide⟩ ⟨86401, by decide⟩ ⟨86402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148074) = [(86400, 2), (86401, 2), (86402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum983 (mem432 Elkies28.K28Z038.datum983 hm0) ⟨86400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum984 (mem432 Elkies28.K28Z038.datum984 hm1) ⟨86401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum985 (mem432 Elkies28.K28Z038.datum985 hm2) ⟨86402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148074

namespace Row148075
local instance : Fact (Nat.Prime 1110349) := ⟨Elkies28.K28Z038.datum987.prime⟩
noncomputable def split : SplitData 1110349 where
  t0 := Elkies28.K28Z038.datum987.translatedRoot
  t1 := Elkies28.K28Z038.datum988.translatedRoot
  t2 := Elkies28.K28Z038.datum989.translatedRoot
  exponent := Elkies28.K28Z038.datum987.exponent
  root0 := Elkies28.K28Z038.datum987.root
  root1 := Elkies28.K28Z038.datum988.root
  root2 := Elkies28.K28Z038.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86404, by decide⟩ ⟨86405, by decide⟩ ⟨86406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148075) = [(86404, 2), (86405, 2), (86406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum987 (mem432 Elkies28.K28Z038.datum987 hm0) ⟨86404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum988 (mem432 Elkies28.K28Z038.datum988 hm1) ⟨86405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum989 (mem432 Elkies28.K28Z038.datum989 hm2) ⟨86406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148075

namespace Row148076
local instance : Fact (Nat.Prime 1110517) := ⟨Elkies28.K28Z038.datum997.prime⟩
noncomputable def split : SplitData 1110517 where
  t0 := Elkies28.K28Z038.datum997.translatedRoot
  t1 := Elkies28.K28Z038.datum998.translatedRoot
  t2 := Elkies28.K28Z038.datum999.translatedRoot
  exponent := Elkies28.K28Z038.datum997.exponent
  root0 := Elkies28.K28Z038.datum997.root
  root1 := Elkies28.K28Z038.datum998.root
  root2 := Elkies28.K28Z038.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86414, by decide⟩ ⟨86415, by decide⟩ ⟨86416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148076) = [(86414, 2), (86415, 2), (86416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum997 (mem432 Elkies28.K28Z038.datum997 hm0) ⟨86414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum998 (mem432 Elkies28.K28Z038.datum998 hm1) ⟨86415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum999 (mem432 Elkies28.K28Z038.datum999 hm2) ⟨86416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148076

namespace Row148077
local instance : Fact (Nat.Prime 1110521) := ⟨Elkies28.K28Z039.datum000.prime⟩
noncomputable def split : SplitData 1110521 where
  t0 := Elkies28.K28Z039.datum000.translatedRoot
  t1 := Elkies28.K28Z039.datum001.translatedRoot
  t2 := Elkies28.K28Z039.datum002.translatedRoot
  exponent := Elkies28.K28Z039.datum000.exponent
  root0 := Elkies28.K28Z039.datum000.root
  root1 := Elkies28.K28Z039.datum001.root
  root2 := Elkies28.K28Z039.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86417, by decide⟩ ⟨86418, by decide⟩ ⟨86419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148077) = [(86417, 2), (86418, 2), (86419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum000 (mem432 Elkies28.K28Z039.datum000 hm0) ⟨86417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum001 (mem432 Elkies28.K28Z039.datum001 hm1) ⟨86418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum002 (mem432 Elkies28.K28Z039.datum002 hm2) ⟨86419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148077

namespace Row148078
local instance : Fact (Nat.Prime 1110523) := ⟨Elkies28.K28Z039.datum003.prime⟩
noncomputable def split : SplitData 1110523 where
  t0 := Elkies28.K28Z039.datum003.translatedRoot
  t1 := Elkies28.K28Z039.datum004.translatedRoot
  t2 := Elkies28.K28Z039.datum005.translatedRoot
  exponent := Elkies28.K28Z039.datum003.exponent
  root0 := Elkies28.K28Z039.datum003.root
  root1 := Elkies28.K28Z039.datum004.root
  root2 := Elkies28.K28Z039.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86420, by decide⟩ ⟨86421, by decide⟩ ⟨86422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148078) = [(86420, 2), (86421, 2), (86422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum003 (mem432 Elkies28.K28Z039.datum003 hm0) ⟨86420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum004 (mem432 Elkies28.K28Z039.datum004 hm1) ⟨86421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum005 (mem432 Elkies28.K28Z039.datum005 hm2) ⟨86422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148078

namespace Row148079
local instance : Fact (Nat.Prime 1110533) := ⟨Elkies28.K28Z039.datum006.prime⟩
noncomputable def split : SplitData 1110533 where
  t0 := Elkies28.K28Z039.datum006.translatedRoot
  t1 := Elkies28.K28Z039.datum007.translatedRoot
  t2 := Elkies28.K28Z039.datum008.translatedRoot
  exponent := Elkies28.K28Z039.datum006.exponent
  root0 := Elkies28.K28Z039.datum006.root
  root1 := Elkies28.K28Z039.datum007.root
  root2 := Elkies28.K28Z039.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86423, by decide⟩ ⟨86424, by decide⟩ ⟨86425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148079) = [(86423, 2), (86424, 2), (86425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum006 (mem432 Elkies28.K28Z039.datum006 hm0) ⟨86423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum007 (mem432 Elkies28.K28Z039.datum007 hm1) ⟨86424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum008 (mem432 Elkies28.K28Z039.datum008 hm2) ⟨86425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148079

namespace Row148080
local instance : Fact (Nat.Prime 1110541) := ⟨Elkies28.K28Z039.datum009.prime⟩
noncomputable def split : SplitData 1110541 where
  t0 := Elkies28.K28Z039.datum009.translatedRoot
  t1 := Elkies28.K28Z039.datum010.translatedRoot
  t2 := Elkies28.K28Z039.datum011.translatedRoot
  exponent := Elkies28.K28Z039.datum009.exponent
  root0 := Elkies28.K28Z039.datum009.root
  root1 := Elkies28.K28Z039.datum010.root
  root2 := Elkies28.K28Z039.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86426, by decide⟩ ⟨86427, by decide⟩ ⟨86428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148080) = [(86426, 2), (86427, 2), (86428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum009 (mem432 Elkies28.K28Z039.datum009 hm0) ⟨86426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum010 (mem432 Elkies28.K28Z039.datum010 hm1) ⟨86427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum011 (mem432 Elkies28.K28Z039.datum011 hm2) ⟨86428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148080

namespace Row148081
local instance : Fact (Nat.Prime 1110617) := ⟨Elkies28.K28Z039.datum016.prime⟩
noncomputable def split : SplitData 1110617 where
  t0 := Elkies28.K28Z039.datum016.translatedRoot
  t1 := Elkies28.K28Z039.datum017.translatedRoot
  t2 := Elkies28.K28Z039.datum018.translatedRoot
  exponent := Elkies28.K28Z039.datum016.exponent
  root0 := Elkies28.K28Z039.datum016.root
  root1 := Elkies28.K28Z039.datum017.root
  root2 := Elkies28.K28Z039.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86433, by decide⟩ ⟨86434, by decide⟩ ⟨86435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148081) = [(86433, 2), (86434, 2), (86435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum016 (mem432 Elkies28.K28Z039.datum016 hm0) ⟨86433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum017 (mem432 Elkies28.K28Z039.datum017 hm1) ⟨86434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum018 (mem432 Elkies28.K28Z039.datum018 hm2) ⟨86435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148081

namespace Row148082
local instance : Fact (Nat.Prime 1110719) := ⟨Elkies28.K28Z039.datum021.prime⟩
noncomputable def split : SplitData 1110719 where
  t0 := Elkies28.K28Z039.datum021.translatedRoot
  t1 := Elkies28.K28Z039.datum022.translatedRoot
  t2 := Elkies28.K28Z039.datum023.translatedRoot
  exponent := Elkies28.K28Z039.datum021.exponent
  root0 := Elkies28.K28Z039.datum021.root
  root1 := Elkies28.K28Z039.datum022.root
  root2 := Elkies28.K28Z039.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86438, by decide⟩ ⟨86439, by decide⟩ ⟨86440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148082) = [(86438, 2), (86439, 2), (86440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum021 (mem432 Elkies28.K28Z039.datum021 hm0) ⟨86438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum022 (mem432 Elkies28.K28Z039.datum022 hm1) ⟨86439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum023 (mem432 Elkies28.K28Z039.datum023 hm2) ⟨86440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148082

namespace Row148083
local instance : Fact (Nat.Prime 1110859) := ⟨Elkies28.K28Z039.datum029.prime⟩
noncomputable def split : SplitData 1110859 where
  t0 := Elkies28.K28Z039.datum029.translatedRoot
  t1 := Elkies28.K28Z039.datum030.translatedRoot
  t2 := Elkies28.K28Z039.datum031.translatedRoot
  exponent := Elkies28.K28Z039.datum029.exponent
  root0 := Elkies28.K28Z039.datum029.root
  root1 := Elkies28.K28Z039.datum030.root
  root2 := Elkies28.K28Z039.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86446, by decide⟩ ⟨86447, by decide⟩ ⟨86448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148083) = [(86446, 2), (86447, 2), (86448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum029 (mem432 Elkies28.K28Z039.datum029 hm0) ⟨86446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum030 (mem432 Elkies28.K28Z039.datum030 hm1) ⟨86447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum031 (mem432 Elkies28.K28Z039.datum031 hm2) ⟨86448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148083

namespace Row148084
local instance : Fact (Nat.Prime 1110943) := ⟨Elkies28.K28Z039.datum035.prime⟩
noncomputable def split : SplitData 1110943 where
  t0 := Elkies28.K28Z039.datum035.translatedRoot
  t1 := Elkies28.K28Z039.datum036.translatedRoot
  t2 := Elkies28.K28Z039.datum037.translatedRoot
  exponent := Elkies28.K28Z039.datum035.exponent
  root0 := Elkies28.K28Z039.datum035.root
  root1 := Elkies28.K28Z039.datum036.root
  root2 := Elkies28.K28Z039.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86452, by decide⟩ ⟨86453, by decide⟩ ⟨86454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148084) = [(86452, 2), (86453, 2), (86454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum035 (mem432 Elkies28.K28Z039.datum035 hm0) ⟨86452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum036 (mem432 Elkies28.K28Z039.datum036 hm1) ⟨86453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum037 (mem432 Elkies28.K28Z039.datum037 hm2) ⟨86454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148084

namespace Row148085
local instance : Fact (Nat.Prime 1110959) := ⟨Elkies28.K28Z039.datum039.prime⟩
noncomputable def split : SplitData 1110959 where
  t0 := Elkies28.K28Z039.datum039.translatedRoot
  t1 := Elkies28.K28Z039.datum040.translatedRoot
  t2 := Elkies28.K28Z039.datum041.translatedRoot
  exponent := Elkies28.K28Z039.datum039.exponent
  root0 := Elkies28.K28Z039.datum039.root
  root1 := Elkies28.K28Z039.datum040.root
  root2 := Elkies28.K28Z039.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86456, by decide⟩ ⟨86457, by decide⟩ ⟨86458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148085) = [(86456, 2), (86457, 2), (86458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum039 (mem432 Elkies28.K28Z039.datum039 hm0) ⟨86456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum040 (mem432 Elkies28.K28Z039.datum040 hm1) ⟨86457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum041 (mem432 Elkies28.K28Z039.datum041 hm2) ⟨86458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148085

namespace Row148086
local instance : Fact (Nat.Prime 1110973) := ⟨Elkies28.K28Z039.datum043.prime⟩
noncomputable def split : SplitData 1110973 where
  t0 := Elkies28.K28Z039.datum043.translatedRoot
  t1 := Elkies28.K28Z039.datum044.translatedRoot
  t2 := Elkies28.K28Z039.datum045.translatedRoot
  exponent := Elkies28.K28Z039.datum043.exponent
  root0 := Elkies28.K28Z039.datum043.root
  root1 := Elkies28.K28Z039.datum044.root
  root2 := Elkies28.K28Z039.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86460, by decide⟩ ⟨86461, by decide⟩ ⟨86462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148086) = [(86460, 2), (86461, 2), (86462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum043 (mem432 Elkies28.K28Z039.datum043 hm0) ⟨86460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum044 (mem432 Elkies28.K28Z039.datum044 hm1) ⟨86461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum045 (mem432 Elkies28.K28Z039.datum045 hm2) ⟨86462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148086

namespace Row148087
local instance : Fact (Nat.Prime 1111049) := ⟨Elkies28.K28Z039.datum050.prime⟩
noncomputable def split : SplitData 1111049 where
  t0 := Elkies28.K28Z039.datum050.translatedRoot
  t1 := Elkies28.K28Z039.datum051.translatedRoot
  t2 := Elkies28.K28Z039.datum052.translatedRoot
  exponent := Elkies28.K28Z039.datum050.exponent
  root0 := Elkies28.K28Z039.datum050.root
  root1 := Elkies28.K28Z039.datum051.root
  root2 := Elkies28.K28Z039.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86467, by decide⟩ ⟨86468, by decide⟩ ⟨86469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148087) = [(86467, 2), (86468, 2), (86469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum050 (mem432 Elkies28.K28Z039.datum050 hm0) ⟨86467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum051 (mem432 Elkies28.K28Z039.datum051 hm1) ⟨86468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum052 (mem432 Elkies28.K28Z039.datum052 hm2) ⟨86469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148087

namespace Row148088
local instance : Fact (Nat.Prime 1111081) := ⟨Elkies28.K28Z039.datum055.prime⟩
noncomputable def split : SplitData 1111081 where
  t0 := Elkies28.K28Z039.datum055.translatedRoot
  t1 := Elkies28.K28Z039.datum056.translatedRoot
  t2 := Elkies28.K28Z039.datum057.translatedRoot
  exponent := Elkies28.K28Z039.datum055.exponent
  root0 := Elkies28.K28Z039.datum055.root
  root1 := Elkies28.K28Z039.datum056.root
  root2 := Elkies28.K28Z039.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86472, by decide⟩ ⟨86473, by decide⟩ ⟨86474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148088) = [(86472, 2), (86473, 2), (86474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum055 (mem432 Elkies28.K28Z039.datum055 hm0) ⟨86472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum056 (mem432 Elkies28.K28Z039.datum056 hm1) ⟨86473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum057 (mem432 Elkies28.K28Z039.datum057 hm2) ⟨86474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148088

namespace Row148089
local instance : Fact (Nat.Prime 1111151) := ⟨Elkies28.K28Z039.datum060.prime⟩
noncomputable def split : SplitData 1111151 where
  t0 := Elkies28.K28Z039.datum060.translatedRoot
  t1 := Elkies28.K28Z039.datum061.translatedRoot
  t2 := Elkies28.K28Z039.datum062.translatedRoot
  exponent := Elkies28.K28Z039.datum060.exponent
  root0 := Elkies28.K28Z039.datum060.root
  root1 := Elkies28.K28Z039.datum061.root
  root2 := Elkies28.K28Z039.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86477, by decide⟩ ⟨86478, by decide⟩ ⟨86479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148089) = [(86477, 2), (86478, 2), (86479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum060 (mem432 Elkies28.K28Z039.datum060 hm0) ⟨86477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum061 (mem432 Elkies28.K28Z039.datum061 hm1) ⟨86478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum062 (mem432 Elkies28.K28Z039.datum062 hm2) ⟨86479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148089

namespace Row148090
local instance : Fact (Nat.Prime 1111157) := ⟨Elkies28.K28Z039.datum063.prime⟩
noncomputable def split : SplitData 1111157 where
  t0 := Elkies28.K28Z039.datum063.translatedRoot
  t1 := Elkies28.K28Z039.datum064.translatedRoot
  t2 := Elkies28.K28Z039.datum065.translatedRoot
  exponent := Elkies28.K28Z039.datum063.exponent
  root0 := Elkies28.K28Z039.datum063.root
  root1 := Elkies28.K28Z039.datum064.root
  root2 := Elkies28.K28Z039.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86480, by decide⟩ ⟨86481, by decide⟩ ⟨86482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148090) = [(86480, 2), (86481, 2), (86482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum063 (mem432 Elkies28.K28Z039.datum063 hm0) ⟨86480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum064 (mem432 Elkies28.K28Z039.datum064 hm1) ⟨86481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum065 (mem432 Elkies28.K28Z039.datum065 hm2) ⟨86482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148090

namespace Row148091
local instance : Fact (Nat.Prime 1111181) := ⟨Elkies28.K28Z039.datum067.prime⟩
noncomputable def split : SplitData 1111181 where
  t0 := Elkies28.K28Z039.datum067.translatedRoot
  t1 := Elkies28.K28Z039.datum068.translatedRoot
  t2 := Elkies28.K28Z039.datum069.translatedRoot
  exponent := Elkies28.K28Z039.datum067.exponent
  root0 := Elkies28.K28Z039.datum067.root
  root1 := Elkies28.K28Z039.datum068.root
  root2 := Elkies28.K28Z039.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86484, by decide⟩ ⟨86485, by decide⟩ ⟨86486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148091) = [(86484, 2), (86485, 2), (86486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum067 (mem432 Elkies28.K28Z039.datum067 hm0) ⟨86484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum068 (mem432 Elkies28.K28Z039.datum068 hm1) ⟨86485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum069 (mem432 Elkies28.K28Z039.datum069 hm2) ⟨86486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148091

namespace Row148092
local instance : Fact (Nat.Prime 1111219) := ⟨Elkies28.K28Z039.datum071.prime⟩
noncomputable def split : SplitData 1111219 where
  t0 := Elkies28.K28Z039.datum071.translatedRoot
  t1 := Elkies28.K28Z039.datum072.translatedRoot
  t2 := Elkies28.K28Z039.datum073.translatedRoot
  exponent := Elkies28.K28Z039.datum071.exponent
  root0 := Elkies28.K28Z039.datum071.root
  root1 := Elkies28.K28Z039.datum072.root
  root2 := Elkies28.K28Z039.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86488, by decide⟩ ⟨86489, by decide⟩ ⟨86490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148092) = [(86488, 2), (86489, 2), (86490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum071 (mem432 Elkies28.K28Z039.datum071 hm0) ⟨86488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum072 (mem432 Elkies28.K28Z039.datum072 hm1) ⟨86489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum073 (mem432 Elkies28.K28Z039.datum073 hm2) ⟨86490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148092

namespace Row148093
local instance : Fact (Nat.Prime 1111361) := ⟨Elkies28.K28Z039.datum078.prime⟩
noncomputable def split : SplitData 1111361 where
  t0 := Elkies28.K28Z039.datum078.translatedRoot
  t1 := Elkies28.K28Z039.datum079.translatedRoot
  t2 := Elkies28.K28Z039.datum080.translatedRoot
  exponent := Elkies28.K28Z039.datum078.exponent
  root0 := Elkies28.K28Z039.datum078.root
  root1 := Elkies28.K28Z039.datum079.root
  root2 := Elkies28.K28Z039.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86495, by decide⟩ ⟨86496, by decide⟩ ⟨86497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148093) = [(86495, 2), (86496, 2), (86497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum078 (mem432 Elkies28.K28Z039.datum078 hm0) ⟨86495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum079 (mem432 Elkies28.K28Z039.datum079 hm1) ⟨86496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum080 (mem432 Elkies28.K28Z039.datum080 hm2) ⟨86497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148093

namespace Row148094
local instance : Fact (Nat.Prime 1111379) := ⟨Elkies28.K28Z039.datum081.prime⟩
noncomputable def split : SplitData 1111379 where
  t0 := Elkies28.K28Z039.datum081.translatedRoot
  t1 := Elkies28.K28Z039.datum082.translatedRoot
  t2 := Elkies28.K28Z039.datum083.translatedRoot
  exponent := Elkies28.K28Z039.datum081.exponent
  root0 := Elkies28.K28Z039.datum081.root
  root1 := Elkies28.K28Z039.datum082.root
  root2 := Elkies28.K28Z039.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86498, by decide⟩ ⟨86499, by decide⟩ ⟨86500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148094) = [(86498, 2), (86499, 2), (86500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum081 (mem432 Elkies28.K28Z039.datum081 hm0) ⟨86498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum082 (mem432 Elkies28.K28Z039.datum082 hm1) ⟨86499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum083 (mem432 Elkies28.K28Z039.datum083 hm2) ⟨86500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148094

namespace Row148095
local instance : Fact (Nat.Prime 1111423) := ⟨Elkies28.K28Z039.datum086.prime⟩
noncomputable def split : SplitData 1111423 where
  t0 := Elkies28.K28Z039.datum086.translatedRoot
  t1 := Elkies28.K28Z039.datum087.translatedRoot
  t2 := Elkies28.K28Z039.datum088.translatedRoot
  exponent := Elkies28.K28Z039.datum086.exponent
  root0 := Elkies28.K28Z039.datum086.root
  root1 := Elkies28.K28Z039.datum087.root
  root2 := Elkies28.K28Z039.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86503, by decide⟩ ⟨86504, by decide⟩ ⟨86505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148095) = [(86503, 2), (86504, 2), (86505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum086 (mem432 Elkies28.K28Z039.datum086 hm0) ⟨86503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum087 (mem432 Elkies28.K28Z039.datum087 hm1) ⟨86504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum088 (mem432 Elkies28.K28Z039.datum088 hm2) ⟨86505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148095

namespace Row148096
local instance : Fact (Nat.Prime 1111489) := ⟨Elkies28.K28Z039.datum090.prime⟩
noncomputable def split : SplitData 1111489 where
  t0 := Elkies28.K28Z039.datum090.translatedRoot
  t1 := Elkies28.K28Z039.datum091.translatedRoot
  t2 := Elkies28.K28Z039.datum092.translatedRoot
  exponent := Elkies28.K28Z039.datum090.exponent
  root0 := Elkies28.K28Z039.datum090.root
  root1 := Elkies28.K28Z039.datum091.root
  root2 := Elkies28.K28Z039.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86507, by decide⟩ ⟨86508, by decide⟩ ⟨86509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148096) = [(86507, 2), (86508, 2), (86509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum090 (mem432 Elkies28.K28Z039.datum090 hm0) ⟨86507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum091 (mem432 Elkies28.K28Z039.datum091 hm1) ⟨86508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum092 (mem432 Elkies28.K28Z039.datum092 hm2) ⟨86509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148096

namespace Row148097
local instance : Fact (Nat.Prime 1111531) := ⟨Elkies28.K28Z039.datum093.prime⟩
noncomputable def split : SplitData 1111531 where
  t0 := Elkies28.K28Z039.datum093.translatedRoot
  t1 := Elkies28.K28Z039.datum094.translatedRoot
  t2 := Elkies28.K28Z039.datum095.translatedRoot
  exponent := Elkies28.K28Z039.datum093.exponent
  root0 := Elkies28.K28Z039.datum093.root
  root1 := Elkies28.K28Z039.datum094.root
  root2 := Elkies28.K28Z039.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86510, by decide⟩ ⟨86511, by decide⟩ ⟨86512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148097) = [(86510, 2), (86511, 2), (86512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum093 (mem432 Elkies28.K28Z039.datum093 hm0) ⟨86510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum094 (mem432 Elkies28.K28Z039.datum094 hm1) ⟨86511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum095 (mem432 Elkies28.K28Z039.datum095 hm2) ⟨86512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148097

namespace Row148098
local instance : Fact (Nat.Prime 1111543) := ⟨Elkies28.K28Z039.datum096.prime⟩
noncomputable def split : SplitData 1111543 where
  t0 := Elkies28.K28Z039.datum096.translatedRoot
  t1 := Elkies28.K28Z039.datum097.translatedRoot
  t2 := Elkies28.K28Z039.datum098.translatedRoot
  exponent := Elkies28.K28Z039.datum096.exponent
  root0 := Elkies28.K28Z039.datum096.root
  root1 := Elkies28.K28Z039.datum097.root
  root2 := Elkies28.K28Z039.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86513, by decide⟩ ⟨86514, by decide⟩ ⟨86515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148098) = [(86513, 2), (86514, 2), (86515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum096 (mem432 Elkies28.K28Z039.datum096 hm0) ⟨86513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum097 (mem432 Elkies28.K28Z039.datum097 hm1) ⟨86514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum098 (mem432 Elkies28.K28Z039.datum098 hm2) ⟨86515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148098

namespace Row148099
local instance : Fact (Nat.Prime 1111559) := ⟨Elkies28.K28Z039.datum100.prime⟩
noncomputable def split : SplitData 1111559 where
  t0 := Elkies28.K28Z039.datum100.translatedRoot
  t1 := Elkies28.K28Z039.datum101.translatedRoot
  t2 := Elkies28.K28Z039.datum102.translatedRoot
  exponent := Elkies28.K28Z039.datum100.exponent
  root0 := Elkies28.K28Z039.datum100.root
  root1 := Elkies28.K28Z039.datum101.root
  root2 := Elkies28.K28Z039.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86517, by decide⟩ ⟨86518, by decide⟩ ⟨86519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148099) = [(86517, 2), (86518, 2), (86519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum100 (mem432 Elkies28.K28Z039.datum100 hm0) ⟨86517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum101 (mem432 Elkies28.K28Z039.datum101 hm1) ⟨86518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum102 (mem432 Elkies28.K28Z039.datum102 hm2) ⟨86519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148099

namespace Row148100
local instance : Fact (Nat.Prime 1111573) := ⟨Elkies28.K28Z039.datum103.prime⟩
noncomputable def split : SplitData 1111573 where
  t0 := Elkies28.K28Z039.datum103.translatedRoot
  t1 := Elkies28.K28Z039.datum104.translatedRoot
  t2 := Elkies28.K28Z039.datum105.translatedRoot
  exponent := Elkies28.K28Z039.datum103.exponent
  root0 := Elkies28.K28Z039.datum103.root
  root1 := Elkies28.K28Z039.datum104.root
  root2 := Elkies28.K28Z039.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86520, by decide⟩ ⟨86521, by decide⟩ ⟨86522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148100) = [(86520, 2), (86521, 2), (86522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum103 (mem432 Elkies28.K28Z039.datum103 hm0) ⟨86520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum104 (mem432 Elkies28.K28Z039.datum104 hm1) ⟨86521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum105 (mem432 Elkies28.K28Z039.datum105 hm2) ⟨86522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148100

namespace Row148101
local instance : Fact (Nat.Prime 1111577) := ⟨Elkies28.K28Z039.datum106.prime⟩
noncomputable def split : SplitData 1111577 where
  t0 := Elkies28.K28Z039.datum106.translatedRoot
  t1 := Elkies28.K28Z039.datum107.translatedRoot
  t2 := Elkies28.K28Z039.datum108.translatedRoot
  exponent := Elkies28.K28Z039.datum106.exponent
  root0 := Elkies28.K28Z039.datum106.root
  root1 := Elkies28.K28Z039.datum107.root
  root2 := Elkies28.K28Z039.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86523, by decide⟩ ⟨86524, by decide⟩ ⟨86525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148101) = [(86523, 2), (86524, 2), (86525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum106 (mem432 Elkies28.K28Z039.datum106 hm0) ⟨86523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum107 (mem432 Elkies28.K28Z039.datum107 hm1) ⟨86524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum108 (mem432 Elkies28.K28Z039.datum108 hm2) ⟨86525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148101

namespace Row148102
local instance : Fact (Nat.Prime 1111637) := ⟨Elkies28.K28Z039.datum109.prime⟩
noncomputable def split : SplitData 1111637 where
  t0 := Elkies28.K28Z039.datum109.translatedRoot
  t1 := Elkies28.K28Z039.datum110.translatedRoot
  t2 := Elkies28.K28Z039.datum111.translatedRoot
  exponent := Elkies28.K28Z039.datum109.exponent
  root0 := Elkies28.K28Z039.datum109.root
  root1 := Elkies28.K28Z039.datum110.root
  root2 := Elkies28.K28Z039.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86526, by decide⟩ ⟨86527, by decide⟩ ⟨86528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148102) = [(86526, 2), (86527, 2), (86528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum109 (mem432 Elkies28.K28Z039.datum109 hm0) ⟨86526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum110 (mem432 Elkies28.K28Z039.datum110 hm1) ⟨86527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum111 (mem432 Elkies28.K28Z039.datum111 hm2) ⟨86528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148102

namespace Row148103
local instance : Fact (Nat.Prime 1111673) := ⟨Elkies28.K28Z039.datum115.prime⟩
noncomputable def split : SplitData 1111673 where
  t0 := Elkies28.K28Z039.datum115.translatedRoot
  t1 := Elkies28.K28Z039.datum116.translatedRoot
  t2 := Elkies28.K28Z039.datum117.translatedRoot
  exponent := Elkies28.K28Z039.datum115.exponent
  root0 := Elkies28.K28Z039.datum115.root
  root1 := Elkies28.K28Z039.datum116.root
  root2 := Elkies28.K28Z039.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86532, by decide⟩ ⟨86533, by decide⟩ ⟨86534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148103) = [(86532, 2), (86533, 2), (86534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum115 (mem432 Elkies28.K28Z039.datum115 hm0) ⟨86532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum116 (mem432 Elkies28.K28Z039.datum116 hm1) ⟨86533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum117 (mem432 Elkies28.K28Z039.datum117 hm2) ⟨86534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148103

namespace Row148104
local instance : Fact (Nat.Prime 1111787) := ⟨Elkies28.K28Z039.datum123.prime⟩
noncomputable def split : SplitData 1111787 where
  t0 := Elkies28.K28Z039.datum123.translatedRoot
  t1 := Elkies28.K28Z039.datum124.translatedRoot
  t2 := Elkies28.K28Z039.datum125.translatedRoot
  exponent := Elkies28.K28Z039.datum123.exponent
  root0 := Elkies28.K28Z039.datum123.root
  root1 := Elkies28.K28Z039.datum124.root
  root2 := Elkies28.K28Z039.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86540, by decide⟩ ⟨86541, by decide⟩ ⟨86542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148104) = [(86540, 2), (86541, 2), (86542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum123 (mem432 Elkies28.K28Z039.datum123 hm0) ⟨86540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum124 (mem432 Elkies28.K28Z039.datum124 hm1) ⟨86541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum125 (mem432 Elkies28.K28Z039.datum125 hm2) ⟨86542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148104

namespace Row148105
local instance : Fact (Nat.Prime 1111841) := ⟨Elkies28.K28Z039.datum127.prime⟩
noncomputable def split : SplitData 1111841 where
  t0 := Elkies28.K28Z039.datum127.translatedRoot
  t1 := Elkies28.K28Z039.datum128.translatedRoot
  t2 := Elkies28.K28Z039.datum129.translatedRoot
  exponent := Elkies28.K28Z039.datum127.exponent
  root0 := Elkies28.K28Z039.datum127.root
  root1 := Elkies28.K28Z039.datum128.root
  root2 := Elkies28.K28Z039.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86544, by decide⟩ ⟨86545, by decide⟩ ⟨86546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148105) = [(86544, 2), (86545, 2), (86546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum127 (mem432 Elkies28.K28Z039.datum127 hm0) ⟨86544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum128 (mem432 Elkies28.K28Z039.datum128 hm1) ⟨86545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum129 (mem432 Elkies28.K28Z039.datum129 hm2) ⟨86546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148105

namespace Row148106
local instance : Fact (Nat.Prime 1111867) := ⟨Elkies28.K28Z039.datum130.prime⟩
noncomputable def split : SplitData 1111867 where
  t0 := Elkies28.K28Z039.datum130.translatedRoot
  t1 := Elkies28.K28Z039.datum131.translatedRoot
  t2 := Elkies28.K28Z039.datum132.translatedRoot
  exponent := Elkies28.K28Z039.datum130.exponent
  root0 := Elkies28.K28Z039.datum130.root
  root1 := Elkies28.K28Z039.datum131.root
  root2 := Elkies28.K28Z039.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86547, by decide⟩ ⟨86548, by decide⟩ ⟨86549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148106) = [(86547, 2), (86548, 2), (86549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum130 (mem432 Elkies28.K28Z039.datum130 hm0) ⟨86547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum131 (mem432 Elkies28.K28Z039.datum131 hm1) ⟨86548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum132 (mem432 Elkies28.K28Z039.datum132 hm2) ⟨86549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148106

namespace Row148107
local instance : Fact (Nat.Prime 1111933) := ⟨Elkies28.K28Z039.datum135.prime⟩
noncomputable def split : SplitData 1111933 where
  t0 := Elkies28.K28Z039.datum135.translatedRoot
  t1 := Elkies28.K28Z039.datum136.translatedRoot
  t2 := Elkies28.K28Z039.datum137.translatedRoot
  exponent := Elkies28.K28Z039.datum135.exponent
  root0 := Elkies28.K28Z039.datum135.root
  root1 := Elkies28.K28Z039.datum136.root
  root2 := Elkies28.K28Z039.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86552, by decide⟩ ⟨86553, by decide⟩ ⟨86554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148107) = [(86552, 2), (86553, 2), (86554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum135 (mem432 Elkies28.K28Z039.datum135 hm0) ⟨86552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum136 (mem432 Elkies28.K28Z039.datum136 hm1) ⟨86553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum137 (mem432 Elkies28.K28Z039.datum137 hm2) ⟨86554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148107

namespace Row148108
local instance : Fact (Nat.Prime 1112131) := ⟨Elkies28.K28Z039.datum146.prime⟩
noncomputable def split : SplitData 1112131 where
  t0 := Elkies28.K28Z039.datum146.translatedRoot
  t1 := Elkies28.K28Z039.datum147.translatedRoot
  t2 := Elkies28.K28Z039.datum148.translatedRoot
  exponent := Elkies28.K28Z039.datum146.exponent
  root0 := Elkies28.K28Z039.datum146.root
  root1 := Elkies28.K28Z039.datum147.root
  root2 := Elkies28.K28Z039.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86563, by decide⟩ ⟨86564, by decide⟩ ⟨86565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148108) = [(86563, 2), (86564, 2), (86565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum146 (mem432 Elkies28.K28Z039.datum146 hm0) ⟨86563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum147 (mem432 Elkies28.K28Z039.datum147 hm1) ⟨86564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum148 (mem432 Elkies28.K28Z039.datum148 hm2) ⟨86565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148108

namespace Row148109
local instance : Fact (Nat.Prime 1112141) := ⟨Elkies28.K28Z039.datum149.prime⟩
noncomputable def split : SplitData 1112141 where
  t0 := Elkies28.K28Z039.datum149.translatedRoot
  t1 := Elkies28.K28Z039.datum150.translatedRoot
  t2 := Elkies28.K28Z039.datum151.translatedRoot
  exponent := Elkies28.K28Z039.datum149.exponent
  root0 := Elkies28.K28Z039.datum149.root
  root1 := Elkies28.K28Z039.datum150.root
  root2 := Elkies28.K28Z039.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86566, by decide⟩ ⟨86567, by decide⟩ ⟨86568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148109) = [(86566, 2), (86567, 2), (86568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum149 (mem432 Elkies28.K28Z039.datum149 hm0) ⟨86566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum150 (mem432 Elkies28.K28Z039.datum150 hm1) ⟨86567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum151 (mem432 Elkies28.K28Z039.datum151 hm2) ⟨86568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148109

namespace Row148110
local instance : Fact (Nat.Prime 1112143) := ⟨Elkies28.K28Z039.datum152.prime⟩
noncomputable def split : SplitData 1112143 where
  t0 := Elkies28.K28Z039.datum152.translatedRoot
  t1 := Elkies28.K28Z039.datum153.translatedRoot
  t2 := Elkies28.K28Z039.datum154.translatedRoot
  exponent := Elkies28.K28Z039.datum152.exponent
  root0 := Elkies28.K28Z039.datum152.root
  root1 := Elkies28.K28Z039.datum153.root
  root2 := Elkies28.K28Z039.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86569, by decide⟩ ⟨86570, by decide⟩ ⟨86571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148110) = [(86569, 2), (86570, 2), (86571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum152 (mem432 Elkies28.K28Z039.datum152 hm0) ⟨86569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum153 (mem432 Elkies28.K28Z039.datum153 hm1) ⟨86570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum154 (mem432 Elkies28.K28Z039.datum154 hm2) ⟨86571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148110

namespace Row148111
local instance : Fact (Nat.Prime 1112323) := ⟨Elkies28.K28Z039.datum160.prime⟩
noncomputable def split : SplitData 1112323 where
  t0 := Elkies28.K28Z039.datum160.translatedRoot
  t1 := Elkies28.K28Z039.datum161.translatedRoot
  t2 := Elkies28.K28Z039.datum162.translatedRoot
  exponent := Elkies28.K28Z039.datum160.exponent
  root0 := Elkies28.K28Z039.datum160.root
  root1 := Elkies28.K28Z039.datum161.root
  root2 := Elkies28.K28Z039.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86577, by decide⟩ ⟨86578, by decide⟩ ⟨86579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148111) = [(86577, 2), (86578, 2), (86579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum160 (mem432 Elkies28.K28Z039.datum160 hm0) ⟨86577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum161 (mem432 Elkies28.K28Z039.datum161 hm1) ⟨86578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum162 (mem432 Elkies28.K28Z039.datum162 hm2) ⟨86579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148111

namespace Row148112
local instance : Fact (Nat.Prime 1112341) := ⟨Elkies28.K28Z039.datum163.prime⟩
noncomputable def split : SplitData 1112341 where
  t0 := Elkies28.K28Z039.datum163.translatedRoot
  t1 := Elkies28.K28Z039.datum164.translatedRoot
  t2 := Elkies28.K28Z039.datum165.translatedRoot
  exponent := Elkies28.K28Z039.datum163.exponent
  root0 := Elkies28.K28Z039.datum163.root
  root1 := Elkies28.K28Z039.datum164.root
  root2 := Elkies28.K28Z039.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86580, by decide⟩ ⟨86581, by decide⟩ ⟨86582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148112) = [(86580, 2), (86581, 2), (86582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum163 (mem432 Elkies28.K28Z039.datum163 hm0) ⟨86580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum164 (mem432 Elkies28.K28Z039.datum164 hm1) ⟨86581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum165 (mem432 Elkies28.K28Z039.datum165 hm2) ⟨86582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148112

namespace Row148113
local instance : Fact (Nat.Prime 1112467) := ⟨Elkies28.K28Z039.datum173.prime⟩
noncomputable def split : SplitData 1112467 where
  t0 := Elkies28.K28Z039.datum173.translatedRoot
  t1 := Elkies28.K28Z039.datum174.translatedRoot
  t2 := Elkies28.K28Z039.datum175.translatedRoot
  exponent := Elkies28.K28Z039.datum173.exponent
  root0 := Elkies28.K28Z039.datum173.root
  root1 := Elkies28.K28Z039.datum174.root
  root2 := Elkies28.K28Z039.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86590, by decide⟩ ⟨86591, by decide⟩ ⟨86592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148113) = [(86590, 2), (86591, 2), (86592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum173 (mem432 Elkies28.K28Z039.datum173 hm0) ⟨86590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum174 (mem432 Elkies28.K28Z039.datum174 hm1) ⟨86591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum175 (mem432 Elkies28.K28Z039.datum175 hm2) ⟨86592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148113

namespace Row148114
local instance : Fact (Nat.Prime 1112549) := ⟨Elkies28.K28Z039.datum180.prime⟩
noncomputable def split : SplitData 1112549 where
  t0 := Elkies28.K28Z039.datum180.translatedRoot
  t1 := Elkies28.K28Z039.datum181.translatedRoot
  t2 := Elkies28.K28Z039.datum182.translatedRoot
  exponent := Elkies28.K28Z039.datum180.exponent
  root0 := Elkies28.K28Z039.datum180.root
  root1 := Elkies28.K28Z039.datum181.root
  root2 := Elkies28.K28Z039.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86597, by decide⟩ ⟨86598, by decide⟩ ⟨86599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148114) = [(86597, 2), (86598, 2), (86599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ Elkies28.K28C432.rawData := by simp [Elkies28.K28C432.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum180 (mem432 Elkies28.K28Z039.datum180 hm0) ⟨86597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum181 (mem432 Elkies28.K28Z039.datum181 hm1) ⟨86598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum182 (mem432 Elkies28.K28Z039.datum182 hm2) ⟨86599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148114

namespace Row148115
local instance : Fact (Nat.Prime 1112569) := ⟨Elkies28.K28Z039.datum184.prime⟩
noncomputable def split : SplitData 1112569 where
  t0 := Elkies28.K28Z039.datum184.translatedRoot
  t1 := Elkies28.K28Z039.datum185.translatedRoot
  t2 := Elkies28.K28Z039.datum186.translatedRoot
  exponent := Elkies28.K28Z039.datum184.exponent
  root0 := Elkies28.K28Z039.datum184.root
  root1 := Elkies28.K28Z039.datum185.root
  root2 := Elkies28.K28Z039.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86601, by decide⟩ ⟨86602, by decide⟩ ⟨86603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148115) = [(86601, 2), (86602, 2), (86603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum184 (mem433 Elkies28.K28Z039.datum184 hm0) ⟨86601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum185 (mem433 Elkies28.K28Z039.datum185 hm1) ⟨86602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum186 (mem433 Elkies28.K28Z039.datum186 hm2) ⟨86603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148115

namespace Row148116
local instance : Fact (Nat.Prime 1112611) := ⟨Elkies28.K28Z039.datum188.prime⟩
noncomputable def split : SplitData 1112611 where
  t0 := Elkies28.K28Z039.datum188.translatedRoot
  t1 := Elkies28.K28Z039.datum189.translatedRoot
  t2 := Elkies28.K28Z039.datum190.translatedRoot
  exponent := Elkies28.K28Z039.datum188.exponent
  root0 := Elkies28.K28Z039.datum188.root
  root1 := Elkies28.K28Z039.datum189.root
  root2 := Elkies28.K28Z039.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86605, by decide⟩ ⟨86606, by decide⟩ ⟨86607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148116) = [(86605, 2), (86606, 2), (86607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum188 (mem433 Elkies28.K28Z039.datum188 hm0) ⟨86605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum189 (mem433 Elkies28.K28Z039.datum189 hm1) ⟨86606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum190 (mem433 Elkies28.K28Z039.datum190 hm2) ⟨86607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148116

namespace Row148117
local instance : Fact (Nat.Prime 1112737) := ⟨Elkies28.K28Z039.datum197.prime⟩
noncomputable def split : SplitData 1112737 where
  t0 := Elkies28.K28Z039.datum197.translatedRoot
  t1 := Elkies28.K28Z039.datum198.translatedRoot
  t2 := Elkies28.K28Z039.datum199.translatedRoot
  exponent := Elkies28.K28Z039.datum197.exponent
  root0 := Elkies28.K28Z039.datum197.root
  root1 := Elkies28.K28Z039.datum198.root
  root2 := Elkies28.K28Z039.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86614, by decide⟩ ⟨86615, by decide⟩ ⟨86616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148117) = [(86614, 2), (86615, 2), (86616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum197 (mem433 Elkies28.K28Z039.datum197 hm0) ⟨86614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum198 (mem433 Elkies28.K28Z039.datum198 hm1) ⟨86615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum199 (mem433 Elkies28.K28Z039.datum199 hm2) ⟨86616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148117

namespace Row148118
local instance : Fact (Nat.Prime 1112821) := ⟨Elkies28.K28Z039.datum203.prime⟩
noncomputable def split : SplitData 1112821 where
  t0 := Elkies28.K28Z039.datum203.translatedRoot
  t1 := Elkies28.K28Z039.datum204.translatedRoot
  t2 := Elkies28.K28Z039.datum205.translatedRoot
  exponent := Elkies28.K28Z039.datum203.exponent
  root0 := Elkies28.K28Z039.datum203.root
  root1 := Elkies28.K28Z039.datum204.root
  root2 := Elkies28.K28Z039.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86620, by decide⟩ ⟨86621, by decide⟩ ⟨86622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148118) = [(86620, 2), (86621, 2), (86622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum203 (mem433 Elkies28.K28Z039.datum203 hm0) ⟨86620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum204 (mem433 Elkies28.K28Z039.datum204 hm1) ⟨86621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum205 (mem433 Elkies28.K28Z039.datum205 hm2) ⟨86622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148118

namespace Row148119
local instance : Fact (Nat.Prime 1112831) := ⟨Elkies28.K28Z039.datum207.prime⟩
noncomputable def split : SplitData 1112831 where
  t0 := Elkies28.K28Z039.datum207.translatedRoot
  t1 := Elkies28.K28Z039.datum208.translatedRoot
  t2 := Elkies28.K28Z039.datum209.translatedRoot
  exponent := Elkies28.K28Z039.datum207.exponent
  root0 := Elkies28.K28Z039.datum207.root
  root1 := Elkies28.K28Z039.datum208.root
  root2 := Elkies28.K28Z039.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86624, by decide⟩ ⟨86625, by decide⟩ ⟨86626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148119) = [(86624, 2), (86625, 2), (86626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum207 (mem433 Elkies28.K28Z039.datum207 hm0) ⟨86624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum208 (mem433 Elkies28.K28Z039.datum208 hm1) ⟨86625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum209 (mem433 Elkies28.K28Z039.datum209 hm2) ⟨86626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148119

namespace Row148120
local instance : Fact (Nat.Prime 1112857) := ⟨Elkies28.K28Z039.datum211.prime⟩
noncomputable def split : SplitData 1112857 where
  t0 := Elkies28.K28Z039.datum211.translatedRoot
  t1 := Elkies28.K28Z039.datum212.translatedRoot
  t2 := Elkies28.K28Z039.datum213.translatedRoot
  exponent := Elkies28.K28Z039.datum211.exponent
  root0 := Elkies28.K28Z039.datum211.root
  root1 := Elkies28.K28Z039.datum212.root
  root2 := Elkies28.K28Z039.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86628, by decide⟩ ⟨86629, by decide⟩ ⟨86630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148120) = [(86628, 2), (86629, 2), (86630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum211 (mem433 Elkies28.K28Z039.datum211 hm0) ⟨86628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum212 (mem433 Elkies28.K28Z039.datum212 hm1) ⟨86629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum213 (mem433 Elkies28.K28Z039.datum213 hm2) ⟨86630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148120

namespace Row148121
local instance : Fact (Nat.Prime 1112897) := ⟨Elkies28.K28Z039.datum214.prime⟩
noncomputable def split : SplitData 1112897 where
  t0 := Elkies28.K28Z039.datum214.translatedRoot
  t1 := Elkies28.K28Z039.datum215.translatedRoot
  t2 := Elkies28.K28Z039.datum216.translatedRoot
  exponent := Elkies28.K28Z039.datum214.exponent
  root0 := Elkies28.K28Z039.datum214.root
  root1 := Elkies28.K28Z039.datum215.root
  root2 := Elkies28.K28Z039.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86631, by decide⟩ ⟨86632, by decide⟩ ⟨86633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148121) = [(86631, 2), (86632, 2), (86633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum214 (mem433 Elkies28.K28Z039.datum214 hm0) ⟨86631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum215 (mem433 Elkies28.K28Z039.datum215 hm1) ⟨86632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum216 (mem433 Elkies28.K28Z039.datum216 hm2) ⟨86633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148121

namespace Row148122
local instance : Fact (Nat.Prime 1112953) := ⟨Elkies28.K28Z039.datum219.prime⟩
noncomputable def split : SplitData 1112953 where
  t0 := Elkies28.K28Z039.datum219.translatedRoot
  t1 := Elkies28.K28Z039.datum220.translatedRoot
  t2 := Elkies28.K28Z039.datum221.translatedRoot
  exponent := Elkies28.K28Z039.datum219.exponent
  root0 := Elkies28.K28Z039.datum219.root
  root1 := Elkies28.K28Z039.datum220.root
  root2 := Elkies28.K28Z039.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86636, by decide⟩ ⟨86637, by decide⟩ ⟨86638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148122) = [(86636, 2), (86637, 2), (86638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum219 (mem433 Elkies28.K28Z039.datum219 hm0) ⟨86636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum220 (mem433 Elkies28.K28Z039.datum220 hm1) ⟨86637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum221 (mem433 Elkies28.K28Z039.datum221 hm2) ⟨86638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148122

namespace Row148123
local instance : Fact (Nat.Prime 1112983) := ⟨Elkies28.K28Z039.datum222.prime⟩
noncomputable def split : SplitData 1112983 where
  t0 := Elkies28.K28Z039.datum222.translatedRoot
  t1 := Elkies28.K28Z039.datum223.translatedRoot
  t2 := Elkies28.K28Z039.datum224.translatedRoot
  exponent := Elkies28.K28Z039.datum222.exponent
  root0 := Elkies28.K28Z039.datum222.root
  root1 := Elkies28.K28Z039.datum223.root
  root2 := Elkies28.K28Z039.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86639, by decide⟩ ⟨86640, by decide⟩ ⟨86641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148123) = [(86639, 2), (86640, 2), (86641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum222 (mem433 Elkies28.K28Z039.datum222 hm0) ⟨86639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum223 (mem433 Elkies28.K28Z039.datum223 hm1) ⟨86640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum224 (mem433 Elkies28.K28Z039.datum224 hm2) ⟨86641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148123

namespace Row148124
local instance : Fact (Nat.Prime 1113011) := ⟨Elkies28.K28Z039.datum225.prime⟩
noncomputable def split : SplitData 1113011 where
  t0 := Elkies28.K28Z039.datum225.translatedRoot
  t1 := Elkies28.K28Z039.datum226.translatedRoot
  t2 := Elkies28.K28Z039.datum227.translatedRoot
  exponent := Elkies28.K28Z039.datum225.exponent
  root0 := Elkies28.K28Z039.datum225.root
  root1 := Elkies28.K28Z039.datum226.root
  root2 := Elkies28.K28Z039.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86642, by decide⟩ ⟨86643, by decide⟩ ⟨86644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148124) = [(86642, 2), (86643, 2), (86644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum225 (mem433 Elkies28.K28Z039.datum225 hm0) ⟨86642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum226 (mem433 Elkies28.K28Z039.datum226 hm1) ⟨86643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum227 (mem433 Elkies28.K28Z039.datum227 hm2) ⟨86644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148124

namespace Row148125
local instance : Fact (Nat.Prime 1113157) := ⟨Elkies28.K28Z039.datum233.prime⟩
noncomputable def split : SplitData 1113157 where
  t0 := Elkies28.K28Z039.datum233.translatedRoot
  t1 := Elkies28.K28Z039.datum234.translatedRoot
  t2 := Elkies28.K28Z039.datum235.translatedRoot
  exponent := Elkies28.K28Z039.datum233.exponent
  root0 := Elkies28.K28Z039.datum233.root
  root1 := Elkies28.K28Z039.datum234.root
  root2 := Elkies28.K28Z039.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86650, by decide⟩ ⟨86651, by decide⟩ ⟨86652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148125) = [(86650, 2), (86651, 2), (86652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum233 (mem433 Elkies28.K28Z039.datum233 hm0) ⟨86650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum234 (mem433 Elkies28.K28Z039.datum234 hm1) ⟨86651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum235 (mem433 Elkies28.K28Z039.datum235 hm2) ⟨86652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148125

namespace Row148126
local instance : Fact (Nat.Prime 1113239) := ⟨Elkies28.K28Z039.datum241.prime⟩
noncomputable def split : SplitData 1113239 where
  t0 := Elkies28.K28Z039.datum241.translatedRoot
  t1 := Elkies28.K28Z039.datum242.translatedRoot
  t2 := Elkies28.K28Z039.datum243.translatedRoot
  exponent := Elkies28.K28Z039.datum241.exponent
  root0 := Elkies28.K28Z039.datum241.root
  root1 := Elkies28.K28Z039.datum242.root
  root2 := Elkies28.K28Z039.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86658, by decide⟩ ⟨86659, by decide⟩ ⟨86660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148126) = [(86658, 2), (86659, 2), (86660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum241 (mem433 Elkies28.K28Z039.datum241 hm0) ⟨86658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum242 (mem433 Elkies28.K28Z039.datum242 hm1) ⟨86659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum243 (mem433 Elkies28.K28Z039.datum243 hm2) ⟨86660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148126

namespace Row148127
local instance : Fact (Nat.Prime 1113349) := ⟨Elkies28.K28Z039.datum248.prime⟩
noncomputable def split : SplitData 1113349 where
  t0 := Elkies28.K28Z039.datum248.translatedRoot
  t1 := Elkies28.K28Z039.datum249.translatedRoot
  t2 := Elkies28.K28Z039.datum250.translatedRoot
  exponent := Elkies28.K28Z039.datum248.exponent
  root0 := Elkies28.K28Z039.datum248.root
  root1 := Elkies28.K28Z039.datum249.root
  root2 := Elkies28.K28Z039.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86665, by decide⟩ ⟨86666, by decide⟩ ⟨86667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148127) = [(86665, 2), (86666, 2), (86667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum248 (mem433 Elkies28.K28Z039.datum248 hm0) ⟨86665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum249 (mem433 Elkies28.K28Z039.datum249 hm1) ⟨86666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum250 (mem433 Elkies28.K28Z039.datum250 hm2) ⟨86667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148127

namespace Row148128
local instance : Fact (Nat.Prime 1113401) := ⟨Elkies28.K28Z039.datum251.prime⟩
noncomputable def split : SplitData 1113401 where
  t0 := Elkies28.K28Z039.datum251.translatedRoot
  t1 := Elkies28.K28Z039.datum252.translatedRoot
  t2 := Elkies28.K28Z039.datum253.translatedRoot
  exponent := Elkies28.K28Z039.datum251.exponent
  root0 := Elkies28.K28Z039.datum251.root
  root1 := Elkies28.K28Z039.datum252.root
  root2 := Elkies28.K28Z039.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86668, by decide⟩ ⟨86669, by decide⟩ ⟨86670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148128) = [(86668, 2), (86669, 2), (86670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum251 (mem433 Elkies28.K28Z039.datum251 hm0) ⟨86668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum252 (mem433 Elkies28.K28Z039.datum252 hm1) ⟨86669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum253 (mem433 Elkies28.K28Z039.datum253 hm2) ⟨86670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148128

namespace Row148129
local instance : Fact (Nat.Prime 1113509) := ⟨Elkies28.K28Z039.datum258.prime⟩
noncomputable def split : SplitData 1113509 where
  t0 := Elkies28.K28Z039.datum258.translatedRoot
  t1 := Elkies28.K28Z039.datum259.translatedRoot
  t2 := Elkies28.K28Z039.datum260.translatedRoot
  exponent := Elkies28.K28Z039.datum258.exponent
  root0 := Elkies28.K28Z039.datum258.root
  root1 := Elkies28.K28Z039.datum259.root
  root2 := Elkies28.K28Z039.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86675, by decide⟩ ⟨86676, by decide⟩ ⟨86677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148129) = [(86675, 2), (86676, 2), (86677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum258 (mem433 Elkies28.K28Z039.datum258 hm0) ⟨86675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum259 (mem433 Elkies28.K28Z039.datum259 hm1) ⟨86676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum260 (mem433 Elkies28.K28Z039.datum260 hm2) ⟨86677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148129

namespace Row148130
local instance : Fact (Nat.Prime 1113667) := ⟨Elkies28.K28Z039.datum268.prime⟩
noncomputable def split : SplitData 1113667 where
  t0 := Elkies28.K28Z039.datum268.translatedRoot
  t1 := Elkies28.K28Z039.datum269.translatedRoot
  t2 := Elkies28.K28Z039.datum270.translatedRoot
  exponent := Elkies28.K28Z039.datum268.exponent
  root0 := Elkies28.K28Z039.datum268.root
  root1 := Elkies28.K28Z039.datum269.root
  root2 := Elkies28.K28Z039.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86685, by decide⟩ ⟨86686, by decide⟩ ⟨86687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148130) = [(86685, 2), (86686, 2), (86687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum268 (mem433 Elkies28.K28Z039.datum268 hm0) ⟨86685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum269 (mem433 Elkies28.K28Z039.datum269 hm1) ⟨86686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum270 (mem433 Elkies28.K28Z039.datum270 hm2) ⟨86687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148130

namespace Row148131
local instance : Fact (Nat.Prime 1113703) := ⟨Elkies28.K28Z039.datum271.prime⟩
noncomputable def split : SplitData 1113703 where
  t0 := Elkies28.K28Z039.datum271.translatedRoot
  t1 := Elkies28.K28Z039.datum272.translatedRoot
  t2 := Elkies28.K28Z039.datum273.translatedRoot
  exponent := Elkies28.K28Z039.datum271.exponent
  root0 := Elkies28.K28Z039.datum271.root
  root1 := Elkies28.K28Z039.datum272.root
  root2 := Elkies28.K28Z039.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86688, by decide⟩ ⟨86689, by decide⟩ ⟨86690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148131) = [(86688, 2), (86689, 2), (86690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum271 (mem433 Elkies28.K28Z039.datum271 hm0) ⟨86688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum272 (mem433 Elkies28.K28Z039.datum272 hm1) ⟨86689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum273 (mem433 Elkies28.K28Z039.datum273 hm2) ⟨86690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148131

namespace Row148132
local instance : Fact (Nat.Prime 1113887) := ⟨Elkies28.K28Z039.datum281.prime⟩
noncomputable def split : SplitData 1113887 where
  t0 := Elkies28.K28Z039.datum281.translatedRoot
  t1 := Elkies28.K28Z039.datum282.translatedRoot
  t2 := Elkies28.K28Z039.datum283.translatedRoot
  exponent := Elkies28.K28Z039.datum281.exponent
  root0 := Elkies28.K28Z039.datum281.root
  root1 := Elkies28.K28Z039.datum282.root
  root2 := Elkies28.K28Z039.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86698, by decide⟩ ⟨86699, by decide⟩ ⟨86700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148132) = [(86698, 2), (86699, 2), (86700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum281 (mem433 Elkies28.K28Z039.datum281 hm0) ⟨86698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum282 (mem433 Elkies28.K28Z039.datum282 hm1) ⟨86699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum283 (mem433 Elkies28.K28Z039.datum283 hm2) ⟨86700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148132

namespace Row148133
local instance : Fact (Nat.Prime 1113949) := ⟨Elkies28.K28Z039.datum286.prime⟩
noncomputable def split : SplitData 1113949 where
  t0 := Elkies28.K28Z039.datum286.translatedRoot
  t1 := Elkies28.K28Z039.datum287.translatedRoot
  t2 := Elkies28.K28Z039.datum288.translatedRoot
  exponent := Elkies28.K28Z039.datum286.exponent
  root0 := Elkies28.K28Z039.datum286.root
  root1 := Elkies28.K28Z039.datum287.root
  root2 := Elkies28.K28Z039.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86703, by decide⟩ ⟨86704, by decide⟩ ⟨86705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148133) = [(86703, 2), (86704, 2), (86705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum286 (mem433 Elkies28.K28Z039.datum286 hm0) ⟨86703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum287 (mem433 Elkies28.K28Z039.datum287 hm1) ⟨86704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum288 (mem433 Elkies28.K28Z039.datum288 hm2) ⟨86705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148133

namespace Row148134
local instance : Fact (Nat.Prime 1114031) := ⟨Elkies28.K28Z039.datum293.prime⟩
noncomputable def split : SplitData 1114031 where
  t0 := Elkies28.K28Z039.datum293.translatedRoot
  t1 := Elkies28.K28Z039.datum294.translatedRoot
  t2 := Elkies28.K28Z039.datum295.translatedRoot
  exponent := Elkies28.K28Z039.datum293.exponent
  root0 := Elkies28.K28Z039.datum293.root
  root1 := Elkies28.K28Z039.datum294.root
  root2 := Elkies28.K28Z039.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86710, by decide⟩ ⟨86711, by decide⟩ ⟨86712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148134) = [(86710, 2), (86711, 2), (86712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum293 (mem433 Elkies28.K28Z039.datum293 hm0) ⟨86710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum294 (mem433 Elkies28.K28Z039.datum294 hm1) ⟨86711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum295 (mem433 Elkies28.K28Z039.datum295 hm2) ⟨86712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148134

namespace Row148135
local instance : Fact (Nat.Prime 1114049) := ⟨Elkies28.K28Z039.datum298.prime⟩
noncomputable def split : SplitData 1114049 where
  t0 := Elkies28.K28Z039.datum298.translatedRoot
  t1 := Elkies28.K28Z039.datum299.translatedRoot
  t2 := Elkies28.K28Z039.datum300.translatedRoot
  exponent := Elkies28.K28Z039.datum298.exponent
  root0 := Elkies28.K28Z039.datum298.root
  root1 := Elkies28.K28Z039.datum299.root
  root2 := Elkies28.K28Z039.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86715, by decide⟩ ⟨86716, by decide⟩ ⟨86717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148135) = [(86715, 2), (86716, 2), (86717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum298 (mem433 Elkies28.K28Z039.datum298 hm0) ⟨86715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum299 (mem433 Elkies28.K28Z039.datum299 hm1) ⟨86716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum300 (mem433 Elkies28.K28Z039.datum300 hm2) ⟨86717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148135

namespace Row148136
local instance : Fact (Nat.Prime 1114273) := ⟨Elkies28.K28Z039.datum305.prime⟩
noncomputable def split : SplitData 1114273 where
  t0 := Elkies28.K28Z039.datum305.translatedRoot
  t1 := Elkies28.K28Z039.datum306.translatedRoot
  t2 := Elkies28.K28Z039.datum307.translatedRoot
  exponent := Elkies28.K28Z039.datum305.exponent
  root0 := Elkies28.K28Z039.datum305.root
  root1 := Elkies28.K28Z039.datum306.root
  root2 := Elkies28.K28Z039.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86722, by decide⟩ ⟨86723, by decide⟩ ⟨86724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148136) = [(86722, 2), (86723, 2), (86724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum305 (mem433 Elkies28.K28Z039.datum305 hm0) ⟨86722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum306 (mem433 Elkies28.K28Z039.datum306 hm1) ⟨86723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum307 (mem433 Elkies28.K28Z039.datum307 hm2) ⟨86724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148136

namespace Row148137
local instance : Fact (Nat.Prime 1114301) := ⟨Elkies28.K28Z039.datum308.prime⟩
noncomputable def split : SplitData 1114301 where
  t0 := Elkies28.K28Z039.datum308.translatedRoot
  t1 := Elkies28.K28Z039.datum309.translatedRoot
  t2 := Elkies28.K28Z039.datum310.translatedRoot
  exponent := Elkies28.K28Z039.datum308.exponent
  root0 := Elkies28.K28Z039.datum308.root
  root1 := Elkies28.K28Z039.datum309.root
  root2 := Elkies28.K28Z039.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86725, by decide⟩ ⟨86726, by decide⟩ ⟨86727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148137) = [(86725, 2), (86726, 2), (86727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum308 (mem433 Elkies28.K28Z039.datum308 hm0) ⟨86725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum309 (mem433 Elkies28.K28Z039.datum309 hm1) ⟨86726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum310 (mem433 Elkies28.K28Z039.datum310 hm2) ⟨86727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148137

namespace Row148138
local instance : Fact (Nat.Prime 1114381) := ⟨Elkies28.K28Z039.datum312.prime⟩
noncomputable def split : SplitData 1114381 where
  t0 := Elkies28.K28Z039.datum312.translatedRoot
  t1 := Elkies28.K28Z039.datum313.translatedRoot
  t2 := Elkies28.K28Z039.datum314.translatedRoot
  exponent := Elkies28.K28Z039.datum312.exponent
  root0 := Elkies28.K28Z039.datum312.root
  root1 := Elkies28.K28Z039.datum313.root
  root2 := Elkies28.K28Z039.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86729, by decide⟩ ⟨86730, by decide⟩ ⟨86731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148138) = [(86729, 2), (86730, 2), (86731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum312 (mem433 Elkies28.K28Z039.datum312 hm0) ⟨86729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum313 (mem433 Elkies28.K28Z039.datum313 hm1) ⟨86730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum314 (mem433 Elkies28.K28Z039.datum314 hm2) ⟨86731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148138

namespace Row148139
local instance : Fact (Nat.Prime 1114447) := ⟨Elkies28.K28Z039.datum317.prime⟩
noncomputable def split : SplitData 1114447 where
  t0 := Elkies28.K28Z039.datum317.translatedRoot
  t1 := Elkies28.K28Z039.datum318.translatedRoot
  t2 := Elkies28.K28Z039.datum319.translatedRoot
  exponent := Elkies28.K28Z039.datum317.exponent
  root0 := Elkies28.K28Z039.datum317.root
  root1 := Elkies28.K28Z039.datum318.root
  root2 := Elkies28.K28Z039.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86734, by decide⟩ ⟨86735, by decide⟩ ⟨86736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148139) = [(86734, 2), (86735, 2), (86736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum317 (mem433 Elkies28.K28Z039.datum317 hm0) ⟨86734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum318 (mem433 Elkies28.K28Z039.datum318 hm1) ⟨86735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum319 (mem433 Elkies28.K28Z039.datum319 hm2) ⟨86736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148139

namespace Row148140
local instance : Fact (Nat.Prime 1114541) := ⟨Elkies28.K28Z039.datum323.prime⟩
noncomputable def split : SplitData 1114541 where
  t0 := Elkies28.K28Z039.datum323.translatedRoot
  t1 := Elkies28.K28Z039.datum324.translatedRoot
  t2 := Elkies28.K28Z039.datum325.translatedRoot
  exponent := Elkies28.K28Z039.datum323.exponent
  root0 := Elkies28.K28Z039.datum323.root
  root1 := Elkies28.K28Z039.datum324.root
  root2 := Elkies28.K28Z039.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86740, by decide⟩ ⟨86741, by decide⟩ ⟨86742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148140) = [(86740, 2), (86741, 2), (86742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum323 (mem433 Elkies28.K28Z039.datum323 hm0) ⟨86740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum324 (mem433 Elkies28.K28Z039.datum324 hm1) ⟨86741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum325 (mem433 Elkies28.K28Z039.datum325 hm2) ⟨86742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148140

namespace Row148141
local instance : Fact (Nat.Prime 1114613) := ⟨Elkies28.K28Z039.datum331.prime⟩
noncomputable def split : SplitData 1114613 where
  t0 := Elkies28.K28Z039.datum331.translatedRoot
  t1 := Elkies28.K28Z039.datum332.translatedRoot
  t2 := Elkies28.K28Z039.datum333.translatedRoot
  exponent := Elkies28.K28Z039.datum331.exponent
  root0 := Elkies28.K28Z039.datum331.root
  root1 := Elkies28.K28Z039.datum332.root
  root2 := Elkies28.K28Z039.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86748, by decide⟩ ⟨86749, by decide⟩ ⟨86750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148141) = [(86748, 2), (86749, 2), (86750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum331 (mem433 Elkies28.K28Z039.datum331 hm0) ⟨86748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum332 (mem433 Elkies28.K28Z039.datum332 hm1) ⟨86749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum333 (mem433 Elkies28.K28Z039.datum333 hm2) ⟨86750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148141

namespace Row148142
local instance : Fact (Nat.Prime 1114657) := ⟨Elkies28.K28Z039.datum335.prime⟩
noncomputable def split : SplitData 1114657 where
  t0 := Elkies28.K28Z039.datum335.translatedRoot
  t1 := Elkies28.K28Z039.datum336.translatedRoot
  t2 := Elkies28.K28Z039.datum337.translatedRoot
  exponent := Elkies28.K28Z039.datum335.exponent
  root0 := Elkies28.K28Z039.datum335.root
  root1 := Elkies28.K28Z039.datum336.root
  root2 := Elkies28.K28Z039.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86752, by decide⟩ ⟨86753, by decide⟩ ⟨86754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148142) = [(86752, 2), (86753, 2), (86754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum335 (mem433 Elkies28.K28Z039.datum335 hm0) ⟨86752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum336 (mem433 Elkies28.K28Z039.datum336 hm1) ⟨86753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum337 (mem433 Elkies28.K28Z039.datum337 hm2) ⟨86754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148142

namespace Row148143
local instance : Fact (Nat.Prime 1114801) := ⟨Elkies28.K28Z039.datum341.prime⟩
noncomputable def split : SplitData 1114801 where
  t0 := Elkies28.K28Z039.datum341.translatedRoot
  t1 := Elkies28.K28Z039.datum342.translatedRoot
  t2 := Elkies28.K28Z039.datum343.translatedRoot
  exponent := Elkies28.K28Z039.datum341.exponent
  root0 := Elkies28.K28Z039.datum341.root
  root1 := Elkies28.K28Z039.datum342.root
  root2 := Elkies28.K28Z039.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86758, by decide⟩ ⟨86759, by decide⟩ ⟨86760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148143) = [(86758, 2), (86759, 2), (86760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum341 (mem433 Elkies28.K28Z039.datum341 hm0) ⟨86758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum342 (mem433 Elkies28.K28Z039.datum342 hm1) ⟨86759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum343 (mem433 Elkies28.K28Z039.datum343 hm2) ⟨86760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148143

namespace Row148144
local instance : Fact (Nat.Prime 1114859) := ⟨Elkies28.K28Z039.datum348.prime⟩
noncomputable def split : SplitData 1114859 where
  t0 := Elkies28.K28Z039.datum348.translatedRoot
  t1 := Elkies28.K28Z039.datum349.translatedRoot
  t2 := Elkies28.K28Z039.datum350.translatedRoot
  exponent := Elkies28.K28Z039.datum348.exponent
  root0 := Elkies28.K28Z039.datum348.root
  root1 := Elkies28.K28Z039.datum349.root
  root2 := Elkies28.K28Z039.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86765, by decide⟩ ⟨86766, by decide⟩ ⟨86767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148144) = [(86765, 2), (86766, 2), (86767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum348 (mem433 Elkies28.K28Z039.datum348 hm0) ⟨86765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum349 (mem433 Elkies28.K28Z039.datum349 hm1) ⟨86766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum350 (mem433 Elkies28.K28Z039.datum350 hm2) ⟨86767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148144

namespace Row148145
local instance : Fact (Nat.Prime 1114937) := ⟨Elkies28.K28Z039.datum353.prime⟩
noncomputable def split : SplitData 1114937 where
  t0 := Elkies28.K28Z039.datum353.translatedRoot
  t1 := Elkies28.K28Z039.datum354.translatedRoot
  t2 := Elkies28.K28Z039.datum355.translatedRoot
  exponent := Elkies28.K28Z039.datum353.exponent
  root0 := Elkies28.K28Z039.datum353.root
  root1 := Elkies28.K28Z039.datum354.root
  root2 := Elkies28.K28Z039.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86770, by decide⟩ ⟨86771, by decide⟩ ⟨86772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148145) = [(86770, 2), (86771, 2), (86772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum353 (mem433 Elkies28.K28Z039.datum353 hm0) ⟨86770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum354 (mem433 Elkies28.K28Z039.datum354 hm1) ⟨86771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum355 (mem433 Elkies28.K28Z039.datum355 hm2) ⟨86772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148145

namespace Row148146
local instance : Fact (Nat.Prime 1114943) := ⟨Elkies28.K28Z039.datum356.prime⟩
noncomputable def split : SplitData 1114943 where
  t0 := Elkies28.K28Z039.datum356.translatedRoot
  t1 := Elkies28.K28Z039.datum357.translatedRoot
  t2 := Elkies28.K28Z039.datum358.translatedRoot
  exponent := Elkies28.K28Z039.datum356.exponent
  root0 := Elkies28.K28Z039.datum356.root
  root1 := Elkies28.K28Z039.datum357.root
  root2 := Elkies28.K28Z039.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86773, by decide⟩ ⟨86774, by decide⟩ ⟨86775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148146) = [(86773, 2), (86774, 2), (86775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum356 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum357 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum358 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum356 (mem433 Elkies28.K28Z039.datum356 hm0) ⟨86773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum357 (mem433 Elkies28.K28Z039.datum357 hm1) ⟨86774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum358 (mem433 Elkies28.K28Z039.datum358 hm2) ⟨86775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148146

namespace Row148147
local instance : Fact (Nat.Prime 1114987) := ⟨Elkies28.K28Z039.datum360.prime⟩
noncomputable def split : SplitData 1114987 where
  t0 := Elkies28.K28Z039.datum360.translatedRoot
  t1 := Elkies28.K28Z039.datum361.translatedRoot
  t2 := Elkies28.K28Z039.datum362.translatedRoot
  exponent := Elkies28.K28Z039.datum360.exponent
  root0 := Elkies28.K28Z039.datum360.root
  root1 := Elkies28.K28Z039.datum361.root
  root2 := Elkies28.K28Z039.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86777, by decide⟩ ⟨86778, by decide⟩ ⟨86779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148147) = [(86777, 2), (86778, 2), (86779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum360 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum361 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum362 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum360 (mem433 Elkies28.K28Z039.datum360 hm0) ⟨86777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum361 (mem433 Elkies28.K28Z039.datum361 hm1) ⟨86778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum362 (mem433 Elkies28.K28Z039.datum362 hm2) ⟨86779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148147

def part000 : List (Fin 149155) := [rowFin 148048, rowFin 148049, rowFin 148050, rowFin 148051, rowFin 148052, rowFin 148053, rowFin 148054, rowFin 148055, rowFin 148056, rowFin 148057]

def part001 : List (Fin 149155) := [rowFin 148058, rowFin 148059, rowFin 148060, rowFin 148061, rowFin 148062, rowFin 148063, rowFin 148064, rowFin 148065, rowFin 148066, rowFin 148067]

def part002 : List (Fin 149155) := [rowFin 148068, rowFin 148069, rowFin 148070, rowFin 148071, rowFin 148072, rowFin 148073, rowFin 148074, rowFin 148075, rowFin 148076, rowFin 148077]

def part003 : List (Fin 149155) := [rowFin 148078, rowFin 148079, rowFin 148080, rowFin 148081, rowFin 148082, rowFin 148083, rowFin 148084, rowFin 148085, rowFin 148086, rowFin 148087]

def part004 : List (Fin 149155) := [rowFin 148088, rowFin 148089, rowFin 148090, rowFin 148091, rowFin 148092, rowFin 148093, rowFin 148094, rowFin 148095, rowFin 148096, rowFin 148097]

def part005 : List (Fin 149155) := [rowFin 148098, rowFin 148099, rowFin 148100, rowFin 148101, rowFin 148102, rowFin 148103, rowFin 148104, rowFin 148105, rowFin 148106, rowFin 148107]

def part006 : List (Fin 149155) := [rowFin 148108, rowFin 148109, rowFin 148110, rowFin 148111, rowFin 148112, rowFin 148113, rowFin 148114, rowFin 148115, rowFin 148116, rowFin 148117]

def part007 : List (Fin 149155) := [rowFin 148118, rowFin 148119, rowFin 148120, rowFin 148121, rowFin 148122, rowFin 148123, rowFin 148124, rowFin 148125, rowFin 148126, rowFin 148127]

def part008 : List (Fin 149155) := [rowFin 148128, rowFin 148129, rowFin 148130, rowFin 148131, rowFin 148132, rowFin 148133, rowFin 148134, rowFin 148135, rowFin 148136, rowFin 148137]

def part009 : List (Fin 149155) := [rowFin 148138, rowFin 148139, rowFin 148140, rowFin 148141, rowFin 148142, rowFin 148143, rowFin 148144, rowFin 148145, rowFin 148146, rowFin 148147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148048.done (And.intro Row148049.done (And.intro Row148050.done (And.intro Row148051.done (And.intro Row148052.done (And.intro Row148053.done (And.intro Row148054.done (And.intro Row148055.done (And.intro Row148056.done (Row148057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148058.done (And.intro Row148059.done (And.intro Row148060.done (And.intro Row148061.done (And.intro Row148062.done (And.intro Row148063.done (And.intro Row148064.done (And.intro Row148065.done (And.intro Row148066.done (Row148067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148068.done (And.intro Row148069.done (And.intro Row148070.done (And.intro Row148071.done (And.intro Row148072.done (And.intro Row148073.done (And.intro Row148074.done (And.intro Row148075.done (And.intro Row148076.done (Row148077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148078.done (And.intro Row148079.done (And.intro Row148080.done (And.intro Row148081.done (And.intro Row148082.done (And.intro Row148083.done (And.intro Row148084.done (And.intro Row148085.done (And.intro Row148086.done (Row148087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148088.done (And.intro Row148089.done (And.intro Row148090.done (And.intro Row148091.done (And.intro Row148092.done (And.intro Row148093.done (And.intro Row148094.done (And.intro Row148095.done (And.intro Row148096.done (Row148097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148098.done (And.intro Row148099.done (And.intro Row148100.done (And.intro Row148101.done (And.intro Row148102.done (And.intro Row148103.done (And.intro Row148104.done (And.intro Row148105.done (And.intro Row148106.done (Row148107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148108.done (And.intro Row148109.done (And.intro Row148110.done (And.intro Row148111.done (And.intro Row148112.done (And.intro Row148113.done (And.intro Row148114.done (And.intro Row148115.done (And.intro Row148116.done (Row148117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148118.done (And.intro Row148119.done (And.intro Row148120.done (And.intro Row148121.done (And.intro Row148122.done (And.intro Row148123.done (And.intro Row148124.done (And.intro Row148125.done (And.intro Row148126.done (Row148127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148128.done (And.intro Row148129.done (And.intro Row148130.done (And.intro Row148131.done (And.intro Row148132.done (And.intro Row148133.done (And.intro Row148134.done (And.intro Row148135.done (And.intro Row148136.done (Row148137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148138.done (And.intro Row148139.done (And.intro Row148140.done (And.intro Row148141.done (And.intro Row148142.done (And.intro Row148143.done (And.intro Row148144.done (And.intro Row148145.done (And.intro Row148146.done (Row148147.done)))))))))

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
end Elkies28.ScalarShards.G145
