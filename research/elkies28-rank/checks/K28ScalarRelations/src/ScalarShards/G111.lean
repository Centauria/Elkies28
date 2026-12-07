import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z018
import roots.K28Z019

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G111
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem330 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C330.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem331 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C331.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem332 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C332.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem333 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C333.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row144648
local instance : Fact (Nat.Prime 830413) := ⟨Elkies28.K28Z018.datum605.prime⟩
noncomputable def split : SplitData 830413 where
  t0 := Elkies28.K28Z018.datum605.translatedRoot
  t1 := Elkies28.K28Z018.datum606.translatedRoot
  t2 := Elkies28.K28Z018.datum607.translatedRoot
  exponent := Elkies28.K28Z018.datum605.exponent
  root0 := Elkies28.K28Z018.datum605.root
  root1 := Elkies28.K28Z018.datum606.root
  root2 := Elkies28.K28Z018.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66022, by decide⟩ ⟨66023, by decide⟩ ⟨66024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144648) = [(66022, 2), (66023, 2), (66024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum605 (mem330 Elkies28.K28Z018.datum605 hm0) ⟨66022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum606 (mem330 Elkies28.K28Z018.datum606 hm1) ⟨66023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum607 (mem330 Elkies28.K28Z018.datum607 hm2) ⟨66024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144648

namespace Row144649
local instance : Fact (Nat.Prime 830419) := ⟨Elkies28.K28Z018.datum608.prime⟩
noncomputable def split : SplitData 830419 where
  t0 := Elkies28.K28Z018.datum608.translatedRoot
  t1 := Elkies28.K28Z018.datum609.translatedRoot
  t2 := Elkies28.K28Z018.datum610.translatedRoot
  exponent := Elkies28.K28Z018.datum608.exponent
  root0 := Elkies28.K28Z018.datum608.root
  root1 := Elkies28.K28Z018.datum609.root
  root2 := Elkies28.K28Z018.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66025, by decide⟩ ⟨66026, by decide⟩ ⟨66027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144649) = [(66025, 2), (66026, 2), (66027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum608 (mem330 Elkies28.K28Z018.datum608 hm0) ⟨66025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum609 (mem330 Elkies28.K28Z018.datum609 hm1) ⟨66026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum610 (mem330 Elkies28.K28Z018.datum610 hm2) ⟨66027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144649

namespace Row144650
local instance : Fact (Nat.Prime 830513) := ⟨Elkies28.K28Z018.datum614.prime⟩
noncomputable def split : SplitData 830513 where
  t0 := Elkies28.K28Z018.datum614.translatedRoot
  t1 := Elkies28.K28Z018.datum615.translatedRoot
  t2 := Elkies28.K28Z018.datum616.translatedRoot
  exponent := Elkies28.K28Z018.datum614.exponent
  root0 := Elkies28.K28Z018.datum614.root
  root1 := Elkies28.K28Z018.datum615.root
  root2 := Elkies28.K28Z018.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66031, by decide⟩ ⟨66032, by decide⟩ ⟨66033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144650) = [(66031, 2), (66032, 2), (66033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum614 (mem330 Elkies28.K28Z018.datum614 hm0) ⟨66031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum615 (mem330 Elkies28.K28Z018.datum615 hm1) ⟨66032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum616 (mem330 Elkies28.K28Z018.datum616 hm2) ⟨66033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144650

namespace Row144651
local instance : Fact (Nat.Prime 830591) := ⟨Elkies28.K28Z018.datum621.prime⟩
noncomputable def split : SplitData 830591 where
  t0 := Elkies28.K28Z018.datum621.translatedRoot
  t1 := Elkies28.K28Z018.datum622.translatedRoot
  t2 := Elkies28.K28Z018.datum623.translatedRoot
  exponent := Elkies28.K28Z018.datum621.exponent
  root0 := Elkies28.K28Z018.datum621.root
  root1 := Elkies28.K28Z018.datum622.root
  root2 := Elkies28.K28Z018.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66038, by decide⟩ ⟨66039, by decide⟩ ⟨66040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144651) = [(66038, 2), (66039, 2), (66040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum621 (mem330 Elkies28.K28Z018.datum621 hm0) ⟨66038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum622 (mem330 Elkies28.K28Z018.datum622 hm1) ⟨66039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum623 (mem330 Elkies28.K28Z018.datum623 hm2) ⟨66040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144651

namespace Row144652
local instance : Fact (Nat.Prime 830729) := ⟨Elkies28.K28Z018.datum628.prime⟩
noncomputable def split : SplitData 830729 where
  t0 := Elkies28.K28Z018.datum628.translatedRoot
  t1 := Elkies28.K28Z018.datum629.translatedRoot
  t2 := Elkies28.K28Z018.datum630.translatedRoot
  exponent := Elkies28.K28Z018.datum628.exponent
  root0 := Elkies28.K28Z018.datum628.root
  root1 := Elkies28.K28Z018.datum629.root
  root2 := Elkies28.K28Z018.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66045, by decide⟩ ⟨66046, by decide⟩ ⟨66047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144652) = [(66045, 2), (66046, 2), (66047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum628 (mem330 Elkies28.K28Z018.datum628 hm0) ⟨66045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum629 (mem330 Elkies28.K28Z018.datum629 hm1) ⟨66046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum630 (mem330 Elkies28.K28Z018.datum630 hm2) ⟨66047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144652

namespace Row144653
local instance : Fact (Nat.Prime 830861) := ⟨Elkies28.K28Z018.datum638.prime⟩
noncomputable def split : SplitData 830861 where
  t0 := Elkies28.K28Z018.datum638.translatedRoot
  t1 := Elkies28.K28Z018.datum639.translatedRoot
  t2 := Elkies28.K28Z018.datum640.translatedRoot
  exponent := Elkies28.K28Z018.datum638.exponent
  root0 := Elkies28.K28Z018.datum638.root
  root1 := Elkies28.K28Z018.datum639.root
  root2 := Elkies28.K28Z018.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66055, by decide⟩ ⟨66056, by decide⟩ ⟨66057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144653) = [(66055, 2), (66056, 2), (66057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum638 (mem330 Elkies28.K28Z018.datum638 hm0) ⟨66055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum639 (mem330 Elkies28.K28Z018.datum639 hm1) ⟨66056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum640 (mem330 Elkies28.K28Z018.datum640 hm2) ⟨66057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144653

namespace Row144654
local instance : Fact (Nat.Prime 830891) := ⟨Elkies28.K28Z018.datum642.prime⟩
noncomputable def split : SplitData 830891 where
  t0 := Elkies28.K28Z018.datum642.translatedRoot
  t1 := Elkies28.K28Z018.datum643.translatedRoot
  t2 := Elkies28.K28Z018.datum644.translatedRoot
  exponent := Elkies28.K28Z018.datum642.exponent
  root0 := Elkies28.K28Z018.datum642.root
  root1 := Elkies28.K28Z018.datum643.root
  root2 := Elkies28.K28Z018.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66059, by decide⟩ ⟨66060, by decide⟩ ⟨66061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144654) = [(66059, 2), (66060, 2), (66061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum642 (mem330 Elkies28.K28Z018.datum642 hm0) ⟨66059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum643 (mem330 Elkies28.K28Z018.datum643 hm1) ⟨66060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum644 (mem330 Elkies28.K28Z018.datum644 hm2) ⟨66061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144654

namespace Row144655
local instance : Fact (Nat.Prime 830989) := ⟨Elkies28.K28Z018.datum650.prime⟩
noncomputable def split : SplitData 830989 where
  t0 := Elkies28.K28Z018.datum650.translatedRoot
  t1 := Elkies28.K28Z018.datum651.translatedRoot
  t2 := Elkies28.K28Z018.datum652.translatedRoot
  exponent := Elkies28.K28Z018.datum650.exponent
  root0 := Elkies28.K28Z018.datum650.root
  root1 := Elkies28.K28Z018.datum651.root
  root2 := Elkies28.K28Z018.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66067, by decide⟩ ⟨66068, by decide⟩ ⟨66069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144655) = [(66067, 2), (66068, 2), (66069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum650 (mem330 Elkies28.K28Z018.datum650 hm0) ⟨66067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum651 (mem330 Elkies28.K28Z018.datum651 hm1) ⟨66068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum652 (mem330 Elkies28.K28Z018.datum652 hm2) ⟨66069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144655

namespace Row144656
local instance : Fact (Nat.Prime 831031) := ⟨Elkies28.K28Z018.datum653.prime⟩
noncomputable def split : SplitData 831031 where
  t0 := Elkies28.K28Z018.datum653.translatedRoot
  t1 := Elkies28.K28Z018.datum654.translatedRoot
  t2 := Elkies28.K28Z018.datum655.translatedRoot
  exponent := Elkies28.K28Z018.datum653.exponent
  root0 := Elkies28.K28Z018.datum653.root
  root1 := Elkies28.K28Z018.datum654.root
  root2 := Elkies28.K28Z018.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66070, by decide⟩ ⟨66071, by decide⟩ ⟨66072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144656) = [(66070, 2), (66071, 2), (66072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum653 (mem330 Elkies28.K28Z018.datum653 hm0) ⟨66070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum654 (mem330 Elkies28.K28Z018.datum654 hm1) ⟨66071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum655 (mem330 Elkies28.K28Z018.datum655 hm2) ⟨66072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144656

namespace Row144657
local instance : Fact (Nat.Prime 831109) := ⟨Elkies28.K28Z018.datum660.prime⟩
noncomputable def split : SplitData 831109 where
  t0 := Elkies28.K28Z018.datum660.translatedRoot
  t1 := Elkies28.K28Z018.datum661.translatedRoot
  t2 := Elkies28.K28Z018.datum662.translatedRoot
  exponent := Elkies28.K28Z018.datum660.exponent
  root0 := Elkies28.K28Z018.datum660.root
  root1 := Elkies28.K28Z018.datum661.root
  root2 := Elkies28.K28Z018.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66077, by decide⟩ ⟨66078, by decide⟩ ⟨66079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144657) = [(66077, 2), (66078, 2), (66079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum660 (mem330 Elkies28.K28Z018.datum660 hm0) ⟨66077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum661 (mem330 Elkies28.K28Z018.datum661 hm1) ⟨66078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum662 (mem330 Elkies28.K28Z018.datum662 hm2) ⟨66079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144657

namespace Row144658
local instance : Fact (Nat.Prime 831167) := ⟨Elkies28.K28Z018.datum665.prime⟩
noncomputable def split : SplitData 831167 where
  t0 := Elkies28.K28Z018.datum665.translatedRoot
  t1 := Elkies28.K28Z018.datum666.translatedRoot
  t2 := Elkies28.K28Z018.datum667.translatedRoot
  exponent := Elkies28.K28Z018.datum665.exponent
  root0 := Elkies28.K28Z018.datum665.root
  root1 := Elkies28.K28Z018.datum666.root
  root2 := Elkies28.K28Z018.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66082, by decide⟩ ⟨66083, by decide⟩ ⟨66084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144658) = [(66082, 2), (66083, 2), (66084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum665 (mem330 Elkies28.K28Z018.datum665 hm0) ⟨66082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum666 (mem330 Elkies28.K28Z018.datum666 hm1) ⟨66083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum667 (mem330 Elkies28.K28Z018.datum667 hm2) ⟨66084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144658

namespace Row144659
local instance : Fact (Nat.Prime 831329) := ⟨Elkies28.K28Z018.datum673.prime⟩
noncomputable def split : SplitData 831329 where
  t0 := Elkies28.K28Z018.datum673.translatedRoot
  t1 := Elkies28.K28Z018.datum674.translatedRoot
  t2 := Elkies28.K28Z018.datum675.translatedRoot
  exponent := Elkies28.K28Z018.datum673.exponent
  root0 := Elkies28.K28Z018.datum673.root
  root1 := Elkies28.K28Z018.datum674.root
  root2 := Elkies28.K28Z018.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66090, by decide⟩ ⟨66091, by decide⟩ ⟨66092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144659) = [(66090, 2), (66091, 2), (66092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum673 (mem330 Elkies28.K28Z018.datum673 hm0) ⟨66090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum674 (mem330 Elkies28.K28Z018.datum674 hm1) ⟨66091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum675 (mem330 Elkies28.K28Z018.datum675 hm2) ⟨66092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144659

namespace Row144660
local instance : Fact (Nat.Prime 831367) := ⟨Elkies28.K28Z018.datum677.prime⟩
noncomputable def split : SplitData 831367 where
  t0 := Elkies28.K28Z018.datum677.translatedRoot
  t1 := Elkies28.K28Z018.datum678.translatedRoot
  t2 := Elkies28.K28Z018.datum679.translatedRoot
  exponent := Elkies28.K28Z018.datum677.exponent
  root0 := Elkies28.K28Z018.datum677.root
  root1 := Elkies28.K28Z018.datum678.root
  root2 := Elkies28.K28Z018.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66094, by decide⟩ ⟨66095, by decide⟩ ⟨66096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144660) = [(66094, 2), (66095, 2), (66096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum677 (mem330 Elkies28.K28Z018.datum677 hm0) ⟨66094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum678 (mem330 Elkies28.K28Z018.datum678 hm1) ⟨66095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum679 (mem330 Elkies28.K28Z018.datum679 hm2) ⟨66096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144660

namespace Row144661
local instance : Fact (Nat.Prime 831503) := ⟨Elkies28.K28Z018.datum685.prime⟩
noncomputable def split : SplitData 831503 where
  t0 := Elkies28.K28Z018.datum685.translatedRoot
  t1 := Elkies28.K28Z018.datum686.translatedRoot
  t2 := Elkies28.K28Z018.datum687.translatedRoot
  exponent := Elkies28.K28Z018.datum685.exponent
  root0 := Elkies28.K28Z018.datum685.root
  root1 := Elkies28.K28Z018.datum686.root
  root2 := Elkies28.K28Z018.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66102, by decide⟩ ⟨66103, by decide⟩ ⟨66104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144661) = [(66102, 2), (66103, 2), (66104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum685 (mem330 Elkies28.K28Z018.datum685 hm0) ⟨66102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum686 (mem330 Elkies28.K28Z018.datum686 hm1) ⟨66103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum687 (mem330 Elkies28.K28Z018.datum687 hm2) ⟨66104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144661

namespace Row144662
local instance : Fact (Nat.Prime 831529) := ⟨Elkies28.K28Z018.datum688.prime⟩
noncomputable def split : SplitData 831529 where
  t0 := Elkies28.K28Z018.datum688.translatedRoot
  t1 := Elkies28.K28Z018.datum689.translatedRoot
  t2 := Elkies28.K28Z018.datum690.translatedRoot
  exponent := Elkies28.K28Z018.datum688.exponent
  root0 := Elkies28.K28Z018.datum688.root
  root1 := Elkies28.K28Z018.datum689.root
  root2 := Elkies28.K28Z018.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66105, by decide⟩ ⟨66106, by decide⟩ ⟨66107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144662) = [(66105, 2), (66106, 2), (66107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum688 (mem330 Elkies28.K28Z018.datum688 hm0) ⟨66105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum689 (mem330 Elkies28.K28Z018.datum689 hm1) ⟨66106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum690 (mem330 Elkies28.K28Z018.datum690 hm2) ⟨66107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144662

namespace Row144663
local instance : Fact (Nat.Prime 831547) := ⟨Elkies28.K28Z018.datum692.prime⟩
noncomputable def split : SplitData 831547 where
  t0 := Elkies28.K28Z018.datum692.translatedRoot
  t1 := Elkies28.K28Z018.datum693.translatedRoot
  t2 := Elkies28.K28Z018.datum694.translatedRoot
  exponent := Elkies28.K28Z018.datum692.exponent
  root0 := Elkies28.K28Z018.datum692.root
  root1 := Elkies28.K28Z018.datum693.root
  root2 := Elkies28.K28Z018.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66109, by decide⟩ ⟨66110, by decide⟩ ⟨66111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144663) = [(66109, 2), (66110, 2), (66111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum692 (mem330 Elkies28.K28Z018.datum692 hm0) ⟨66109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum693 (mem330 Elkies28.K28Z018.datum693 hm1) ⟨66110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum694 (mem330 Elkies28.K28Z018.datum694 hm2) ⟨66111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144663

namespace Row144664
local instance : Fact (Nat.Prime 831697) := ⟨Elkies28.K28Z018.datum703.prime⟩
noncomputable def split : SplitData 831697 where
  t0 := Elkies28.K28Z018.datum703.translatedRoot
  t1 := Elkies28.K28Z018.datum704.translatedRoot
  t2 := Elkies28.K28Z018.datum705.translatedRoot
  exponent := Elkies28.K28Z018.datum703.exponent
  root0 := Elkies28.K28Z018.datum703.root
  root1 := Elkies28.K28Z018.datum704.root
  root2 := Elkies28.K28Z018.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66120, by decide⟩ ⟨66121, by decide⟩ ⟨66122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144664) = [(66120, 2), (66121, 2), (66122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum703 (mem330 Elkies28.K28Z018.datum703 hm0) ⟨66120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum704 (mem330 Elkies28.K28Z018.datum704 hm1) ⟨66121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum705 (mem330 Elkies28.K28Z018.datum705 hm2) ⟨66122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144664

namespace Row144665
local instance : Fact (Nat.Prime 831709) := ⟨Elkies28.K28Z018.datum707.prime⟩
noncomputable def split : SplitData 831709 where
  t0 := Elkies28.K28Z018.datum707.translatedRoot
  t1 := Elkies28.K28Z018.datum708.translatedRoot
  t2 := Elkies28.K28Z018.datum709.translatedRoot
  exponent := Elkies28.K28Z018.datum707.exponent
  root0 := Elkies28.K28Z018.datum707.root
  root1 := Elkies28.K28Z018.datum708.root
  root2 := Elkies28.K28Z018.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66124, by decide⟩ ⟨66125, by decide⟩ ⟨66126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144665) = [(66124, 2), (66125, 2), (66126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum707 (mem330 Elkies28.K28Z018.datum707 hm0) ⟨66124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum708 (mem330 Elkies28.K28Z018.datum708 hm1) ⟨66125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum709 (mem330 Elkies28.K28Z018.datum709 hm2) ⟨66126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144665

namespace Row144666
local instance : Fact (Nat.Prime 831713) := ⟨Elkies28.K28Z018.datum710.prime⟩
noncomputable def split : SplitData 831713 where
  t0 := Elkies28.K28Z018.datum710.translatedRoot
  t1 := Elkies28.K28Z018.datum711.translatedRoot
  t2 := Elkies28.K28Z018.datum712.translatedRoot
  exponent := Elkies28.K28Z018.datum710.exponent
  root0 := Elkies28.K28Z018.datum710.root
  root1 := Elkies28.K28Z018.datum711.root
  root2 := Elkies28.K28Z018.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66127, by decide⟩ ⟨66128, by decide⟩ ⟨66129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144666) = [(66127, 2), (66128, 2), (66129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum710 (mem330 Elkies28.K28Z018.datum710 hm0) ⟨66127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum711 (mem330 Elkies28.K28Z018.datum711 hm1) ⟨66128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum712 (mem330 Elkies28.K28Z018.datum712 hm2) ⟨66129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144666

namespace Row144667
local instance : Fact (Nat.Prime 831851) := ⟨Elkies28.K28Z018.datum718.prime⟩
noncomputable def split : SplitData 831851 where
  t0 := Elkies28.K28Z018.datum718.translatedRoot
  t1 := Elkies28.K28Z018.datum719.translatedRoot
  t2 := Elkies28.K28Z018.datum720.translatedRoot
  exponent := Elkies28.K28Z018.datum718.exponent
  root0 := Elkies28.K28Z018.datum718.root
  root1 := Elkies28.K28Z018.datum719.root
  root2 := Elkies28.K28Z018.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66135, by decide⟩ ⟨66136, by decide⟩ ⟨66137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144667) = [(66135, 2), (66136, 2), (66137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum718 (mem330 Elkies28.K28Z018.datum718 hm0) ⟨66135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum719 (mem330 Elkies28.K28Z018.datum719 hm1) ⟨66136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum720 (mem330 Elkies28.K28Z018.datum720 hm2) ⟨66137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144667

namespace Row144668
local instance : Fact (Nat.Prime 831913) := ⟨Elkies28.K28Z018.datum724.prime⟩
noncomputable def split : SplitData 831913 where
  t0 := Elkies28.K28Z018.datum724.translatedRoot
  t1 := Elkies28.K28Z018.datum725.translatedRoot
  t2 := Elkies28.K28Z018.datum726.translatedRoot
  exponent := Elkies28.K28Z018.datum724.exponent
  root0 := Elkies28.K28Z018.datum724.root
  root1 := Elkies28.K28Z018.datum725.root
  root2 := Elkies28.K28Z018.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66141, by decide⟩ ⟨66142, by decide⟩ ⟨66143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144668) = [(66141, 2), (66142, 2), (66143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum724 (mem330 Elkies28.K28Z018.datum724 hm0) ⟨66141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum725 (mem330 Elkies28.K28Z018.datum725 hm1) ⟨66142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum726 (mem330 Elkies28.K28Z018.datum726 hm2) ⟨66143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144668

namespace Row144669
local instance : Fact (Nat.Prime 831917) := ⟨Elkies28.K28Z018.datum727.prime⟩
noncomputable def split : SplitData 831917 where
  t0 := Elkies28.K28Z018.datum727.translatedRoot
  t1 := Elkies28.K28Z018.datum728.translatedRoot
  t2 := Elkies28.K28Z018.datum729.translatedRoot
  exponent := Elkies28.K28Z018.datum727.exponent
  root0 := Elkies28.K28Z018.datum727.root
  root1 := Elkies28.K28Z018.datum728.root
  root2 := Elkies28.K28Z018.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66144, by decide⟩ ⟨66145, by decide⟩ ⟨66146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144669) = [(66144, 2), (66145, 2), (66146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum727 (mem330 Elkies28.K28Z018.datum727 hm0) ⟨66144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum728 (mem330 Elkies28.K28Z018.datum728 hm1) ⟨66145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum729 (mem330 Elkies28.K28Z018.datum729 hm2) ⟨66146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144669

namespace Row144670
local instance : Fact (Nat.Prime 832063) := ⟨Elkies28.K28Z018.datum732.prime⟩
noncomputable def split : SplitData 832063 where
  t0 := Elkies28.K28Z018.datum732.translatedRoot
  t1 := Elkies28.K28Z018.datum733.translatedRoot
  t2 := Elkies28.K28Z018.datum734.translatedRoot
  exponent := Elkies28.K28Z018.datum732.exponent
  root0 := Elkies28.K28Z018.datum732.root
  root1 := Elkies28.K28Z018.datum733.root
  root2 := Elkies28.K28Z018.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66149, by decide⟩ ⟨66150, by decide⟩ ⟨66151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144670) = [(66149, 2), (66150, 2), (66151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum732 (mem330 Elkies28.K28Z018.datum732 hm0) ⟨66149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum733 (mem330 Elkies28.K28Z018.datum733 hm1) ⟨66150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum734 (mem330 Elkies28.K28Z018.datum734 hm2) ⟨66151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144670

namespace Row144671
local instance : Fact (Nat.Prime 832159) := ⟨Elkies28.K28Z018.datum742.prime⟩
noncomputable def split : SplitData 832159 where
  t0 := Elkies28.K28Z018.datum742.translatedRoot
  t1 := Elkies28.K28Z018.datum743.translatedRoot
  t2 := Elkies28.K28Z018.datum744.translatedRoot
  exponent := Elkies28.K28Z018.datum742.exponent
  root0 := Elkies28.K28Z018.datum742.root
  root1 := Elkies28.K28Z018.datum743.root
  root2 := Elkies28.K28Z018.datum744.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66159, by decide⟩ ⟨66160, by decide⟩ ⟨66161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144671) = [(66159, 2), (66160, 2), (66161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum742 (mem330 Elkies28.K28Z018.datum742 hm0) ⟨66159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum743 (mem330 Elkies28.K28Z018.datum743 hm1) ⟨66160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum744 (mem330 Elkies28.K28Z018.datum744 hm2) ⟨66161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144671

namespace Row144672
local instance : Fact (Nat.Prime 832211) := ⟨Elkies28.K28Z018.datum745.prime⟩
noncomputable def split : SplitData 832211 where
  t0 := Elkies28.K28Z018.datum745.translatedRoot
  t1 := Elkies28.K28Z018.datum746.translatedRoot
  t2 := Elkies28.K28Z018.datum747.translatedRoot
  exponent := Elkies28.K28Z018.datum745.exponent
  root0 := Elkies28.K28Z018.datum745.root
  root1 := Elkies28.K28Z018.datum746.root
  root2 := Elkies28.K28Z018.datum747.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66162, by decide⟩ ⟨66163, by decide⟩ ⟨66164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144672) = [(66162, 2), (66163, 2), (66164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum745 (mem330 Elkies28.K28Z018.datum745 hm0) ⟨66162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum746 (mem330 Elkies28.K28Z018.datum746 hm1) ⟨66163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum747 (mem330 Elkies28.K28Z018.datum747 hm2) ⟨66164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144672

namespace Row144673
local instance : Fact (Nat.Prime 832327) := ⟨Elkies28.K28Z018.datum751.prime⟩
noncomputable def split : SplitData 832327 where
  t0 := Elkies28.K28Z018.datum751.translatedRoot
  t1 := Elkies28.K28Z018.datum752.translatedRoot
  t2 := Elkies28.K28Z018.datum753.translatedRoot
  exponent := Elkies28.K28Z018.datum751.exponent
  root0 := Elkies28.K28Z018.datum751.root
  root1 := Elkies28.K28Z018.datum752.root
  root2 := Elkies28.K28Z018.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66168, by decide⟩ ⟨66169, by decide⟩ ⟨66170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144673) = [(66168, 2), (66169, 2), (66170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum751 (mem330 Elkies28.K28Z018.datum751 hm0) ⟨66168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum752 (mem330 Elkies28.K28Z018.datum752 hm1) ⟨66169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum753 (mem330 Elkies28.K28Z018.datum753 hm2) ⟨66170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144673

namespace Row144674
local instance : Fact (Nat.Prime 832367) := ⟨Elkies28.K28Z018.datum757.prime⟩
noncomputable def split : SplitData 832367 where
  t0 := Elkies28.K28Z018.datum757.translatedRoot
  t1 := Elkies28.K28Z018.datum758.translatedRoot
  t2 := Elkies28.K28Z018.datum759.translatedRoot
  exponent := Elkies28.K28Z018.datum757.exponent
  root0 := Elkies28.K28Z018.datum757.root
  root1 := Elkies28.K28Z018.datum758.root
  root2 := Elkies28.K28Z018.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66174, by decide⟩ ⟨66175, by decide⟩ ⟨66176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144674) = [(66174, 2), (66175, 2), (66176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum757 (mem330 Elkies28.K28Z018.datum757 hm0) ⟨66174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum758 (mem330 Elkies28.K28Z018.datum758 hm1) ⟨66175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum759 (mem330 Elkies28.K28Z018.datum759 hm2) ⟨66176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144674

namespace Row144675
local instance : Fact (Nat.Prime 832373) := ⟨Elkies28.K28Z018.datum761.prime⟩
noncomputable def split : SplitData 832373 where
  t0 := Elkies28.K28Z018.datum761.translatedRoot
  t1 := Elkies28.K28Z018.datum762.translatedRoot
  t2 := Elkies28.K28Z018.datum763.translatedRoot
  exponent := Elkies28.K28Z018.datum761.exponent
  root0 := Elkies28.K28Z018.datum761.root
  root1 := Elkies28.K28Z018.datum762.root
  root2 := Elkies28.K28Z018.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66178, by decide⟩ ⟨66179, by decide⟩ ⟨66180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144675) = [(66178, 2), (66179, 2), (66180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum761 (mem330 Elkies28.K28Z018.datum761 hm0) ⟨66178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum762 (mem330 Elkies28.K28Z018.datum762 hm1) ⟨66179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum763 (mem330 Elkies28.K28Z018.datum763 hm2) ⟨66180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144675

namespace Row144676
local instance : Fact (Nat.Prime 832399) := ⟨Elkies28.K28Z018.datum765.prime⟩
noncomputable def split : SplitData 832399 where
  t0 := Elkies28.K28Z018.datum765.translatedRoot
  t1 := Elkies28.K28Z018.datum766.translatedRoot
  t2 := Elkies28.K28Z018.datum767.translatedRoot
  exponent := Elkies28.K28Z018.datum765.exponent
  root0 := Elkies28.K28Z018.datum765.root
  root1 := Elkies28.K28Z018.datum766.root
  root2 := Elkies28.K28Z018.datum767.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66182, by decide⟩ ⟨66183, by decide⟩ ⟨66184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144676) = [(66182, 2), (66183, 2), (66184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum765 (mem330 Elkies28.K28Z018.datum765 hm0) ⟨66182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum766 (mem330 Elkies28.K28Z018.datum766 hm1) ⟨66183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum767 (mem330 Elkies28.K28Z018.datum767 hm2) ⟨66184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144676

namespace Row144677
local instance : Fact (Nat.Prime 832477) := ⟨Elkies28.K28Z018.datum770.prime⟩
noncomputable def split : SplitData 832477 where
  t0 := Elkies28.K28Z018.datum770.translatedRoot
  t1 := Elkies28.K28Z018.datum771.translatedRoot
  t2 := Elkies28.K28Z018.datum772.translatedRoot
  exponent := Elkies28.K28Z018.datum770.exponent
  root0 := Elkies28.K28Z018.datum770.root
  root1 := Elkies28.K28Z018.datum771.root
  root2 := Elkies28.K28Z018.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66187, by decide⟩ ⟨66188, by decide⟩ ⟨66189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144677) = [(66187, 2), (66188, 2), (66189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum770 (mem330 Elkies28.K28Z018.datum770 hm0) ⟨66187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum771 (mem330 Elkies28.K28Z018.datum771 hm1) ⟨66188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum772 (mem330 Elkies28.K28Z018.datum772 hm2) ⟨66189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144677

namespace Row144678
local instance : Fact (Nat.Prime 832487) := ⟨Elkies28.K28Z018.datum774.prime⟩
noncomputable def split : SplitData 832487 where
  t0 := Elkies28.K28Z018.datum774.translatedRoot
  t1 := Elkies28.K28Z018.datum775.translatedRoot
  t2 := Elkies28.K28Z018.datum776.translatedRoot
  exponent := Elkies28.K28Z018.datum774.exponent
  root0 := Elkies28.K28Z018.datum774.root
  root1 := Elkies28.K28Z018.datum775.root
  root2 := Elkies28.K28Z018.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66191, by decide⟩ ⟨66192, by decide⟩ ⟨66193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144678) = [(66191, 2), (66192, 2), (66193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum774 (mem330 Elkies28.K28Z018.datum774 hm0) ⟨66191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum775 (mem330 Elkies28.K28Z018.datum775 hm1) ⟨66192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum776 (mem330 Elkies28.K28Z018.datum776 hm2) ⟨66193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144678

namespace Row144679
local instance : Fact (Nat.Prime 832493) := ⟨Elkies28.K28Z018.datum777.prime⟩
noncomputable def split : SplitData 832493 where
  t0 := Elkies28.K28Z018.datum777.translatedRoot
  t1 := Elkies28.K28Z018.datum778.translatedRoot
  t2 := Elkies28.K28Z018.datum779.translatedRoot
  exponent := Elkies28.K28Z018.datum777.exponent
  root0 := Elkies28.K28Z018.datum777.root
  root1 := Elkies28.K28Z018.datum778.root
  root2 := Elkies28.K28Z018.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66194, by decide⟩ ⟨66195, by decide⟩ ⟨66196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144679) = [(66194, 2), (66195, 2), (66196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum777 (mem330 Elkies28.K28Z018.datum777 hm0) ⟨66194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum778 (mem330 Elkies28.K28Z018.datum778 hm1) ⟨66195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum779 (mem330 Elkies28.K28Z018.datum779 hm2) ⟨66196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144679

namespace Row144680
local instance : Fact (Nat.Prime 832519) := ⟨Elkies28.K28Z018.datum781.prime⟩
noncomputable def split : SplitData 832519 where
  t0 := Elkies28.K28Z018.datum781.translatedRoot
  t1 := Elkies28.K28Z018.datum782.translatedRoot
  t2 := Elkies28.K28Z018.datum783.translatedRoot
  exponent := Elkies28.K28Z018.datum781.exponent
  root0 := Elkies28.K28Z018.datum781.root
  root1 := Elkies28.K28Z018.datum782.root
  root2 := Elkies28.K28Z018.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66198, by decide⟩ ⟨66199, by decide⟩ ⟨66200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144680) = [(66198, 2), (66199, 2), (66200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum781 (mem330 Elkies28.K28Z018.datum781 hm0) ⟨66198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum782 (mem330 Elkies28.K28Z018.datum782 hm1) ⟨66199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum783 (mem331 Elkies28.K28Z018.datum783 hm2) ⟨66200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144680

namespace Row144681
local instance : Fact (Nat.Prime 832583) := ⟨Elkies28.K28Z018.datum784.prime⟩
noncomputable def split : SplitData 832583 where
  t0 := Elkies28.K28Z018.datum784.translatedRoot
  t1 := Elkies28.K28Z018.datum785.translatedRoot
  t2 := Elkies28.K28Z018.datum786.translatedRoot
  exponent := Elkies28.K28Z018.datum784.exponent
  root0 := Elkies28.K28Z018.datum784.root
  root1 := Elkies28.K28Z018.datum785.root
  root2 := Elkies28.K28Z018.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66201, by decide⟩ ⟨66202, by decide⟩ ⟨66203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144681) = [(66201, 2), (66202, 2), (66203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum784 (mem331 Elkies28.K28Z018.datum784 hm0) ⟨66201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum785 (mem331 Elkies28.K28Z018.datum785 hm1) ⟨66202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum786 (mem331 Elkies28.K28Z018.datum786 hm2) ⟨66203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144681

namespace Row144682
local instance : Fact (Nat.Prime 832627) := ⟨Elkies28.K28Z018.datum788.prime⟩
noncomputable def split : SplitData 832627 where
  t0 := Elkies28.K28Z018.datum788.translatedRoot
  t1 := Elkies28.K28Z018.datum789.translatedRoot
  t2 := Elkies28.K28Z018.datum790.translatedRoot
  exponent := Elkies28.K28Z018.datum788.exponent
  root0 := Elkies28.K28Z018.datum788.root
  root1 := Elkies28.K28Z018.datum789.root
  root2 := Elkies28.K28Z018.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66205, by decide⟩ ⟨66206, by decide⟩ ⟨66207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144682) = [(66205, 2), (66206, 2), (66207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum788 (mem331 Elkies28.K28Z018.datum788 hm0) ⟨66205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum789 (mem331 Elkies28.K28Z018.datum789 hm1) ⟨66206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum790 (mem331 Elkies28.K28Z018.datum790 hm2) ⟨66207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144682

namespace Row144683
local instance : Fact (Nat.Prime 832639) := ⟨Elkies28.K28Z018.datum792.prime⟩
noncomputable def split : SplitData 832639 where
  t0 := Elkies28.K28Z018.datum792.translatedRoot
  t1 := Elkies28.K28Z018.datum793.translatedRoot
  t2 := Elkies28.K28Z018.datum794.translatedRoot
  exponent := Elkies28.K28Z018.datum792.exponent
  root0 := Elkies28.K28Z018.datum792.root
  root1 := Elkies28.K28Z018.datum793.root
  root2 := Elkies28.K28Z018.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66209, by decide⟩ ⟨66210, by decide⟩ ⟨66211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144683) = [(66209, 2), (66210, 2), (66211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum792 (mem331 Elkies28.K28Z018.datum792 hm0) ⟨66209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum793 (mem331 Elkies28.K28Z018.datum793 hm1) ⟨66210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum794 (mem331 Elkies28.K28Z018.datum794 hm2) ⟨66211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144683

namespace Row144684
local instance : Fact (Nat.Prime 832679) := ⟨Elkies28.K28Z018.datum795.prime⟩
noncomputable def split : SplitData 832679 where
  t0 := Elkies28.K28Z018.datum795.translatedRoot
  t1 := Elkies28.K28Z018.datum796.translatedRoot
  t2 := Elkies28.K28Z018.datum797.translatedRoot
  exponent := Elkies28.K28Z018.datum795.exponent
  root0 := Elkies28.K28Z018.datum795.root
  root1 := Elkies28.K28Z018.datum796.root
  root2 := Elkies28.K28Z018.datum797.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66212, by decide⟩ ⟨66213, by decide⟩ ⟨66214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144684) = [(66212, 2), (66213, 2), (66214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum795 (mem331 Elkies28.K28Z018.datum795 hm0) ⟨66212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum796 (mem331 Elkies28.K28Z018.datum796 hm1) ⟨66213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum797 (mem331 Elkies28.K28Z018.datum797 hm2) ⟨66214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144684

namespace Row144685
local instance : Fact (Nat.Prime 832703) := ⟨Elkies28.K28Z018.datum799.prime⟩
noncomputable def split : SplitData 832703 where
  t0 := Elkies28.K28Z018.datum799.translatedRoot
  t1 := Elkies28.K28Z018.datum800.translatedRoot
  t2 := Elkies28.K28Z018.datum801.translatedRoot
  exponent := Elkies28.K28Z018.datum799.exponent
  root0 := Elkies28.K28Z018.datum799.root
  root1 := Elkies28.K28Z018.datum800.root
  root2 := Elkies28.K28Z018.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66216, by decide⟩ ⟨66217, by decide⟩ ⟨66218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144685) = [(66216, 2), (66217, 2), (66218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum799 (mem331 Elkies28.K28Z018.datum799 hm0) ⟨66216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum800 (mem331 Elkies28.K28Z018.datum800 hm1) ⟨66217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum801 (mem331 Elkies28.K28Z018.datum801 hm2) ⟨66218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144685

namespace Row144686
local instance : Fact (Nat.Prime 832757) := ⟨Elkies28.K28Z018.datum803.prime⟩
noncomputable def split : SplitData 832757 where
  t0 := Elkies28.K28Z018.datum803.translatedRoot
  t1 := Elkies28.K28Z018.datum804.translatedRoot
  t2 := Elkies28.K28Z018.datum805.translatedRoot
  exponent := Elkies28.K28Z018.datum803.exponent
  root0 := Elkies28.K28Z018.datum803.root
  root1 := Elkies28.K28Z018.datum804.root
  root2 := Elkies28.K28Z018.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66220, by decide⟩ ⟨66221, by decide⟩ ⟨66222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144686) = [(66220, 2), (66221, 2), (66222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum803 (mem331 Elkies28.K28Z018.datum803 hm0) ⟨66220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum804 (mem331 Elkies28.K28Z018.datum804 hm1) ⟨66221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum805 (mem331 Elkies28.K28Z018.datum805 hm2) ⟨66222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144686

namespace Row144687
local instance : Fact (Nat.Prime 832763) := ⟨Elkies28.K28Z018.datum806.prime⟩
noncomputable def split : SplitData 832763 where
  t0 := Elkies28.K28Z018.datum806.translatedRoot
  t1 := Elkies28.K28Z018.datum807.translatedRoot
  t2 := Elkies28.K28Z018.datum808.translatedRoot
  exponent := Elkies28.K28Z018.datum806.exponent
  root0 := Elkies28.K28Z018.datum806.root
  root1 := Elkies28.K28Z018.datum807.root
  root2 := Elkies28.K28Z018.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66223, by decide⟩ ⟨66224, by decide⟩ ⟨66225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144687) = [(66223, 2), (66224, 2), (66225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum806 (mem331 Elkies28.K28Z018.datum806 hm0) ⟨66223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum807 (mem331 Elkies28.K28Z018.datum807 hm1) ⟨66224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum808 (mem331 Elkies28.K28Z018.datum808 hm2) ⟨66225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144687

namespace Row144688
local instance : Fact (Nat.Prime 832879) := ⟨Elkies28.K28Z018.datum813.prime⟩
noncomputable def split : SplitData 832879 where
  t0 := Elkies28.K28Z018.datum813.translatedRoot
  t1 := Elkies28.K28Z018.datum814.translatedRoot
  t2 := Elkies28.K28Z018.datum815.translatedRoot
  exponent := Elkies28.K28Z018.datum813.exponent
  root0 := Elkies28.K28Z018.datum813.root
  root1 := Elkies28.K28Z018.datum814.root
  root2 := Elkies28.K28Z018.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66230, by decide⟩ ⟨66231, by decide⟩ ⟨66232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144688) = [(66230, 2), (66231, 2), (66232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum813 (mem331 Elkies28.K28Z018.datum813 hm0) ⟨66230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum814 (mem331 Elkies28.K28Z018.datum814 hm1) ⟨66231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum815 (mem331 Elkies28.K28Z018.datum815 hm2) ⟨66232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144688

namespace Row144689
local instance : Fact (Nat.Prime 833429) := ⟨Elkies28.K28Z018.datum836.prime⟩
noncomputable def split : SplitData 833429 where
  t0 := Elkies28.K28Z018.datum836.translatedRoot
  t1 := Elkies28.K28Z018.datum837.translatedRoot
  t2 := Elkies28.K28Z018.datum838.translatedRoot
  exponent := Elkies28.K28Z018.datum836.exponent
  root0 := Elkies28.K28Z018.datum836.root
  root1 := Elkies28.K28Z018.datum837.root
  root2 := Elkies28.K28Z018.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66253, by decide⟩ ⟨66254, by decide⟩ ⟨66255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144689) = [(66253, 2), (66254, 2), (66255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum836 (mem331 Elkies28.K28Z018.datum836 hm0) ⟨66253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum837 (mem331 Elkies28.K28Z018.datum837 hm1) ⟨66254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum838 (mem331 Elkies28.K28Z018.datum838 hm2) ⟨66255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144689

namespace Row144690
local instance : Fact (Nat.Prime 833717) := ⟨Elkies28.K28Z018.datum848.prime⟩
noncomputable def split : SplitData 833717 where
  t0 := Elkies28.K28Z018.datum848.translatedRoot
  t1 := Elkies28.K28Z018.datum849.translatedRoot
  t2 := Elkies28.K28Z018.datum850.translatedRoot
  exponent := Elkies28.K28Z018.datum848.exponent
  root0 := Elkies28.K28Z018.datum848.root
  root1 := Elkies28.K28Z018.datum849.root
  root2 := Elkies28.K28Z018.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66265, by decide⟩ ⟨66266, by decide⟩ ⟨66267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144690) = [(66265, 2), (66266, 2), (66267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum848 (mem331 Elkies28.K28Z018.datum848 hm0) ⟨66265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum849 (mem331 Elkies28.K28Z018.datum849 hm1) ⟨66266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum850 (mem331 Elkies28.K28Z018.datum850 hm2) ⟨66267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144690

namespace Row144691
local instance : Fact (Nat.Prime 833843) := ⟨Elkies28.K28Z018.datum855.prime⟩
noncomputable def split : SplitData 833843 where
  t0 := Elkies28.K28Z018.datum855.translatedRoot
  t1 := Elkies28.K28Z018.datum856.translatedRoot
  t2 := Elkies28.K28Z018.datum857.translatedRoot
  exponent := Elkies28.K28Z018.datum855.exponent
  root0 := Elkies28.K28Z018.datum855.root
  root1 := Elkies28.K28Z018.datum856.root
  root2 := Elkies28.K28Z018.datum857.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66272, by decide⟩ ⟨66273, by decide⟩ ⟨66274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144691) = [(66272, 2), (66273, 2), (66274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum855 (mem331 Elkies28.K28Z018.datum855 hm0) ⟨66272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum856 (mem331 Elkies28.K28Z018.datum856 hm1) ⟨66273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum857 (mem331 Elkies28.K28Z018.datum857 hm2) ⟨66274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144691

namespace Row144692
local instance : Fact (Nat.Prime 834007) := ⟨Elkies28.K28Z018.datum865.prime⟩
noncomputable def split : SplitData 834007 where
  t0 := Elkies28.K28Z018.datum865.translatedRoot
  t1 := Elkies28.K28Z018.datum866.translatedRoot
  t2 := Elkies28.K28Z018.datum867.translatedRoot
  exponent := Elkies28.K28Z018.datum865.exponent
  root0 := Elkies28.K28Z018.datum865.root
  root1 := Elkies28.K28Z018.datum866.root
  root2 := Elkies28.K28Z018.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66282, by decide⟩ ⟨66283, by decide⟩ ⟨66284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144692) = [(66282, 2), (66283, 2), (66284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum865 (mem331 Elkies28.K28Z018.datum865 hm0) ⟨66282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum866 (mem331 Elkies28.K28Z018.datum866 hm1) ⟨66283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum867 (mem331 Elkies28.K28Z018.datum867 hm2) ⟨66284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144692

namespace Row144693
local instance : Fact (Nat.Prime 834131) := ⟨Elkies28.K28Z018.datum871.prime⟩
noncomputable def split : SplitData 834131 where
  t0 := Elkies28.K28Z018.datum871.translatedRoot
  t1 := Elkies28.K28Z018.datum872.translatedRoot
  t2 := Elkies28.K28Z018.datum873.translatedRoot
  exponent := Elkies28.K28Z018.datum871.exponent
  root0 := Elkies28.K28Z018.datum871.root
  root1 := Elkies28.K28Z018.datum872.root
  root2 := Elkies28.K28Z018.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66288, by decide⟩ ⟨66289, by decide⟩ ⟨66290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144693) = [(66288, 2), (66289, 2), (66290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum871 (mem331 Elkies28.K28Z018.datum871 hm0) ⟨66288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum872 (mem331 Elkies28.K28Z018.datum872 hm1) ⟨66289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum873 (mem331 Elkies28.K28Z018.datum873 hm2) ⟨66290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144693

namespace Row144694
local instance : Fact (Nat.Prime 834221) := ⟨Elkies28.K28Z018.datum877.prime⟩
noncomputable def split : SplitData 834221 where
  t0 := Elkies28.K28Z018.datum877.translatedRoot
  t1 := Elkies28.K28Z018.datum878.translatedRoot
  t2 := Elkies28.K28Z018.datum879.translatedRoot
  exponent := Elkies28.K28Z018.datum877.exponent
  root0 := Elkies28.K28Z018.datum877.root
  root1 := Elkies28.K28Z018.datum878.root
  root2 := Elkies28.K28Z018.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66294, by decide⟩ ⟨66295, by decide⟩ ⟨66296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144694) = [(66294, 2), (66295, 2), (66296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum877 (mem331 Elkies28.K28Z018.datum877 hm0) ⟨66294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum878 (mem331 Elkies28.K28Z018.datum878 hm1) ⟨66295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum879 (mem331 Elkies28.K28Z018.datum879 hm2) ⟨66296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144694

namespace Row144695
local instance : Fact (Nat.Prime 834259) := ⟨Elkies28.K28Z018.datum881.prime⟩
noncomputable def split : SplitData 834259 where
  t0 := Elkies28.K28Z018.datum881.translatedRoot
  t1 := Elkies28.K28Z018.datum882.translatedRoot
  t2 := Elkies28.K28Z018.datum883.translatedRoot
  exponent := Elkies28.K28Z018.datum881.exponent
  root0 := Elkies28.K28Z018.datum881.root
  root1 := Elkies28.K28Z018.datum882.root
  root2 := Elkies28.K28Z018.datum883.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66298, by decide⟩ ⟨66299, by decide⟩ ⟨66300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144695) = [(66298, 2), (66299, 2), (66300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum881 (mem331 Elkies28.K28Z018.datum881 hm0) ⟨66298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum882 (mem331 Elkies28.K28Z018.datum882 hm1) ⟨66299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum883 (mem331 Elkies28.K28Z018.datum883 hm2) ⟨66300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144695

namespace Row144696
local instance : Fact (Nat.Prime 834269) := ⟨Elkies28.K28Z018.datum884.prime⟩
noncomputable def split : SplitData 834269 where
  t0 := Elkies28.K28Z018.datum884.translatedRoot
  t1 := Elkies28.K28Z018.datum885.translatedRoot
  t2 := Elkies28.K28Z018.datum886.translatedRoot
  exponent := Elkies28.K28Z018.datum884.exponent
  root0 := Elkies28.K28Z018.datum884.root
  root1 := Elkies28.K28Z018.datum885.root
  root2 := Elkies28.K28Z018.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66301, by decide⟩ ⟨66302, by decide⟩ ⟨66303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144696) = [(66301, 2), (66302, 2), (66303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum884 (mem331 Elkies28.K28Z018.datum884 hm0) ⟨66301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum885 (mem331 Elkies28.K28Z018.datum885 hm1) ⟨66302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum886 (mem331 Elkies28.K28Z018.datum886 hm2) ⟨66303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144696

namespace Row144697
local instance : Fact (Nat.Prime 834311) := ⟨Elkies28.K28Z018.datum891.prime⟩
noncomputable def split : SplitData 834311 where
  t0 := Elkies28.K28Z018.datum891.translatedRoot
  t1 := Elkies28.K28Z018.datum892.translatedRoot
  t2 := Elkies28.K28Z018.datum893.translatedRoot
  exponent := Elkies28.K28Z018.datum891.exponent
  root0 := Elkies28.K28Z018.datum891.root
  root1 := Elkies28.K28Z018.datum892.root
  root2 := Elkies28.K28Z018.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66308, by decide⟩ ⟨66309, by decide⟩ ⟨66310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144697) = [(66308, 2), (66309, 2), (66310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum891 (mem331 Elkies28.K28Z018.datum891 hm0) ⟨66308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum892 (mem331 Elkies28.K28Z018.datum892 hm1) ⟨66309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum893 (mem331 Elkies28.K28Z018.datum893 hm2) ⟨66310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144697

namespace Row144698
local instance : Fact (Nat.Prime 834439) := ⟨Elkies28.K28Z018.datum897.prime⟩
noncomputable def split : SplitData 834439 where
  t0 := Elkies28.K28Z018.datum897.translatedRoot
  t1 := Elkies28.K28Z018.datum898.translatedRoot
  t2 := Elkies28.K28Z018.datum899.translatedRoot
  exponent := Elkies28.K28Z018.datum897.exponent
  root0 := Elkies28.K28Z018.datum897.root
  root1 := Elkies28.K28Z018.datum898.root
  root2 := Elkies28.K28Z018.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66314, by decide⟩ ⟨66315, by decide⟩ ⟨66316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144698) = [(66314, 2), (66315, 2), (66316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum897 (mem331 Elkies28.K28Z018.datum897 hm0) ⟨66314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum898 (mem331 Elkies28.K28Z018.datum898 hm1) ⟨66315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum899 (mem331 Elkies28.K28Z018.datum899 hm2) ⟨66316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144698

namespace Row144699
local instance : Fact (Nat.Prime 834593) := ⟨Elkies28.K28Z018.datum906.prime⟩
noncomputable def split : SplitData 834593 where
  t0 := Elkies28.K28Z018.datum906.translatedRoot
  t1 := Elkies28.K28Z018.datum907.translatedRoot
  t2 := Elkies28.K28Z018.datum908.translatedRoot
  exponent := Elkies28.K28Z018.datum906.exponent
  root0 := Elkies28.K28Z018.datum906.root
  root1 := Elkies28.K28Z018.datum907.root
  root2 := Elkies28.K28Z018.datum908.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66323, by decide⟩ ⟨66324, by decide⟩ ⟨66325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144699) = [(66323, 2), (66324, 2), (66325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum906 (mem331 Elkies28.K28Z018.datum906 hm0) ⟨66323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum907 (mem331 Elkies28.K28Z018.datum907 hm1) ⟨66324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum908 (mem331 Elkies28.K28Z018.datum908 hm2) ⟨66325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144699

namespace Row144700
local instance : Fact (Nat.Prime 834629) := ⟨Elkies28.K28Z018.datum913.prime⟩
noncomputable def split : SplitData 834629 where
  t0 := Elkies28.K28Z018.datum913.translatedRoot
  t1 := Elkies28.K28Z018.datum914.translatedRoot
  t2 := Elkies28.K28Z018.datum915.translatedRoot
  exponent := Elkies28.K28Z018.datum913.exponent
  root0 := Elkies28.K28Z018.datum913.root
  root1 := Elkies28.K28Z018.datum914.root
  root2 := Elkies28.K28Z018.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66330, by decide⟩ ⟨66331, by decide⟩ ⟨66332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144700) = [(66330, 2), (66331, 2), (66332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum913 (mem331 Elkies28.K28Z018.datum913 hm0) ⟨66330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum914 (mem331 Elkies28.K28Z018.datum914 hm1) ⟨66331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum915 (mem331 Elkies28.K28Z018.datum915 hm2) ⟨66332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144700

namespace Row144701
local instance : Fact (Nat.Prime 834787) := ⟨Elkies28.K28Z018.datum924.prime⟩
noncomputable def split : SplitData 834787 where
  t0 := Elkies28.K28Z018.datum924.translatedRoot
  t1 := Elkies28.K28Z018.datum925.translatedRoot
  t2 := Elkies28.K28Z018.datum926.translatedRoot
  exponent := Elkies28.K28Z018.datum924.exponent
  root0 := Elkies28.K28Z018.datum924.root
  root1 := Elkies28.K28Z018.datum925.root
  root2 := Elkies28.K28Z018.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66341, by decide⟩ ⟨66342, by decide⟩ ⟨66343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144701) = [(66341, 2), (66342, 2), (66343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum924 (mem331 Elkies28.K28Z018.datum924 hm0) ⟨66341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum925 (mem331 Elkies28.K28Z018.datum925 hm1) ⟨66342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum926 (mem331 Elkies28.K28Z018.datum926 hm2) ⟨66343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144701

namespace Row144702
local instance : Fact (Nat.Prime 834797) := ⟨Elkies28.K28Z018.datum927.prime⟩
noncomputable def split : SplitData 834797 where
  t0 := Elkies28.K28Z018.datum927.translatedRoot
  t1 := Elkies28.K28Z018.datum928.translatedRoot
  t2 := Elkies28.K28Z018.datum929.translatedRoot
  exponent := Elkies28.K28Z018.datum927.exponent
  root0 := Elkies28.K28Z018.datum927.root
  root1 := Elkies28.K28Z018.datum928.root
  root2 := Elkies28.K28Z018.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66344, by decide⟩ ⟨66345, by decide⟩ ⟨66346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144702) = [(66344, 2), (66345, 2), (66346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum927 (mem331 Elkies28.K28Z018.datum927 hm0) ⟨66344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum928 (mem331 Elkies28.K28Z018.datum928 hm1) ⟨66345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum929 (mem331 Elkies28.K28Z018.datum929 hm2) ⟨66346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144702

namespace Row144703
local instance : Fact (Nat.Prime 834811) := ⟨Elkies28.K28Z018.datum930.prime⟩
noncomputable def split : SplitData 834811 where
  t0 := Elkies28.K28Z018.datum930.translatedRoot
  t1 := Elkies28.K28Z018.datum931.translatedRoot
  t2 := Elkies28.K28Z018.datum932.translatedRoot
  exponent := Elkies28.K28Z018.datum930.exponent
  root0 := Elkies28.K28Z018.datum930.root
  root1 := Elkies28.K28Z018.datum931.root
  root2 := Elkies28.K28Z018.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66347, by decide⟩ ⟨66348, by decide⟩ ⟨66349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144703) = [(66347, 2), (66348, 2), (66349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum930 (mem331 Elkies28.K28Z018.datum930 hm0) ⟨66347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum931 (mem331 Elkies28.K28Z018.datum931 hm1) ⟨66348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum932 (mem331 Elkies28.K28Z018.datum932 hm2) ⟨66349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144703

namespace Row144704
local instance : Fact (Nat.Prime 834829) := ⟨Elkies28.K28Z018.datum933.prime⟩
noncomputable def split : SplitData 834829 where
  t0 := Elkies28.K28Z018.datum933.translatedRoot
  t1 := Elkies28.K28Z018.datum934.translatedRoot
  t2 := Elkies28.K28Z018.datum935.translatedRoot
  exponent := Elkies28.K28Z018.datum933.exponent
  root0 := Elkies28.K28Z018.datum933.root
  root1 := Elkies28.K28Z018.datum934.root
  root2 := Elkies28.K28Z018.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66350, by decide⟩ ⟨66351, by decide⟩ ⟨66352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144704) = [(66350, 2), (66351, 2), (66352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum933 (mem331 Elkies28.K28Z018.datum933 hm0) ⟨66350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum934 (mem331 Elkies28.K28Z018.datum934 hm1) ⟨66351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum935 (mem331 Elkies28.K28Z018.datum935 hm2) ⟨66352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144704

namespace Row144705
local instance : Fact (Nat.Prime 834913) := ⟨Elkies28.K28Z018.datum938.prime⟩
noncomputable def split : SplitData 834913 where
  t0 := Elkies28.K28Z018.datum938.translatedRoot
  t1 := Elkies28.K28Z018.datum939.translatedRoot
  t2 := Elkies28.K28Z018.datum940.translatedRoot
  exponent := Elkies28.K28Z018.datum938.exponent
  root0 := Elkies28.K28Z018.datum938.root
  root1 := Elkies28.K28Z018.datum939.root
  root2 := Elkies28.K28Z018.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66355, by decide⟩ ⟨66356, by decide⟩ ⟨66357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144705) = [(66355, 2), (66356, 2), (66357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum938 (mem331 Elkies28.K28Z018.datum938 hm0) ⟨66355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum939 (mem331 Elkies28.K28Z018.datum939 hm1) ⟨66356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum940 (mem331 Elkies28.K28Z018.datum940 hm2) ⟨66357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144705

namespace Row144706
local instance : Fact (Nat.Prime 834949) := ⟨Elkies28.K28Z018.datum943.prime⟩
noncomputable def split : SplitData 834949 where
  t0 := Elkies28.K28Z018.datum943.translatedRoot
  t1 := Elkies28.K28Z018.datum944.translatedRoot
  t2 := Elkies28.K28Z018.datum945.translatedRoot
  exponent := Elkies28.K28Z018.datum943.exponent
  root0 := Elkies28.K28Z018.datum943.root
  root1 := Elkies28.K28Z018.datum944.root
  root2 := Elkies28.K28Z018.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66360, by decide⟩ ⟨66361, by decide⟩ ⟨66362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144706) = [(66360, 2), (66361, 2), (66362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum943 (mem331 Elkies28.K28Z018.datum943 hm0) ⟨66360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum944 (mem331 Elkies28.K28Z018.datum944 hm1) ⟨66361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum945 (mem331 Elkies28.K28Z018.datum945 hm2) ⟨66362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144706

namespace Row144707
local instance : Fact (Nat.Prime 835033) := ⟨Elkies28.K28Z018.datum951.prime⟩
noncomputable def split : SplitData 835033 where
  t0 := Elkies28.K28Z018.datum951.translatedRoot
  t1 := Elkies28.K28Z018.datum952.translatedRoot
  t2 := Elkies28.K28Z018.datum953.translatedRoot
  exponent := Elkies28.K28Z018.datum951.exponent
  root0 := Elkies28.K28Z018.datum951.root
  root1 := Elkies28.K28Z018.datum952.root
  root2 := Elkies28.K28Z018.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66368, by decide⟩ ⟨66369, by decide⟩ ⟨66370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144707) = [(66368, 2), (66369, 2), (66370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum951 (mem331 Elkies28.K28Z018.datum951 hm0) ⟨66368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum952 (mem331 Elkies28.K28Z018.datum952 hm1) ⟨66369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum953 (mem331 Elkies28.K28Z018.datum953 hm2) ⟨66370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144707

namespace Row144708
local instance : Fact (Nat.Prime 835441) := ⟨Elkies28.K28Z018.datum972.prime⟩
noncomputable def split : SplitData 835441 where
  t0 := Elkies28.K28Z018.datum972.translatedRoot
  t1 := Elkies28.K28Z018.datum973.translatedRoot
  t2 := Elkies28.K28Z018.datum974.translatedRoot
  exponent := Elkies28.K28Z018.datum972.exponent
  root0 := Elkies28.K28Z018.datum972.root
  root1 := Elkies28.K28Z018.datum973.root
  root2 := Elkies28.K28Z018.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66389, by decide⟩ ⟨66390, by decide⟩ ⟨66391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144708) = [(66389, 2), (66390, 2), (66391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum972 (mem331 Elkies28.K28Z018.datum972 hm0) ⟨66389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum973 (mem331 Elkies28.K28Z018.datum973 hm1) ⟨66390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum974 (mem331 Elkies28.K28Z018.datum974 hm2) ⟨66391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144708

namespace Row144709
local instance : Fact (Nat.Prime 835559) := ⟨Elkies28.K28Z018.datum978.prime⟩
noncomputable def split : SplitData 835559 where
  t0 := Elkies28.K28Z018.datum978.translatedRoot
  t1 := Elkies28.K28Z018.datum979.translatedRoot
  t2 := Elkies28.K28Z018.datum980.translatedRoot
  exponent := Elkies28.K28Z018.datum978.exponent
  root0 := Elkies28.K28Z018.datum978.root
  root1 := Elkies28.K28Z018.datum979.root
  root2 := Elkies28.K28Z018.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66395, by decide⟩ ⟨66396, by decide⟩ ⟨66397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144709) = [(66395, 2), (66396, 2), (66397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ Elkies28.K28C331.rawData := by simp [Elkies28.K28C331.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum978 (mem331 Elkies28.K28Z018.datum978 hm0) ⟨66395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum979 (mem331 Elkies28.K28Z018.datum979 hm1) ⟨66396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum980 (mem331 Elkies28.K28Z018.datum980 hm2) ⟨66397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144709

namespace Row144710
local instance : Fact (Nat.Prime 835633) := ⟨Elkies28.K28Z018.datum984.prime⟩
noncomputable def split : SplitData 835633 where
  t0 := Elkies28.K28Z018.datum984.translatedRoot
  t1 := Elkies28.K28Z018.datum985.translatedRoot
  t2 := Elkies28.K28Z018.datum986.translatedRoot
  exponent := Elkies28.K28Z018.datum984.exponent
  root0 := Elkies28.K28Z018.datum984.root
  root1 := Elkies28.K28Z018.datum985.root
  root2 := Elkies28.K28Z018.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66401, by decide⟩ ⟨66402, by decide⟩ ⟨66403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144710) = [(66401, 2), (66402, 2), (66403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum984 (mem332 Elkies28.K28Z018.datum984 hm0) ⟨66401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum985 (mem332 Elkies28.K28Z018.datum985 hm1) ⟨66402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum986 (mem332 Elkies28.K28Z018.datum986 hm2) ⟨66403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144710

namespace Row144711
local instance : Fact (Nat.Prime 835717) := ⟨Elkies28.K28Z018.datum991.prime⟩
noncomputable def split : SplitData 835717 where
  t0 := Elkies28.K28Z018.datum991.translatedRoot
  t1 := Elkies28.K28Z018.datum992.translatedRoot
  t2 := Elkies28.K28Z018.datum993.translatedRoot
  exponent := Elkies28.K28Z018.datum991.exponent
  root0 := Elkies28.K28Z018.datum991.root
  root1 := Elkies28.K28Z018.datum992.root
  root2 := Elkies28.K28Z018.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66408, by decide⟩ ⟨66409, by decide⟩ ⟨66410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144711) = [(66408, 2), (66409, 2), (66410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum991 (mem332 Elkies28.K28Z018.datum991 hm0) ⟨66408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum992 (mem332 Elkies28.K28Z018.datum992 hm1) ⟨66409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum993 (mem332 Elkies28.K28Z018.datum993 hm2) ⟨66410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144711

namespace Row144712
local instance : Fact (Nat.Prime 835739) := ⟨Elkies28.K28Z018.datum995.prime⟩
noncomputable def split : SplitData 835739 where
  t0 := Elkies28.K28Z018.datum995.translatedRoot
  t1 := Elkies28.K28Z018.datum996.translatedRoot
  t2 := Elkies28.K28Z018.datum997.translatedRoot
  exponent := Elkies28.K28Z018.datum995.exponent
  root0 := Elkies28.K28Z018.datum995.root
  root1 := Elkies28.K28Z018.datum996.root
  root2 := Elkies28.K28Z018.datum997.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66412, by decide⟩ ⟨66413, by decide⟩ ⟨66414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144712) = [(66412, 2), (66413, 2), (66414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum995 (mem332 Elkies28.K28Z018.datum995 hm0) ⟨66412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum996 (mem332 Elkies28.K28Z018.datum996 hm1) ⟨66413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum997 (mem332 Elkies28.K28Z018.datum997 hm2) ⟨66414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144712

namespace Row144713
local instance : Fact (Nat.Prime 835831) := ⟨Elkies28.K28Z019.datum003.prime⟩
noncomputable def split : SplitData 835831 where
  t0 := Elkies28.K28Z019.datum003.translatedRoot
  t1 := Elkies28.K28Z019.datum004.translatedRoot
  t2 := Elkies28.K28Z019.datum005.translatedRoot
  exponent := Elkies28.K28Z019.datum003.exponent
  root0 := Elkies28.K28Z019.datum003.root
  root1 := Elkies28.K28Z019.datum004.root
  root2 := Elkies28.K28Z019.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66420, by decide⟩ ⟨66421, by decide⟩ ⟨66422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144713) = [(66420, 2), (66421, 2), (66422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum003 (mem332 Elkies28.K28Z019.datum003 hm0) ⟨66420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum004 (mem332 Elkies28.K28Z019.datum004 hm1) ⟨66421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum005 (mem332 Elkies28.K28Z019.datum005 hm2) ⟨66422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144713

namespace Row144714
local instance : Fact (Nat.Prime 835897) := ⟨Elkies28.K28Z019.datum008.prime⟩
noncomputable def split : SplitData 835897 where
  t0 := Elkies28.K28Z019.datum008.translatedRoot
  t1 := Elkies28.K28Z019.datum009.translatedRoot
  t2 := Elkies28.K28Z019.datum010.translatedRoot
  exponent := Elkies28.K28Z019.datum008.exponent
  root0 := Elkies28.K28Z019.datum008.root
  root1 := Elkies28.K28Z019.datum009.root
  root2 := Elkies28.K28Z019.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66425, by decide⟩ ⟨66426, by decide⟩ ⟨66427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144714) = [(66425, 2), (66426, 2), (66427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum008 (mem332 Elkies28.K28Z019.datum008 hm0) ⟨66425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum009 (mem332 Elkies28.K28Z019.datum009 hm1) ⟨66426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum010 (mem332 Elkies28.K28Z019.datum010 hm2) ⟨66427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144714

namespace Row144715
local instance : Fact (Nat.Prime 835909) := ⟨Elkies28.K28Z019.datum011.prime⟩
noncomputable def split : SplitData 835909 where
  t0 := Elkies28.K28Z019.datum011.translatedRoot
  t1 := Elkies28.K28Z019.datum012.translatedRoot
  t2 := Elkies28.K28Z019.datum013.translatedRoot
  exponent := Elkies28.K28Z019.datum011.exponent
  root0 := Elkies28.K28Z019.datum011.root
  root1 := Elkies28.K28Z019.datum012.root
  root2 := Elkies28.K28Z019.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66428, by decide⟩ ⟨66429, by decide⟩ ⟨66430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144715) = [(66428, 2), (66429, 2), (66430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum011 (mem332 Elkies28.K28Z019.datum011 hm0) ⟨66428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum012 (mem332 Elkies28.K28Z019.datum012 hm1) ⟨66429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum013 (mem332 Elkies28.K28Z019.datum013 hm2) ⟨66430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144715

namespace Row144716
local instance : Fact (Nat.Prime 835927) := ⟨Elkies28.K28Z019.datum014.prime⟩
noncomputable def split : SplitData 835927 where
  t0 := Elkies28.K28Z019.datum014.translatedRoot
  t1 := Elkies28.K28Z019.datum015.translatedRoot
  t2 := Elkies28.K28Z019.datum016.translatedRoot
  exponent := Elkies28.K28Z019.datum014.exponent
  root0 := Elkies28.K28Z019.datum014.root
  root1 := Elkies28.K28Z019.datum015.root
  root2 := Elkies28.K28Z019.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66431, by decide⟩ ⟨66432, by decide⟩ ⟨66433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144716) = [(66431, 2), (66432, 2), (66433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum014 (mem332 Elkies28.K28Z019.datum014 hm0) ⟨66431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum015 (mem332 Elkies28.K28Z019.datum015 hm1) ⟨66432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum016 (mem332 Elkies28.K28Z019.datum016 hm2) ⟨66433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144716

namespace Row144717
local instance : Fact (Nat.Prime 835951) := ⟨Elkies28.K28Z019.datum017.prime⟩
noncomputable def split : SplitData 835951 where
  t0 := Elkies28.K28Z019.datum017.translatedRoot
  t1 := Elkies28.K28Z019.datum018.translatedRoot
  t2 := Elkies28.K28Z019.datum019.translatedRoot
  exponent := Elkies28.K28Z019.datum017.exponent
  root0 := Elkies28.K28Z019.datum017.root
  root1 := Elkies28.K28Z019.datum018.root
  root2 := Elkies28.K28Z019.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66434, by decide⟩ ⟨66435, by decide⟩ ⟨66436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144717) = [(66434, 2), (66435, 2), (66436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum017 (mem332 Elkies28.K28Z019.datum017 hm0) ⟨66434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum018 (mem332 Elkies28.K28Z019.datum018 hm1) ⟨66435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum019 (mem332 Elkies28.K28Z019.datum019 hm2) ⟨66436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144717

namespace Row144718
local instance : Fact (Nat.Prime 835993) := ⟨Elkies28.K28Z019.datum024.prime⟩
noncomputable def split : SplitData 835993 where
  t0 := Elkies28.K28Z019.datum024.translatedRoot
  t1 := Elkies28.K28Z019.datum025.translatedRoot
  t2 := Elkies28.K28Z019.datum026.translatedRoot
  exponent := Elkies28.K28Z019.datum024.exponent
  root0 := Elkies28.K28Z019.datum024.root
  root1 := Elkies28.K28Z019.datum025.root
  root2 := Elkies28.K28Z019.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66441, by decide⟩ ⟨66442, by decide⟩ ⟨66443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144718) = [(66441, 2), (66442, 2), (66443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum024 (mem332 Elkies28.K28Z019.datum024 hm0) ⟨66441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum025 (mem332 Elkies28.K28Z019.datum025 hm1) ⟨66442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum026 (mem332 Elkies28.K28Z019.datum026 hm2) ⟨66443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144718

namespace Row144719
local instance : Fact (Nat.Prime 836063) := ⟨Elkies28.K28Z019.datum028.prime⟩
noncomputable def split : SplitData 836063 where
  t0 := Elkies28.K28Z019.datum028.translatedRoot
  t1 := Elkies28.K28Z019.datum029.translatedRoot
  t2 := Elkies28.K28Z019.datum030.translatedRoot
  exponent := Elkies28.K28Z019.datum028.exponent
  root0 := Elkies28.K28Z019.datum028.root
  root1 := Elkies28.K28Z019.datum029.root
  root2 := Elkies28.K28Z019.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66445, by decide⟩ ⟨66446, by decide⟩ ⟨66447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144719) = [(66445, 2), (66446, 2), (66447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum028 (mem332 Elkies28.K28Z019.datum028 hm0) ⟨66445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum029 (mem332 Elkies28.K28Z019.datum029 hm1) ⟨66446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum030 (mem332 Elkies28.K28Z019.datum030 hm2) ⟨66447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144719

namespace Row144720
local instance : Fact (Nat.Prime 836153) := ⟨Elkies28.K28Z019.datum036.prime⟩
noncomputable def split : SplitData 836153 where
  t0 := Elkies28.K28Z019.datum036.translatedRoot
  t1 := Elkies28.K28Z019.datum037.translatedRoot
  t2 := Elkies28.K28Z019.datum038.translatedRoot
  exponent := Elkies28.K28Z019.datum036.exponent
  root0 := Elkies28.K28Z019.datum036.root
  root1 := Elkies28.K28Z019.datum037.root
  root2 := Elkies28.K28Z019.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66453, by decide⟩ ⟨66454, by decide⟩ ⟨66455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144720) = [(66453, 2), (66454, 2), (66455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum036 (mem332 Elkies28.K28Z019.datum036 hm0) ⟨66453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum037 (mem332 Elkies28.K28Z019.datum037 hm1) ⟨66454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum038 (mem332 Elkies28.K28Z019.datum038 hm2) ⟨66455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144720

namespace Row144721
local instance : Fact (Nat.Prime 836159) := ⟨Elkies28.K28Z019.datum039.prime⟩
noncomputable def split : SplitData 836159 where
  t0 := Elkies28.K28Z019.datum039.translatedRoot
  t1 := Elkies28.K28Z019.datum040.translatedRoot
  t2 := Elkies28.K28Z019.datum041.translatedRoot
  exponent := Elkies28.K28Z019.datum039.exponent
  root0 := Elkies28.K28Z019.datum039.root
  root1 := Elkies28.K28Z019.datum040.root
  root2 := Elkies28.K28Z019.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66456, by decide⟩ ⟨66457, by decide⟩ ⟨66458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144721) = [(66456, 2), (66457, 2), (66458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum039 (mem332 Elkies28.K28Z019.datum039 hm0) ⟨66456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum040 (mem332 Elkies28.K28Z019.datum040 hm1) ⟨66457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum041 (mem332 Elkies28.K28Z019.datum041 hm2) ⟨66458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144721

namespace Row144722
local instance : Fact (Nat.Prime 836191) := ⟨Elkies28.K28Z019.datum043.prime⟩
noncomputable def split : SplitData 836191 where
  t0 := Elkies28.K28Z019.datum043.translatedRoot
  t1 := Elkies28.K28Z019.datum044.translatedRoot
  t2 := Elkies28.K28Z019.datum045.translatedRoot
  exponent := Elkies28.K28Z019.datum043.exponent
  root0 := Elkies28.K28Z019.datum043.root
  root1 := Elkies28.K28Z019.datum044.root
  root2 := Elkies28.K28Z019.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66460, by decide⟩ ⟨66461, by decide⟩ ⟨66462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144722) = [(66460, 2), (66461, 2), (66462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum043 (mem332 Elkies28.K28Z019.datum043 hm0) ⟨66460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum044 (mem332 Elkies28.K28Z019.datum044 hm1) ⟨66461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum045 (mem332 Elkies28.K28Z019.datum045 hm2) ⟨66462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144722

namespace Row144723
local instance : Fact (Nat.Prime 836369) := ⟨Elkies28.K28Z019.datum050.prime⟩
noncomputable def split : SplitData 836369 where
  t0 := Elkies28.K28Z019.datum050.translatedRoot
  t1 := Elkies28.K28Z019.datum051.translatedRoot
  t2 := Elkies28.K28Z019.datum052.translatedRoot
  exponent := Elkies28.K28Z019.datum050.exponent
  root0 := Elkies28.K28Z019.datum050.root
  root1 := Elkies28.K28Z019.datum051.root
  root2 := Elkies28.K28Z019.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66467, by decide⟩ ⟨66468, by decide⟩ ⟨66469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144723) = [(66467, 2), (66468, 2), (66469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum050 (mem332 Elkies28.K28Z019.datum050 hm0) ⟨66467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum051 (mem332 Elkies28.K28Z019.datum051 hm1) ⟨66468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum052 (mem332 Elkies28.K28Z019.datum052 hm2) ⟨66469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144723

namespace Row144724
local instance : Fact (Nat.Prime 836449) := ⟨Elkies28.K28Z019.datum055.prime⟩
noncomputable def split : SplitData 836449 where
  t0 := Elkies28.K28Z019.datum055.translatedRoot
  t1 := Elkies28.K28Z019.datum056.translatedRoot
  t2 := Elkies28.K28Z019.datum057.translatedRoot
  exponent := Elkies28.K28Z019.datum055.exponent
  root0 := Elkies28.K28Z019.datum055.root
  root1 := Elkies28.K28Z019.datum056.root
  root2 := Elkies28.K28Z019.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66472, by decide⟩ ⟨66473, by decide⟩ ⟨66474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144724) = [(66472, 2), (66473, 2), (66474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum055 (mem332 Elkies28.K28Z019.datum055 hm0) ⟨66472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum056 (mem332 Elkies28.K28Z019.datum056 hm1) ⟨66473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum057 (mem332 Elkies28.K28Z019.datum057 hm2) ⟨66474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144724

namespace Row144725
local instance : Fact (Nat.Prime 836611) := ⟨Elkies28.K28Z019.datum063.prime⟩
noncomputable def split : SplitData 836611 where
  t0 := Elkies28.K28Z019.datum063.translatedRoot
  t1 := Elkies28.K28Z019.datum064.translatedRoot
  t2 := Elkies28.K28Z019.datum065.translatedRoot
  exponent := Elkies28.K28Z019.datum063.exponent
  root0 := Elkies28.K28Z019.datum063.root
  root1 := Elkies28.K28Z019.datum064.root
  root2 := Elkies28.K28Z019.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66480, by decide⟩ ⟨66481, by decide⟩ ⟨66482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144725) = [(66480, 2), (66481, 2), (66482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum063 (mem332 Elkies28.K28Z019.datum063 hm0) ⟨66480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum064 (mem332 Elkies28.K28Z019.datum064 hm1) ⟨66481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum065 (mem332 Elkies28.K28Z019.datum065 hm2) ⟨66482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144725

namespace Row144726
local instance : Fact (Nat.Prime 836747) := ⟨Elkies28.K28Z019.datum072.prime⟩
noncomputable def split : SplitData 836747 where
  t0 := Elkies28.K28Z019.datum072.translatedRoot
  t1 := Elkies28.K28Z019.datum073.translatedRoot
  t2 := Elkies28.K28Z019.datum074.translatedRoot
  exponent := Elkies28.K28Z019.datum072.exponent
  root0 := Elkies28.K28Z019.datum072.root
  root1 := Elkies28.K28Z019.datum073.root
  root2 := Elkies28.K28Z019.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66489, by decide⟩ ⟨66490, by decide⟩ ⟨66491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144726) = [(66489, 2), (66490, 2), (66491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum072 (mem332 Elkies28.K28Z019.datum072 hm0) ⟨66489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum073 (mem332 Elkies28.K28Z019.datum073 hm1) ⟨66490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum074 (mem332 Elkies28.K28Z019.datum074 hm2) ⟨66491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144726

namespace Row144727
local instance : Fact (Nat.Prime 836873) := ⟨Elkies28.K28Z019.datum078.prime⟩
noncomputable def split : SplitData 836873 where
  t0 := Elkies28.K28Z019.datum078.translatedRoot
  t1 := Elkies28.K28Z019.datum079.translatedRoot
  t2 := Elkies28.K28Z019.datum080.translatedRoot
  exponent := Elkies28.K28Z019.datum078.exponent
  root0 := Elkies28.K28Z019.datum078.root
  root1 := Elkies28.K28Z019.datum079.root
  root2 := Elkies28.K28Z019.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66495, by decide⟩ ⟨66496, by decide⟩ ⟨66497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144727) = [(66495, 2), (66496, 2), (66497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum078 (mem332 Elkies28.K28Z019.datum078 hm0) ⟨66495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum079 (mem332 Elkies28.K28Z019.datum079 hm1) ⟨66496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum080 (mem332 Elkies28.K28Z019.datum080 hm2) ⟨66497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144727

namespace Row144728
local instance : Fact (Nat.Prime 836881) := ⟨Elkies28.K28Z019.datum081.prime⟩
noncomputable def split : SplitData 836881 where
  t0 := Elkies28.K28Z019.datum081.translatedRoot
  t1 := Elkies28.K28Z019.datum082.translatedRoot
  t2 := Elkies28.K28Z019.datum083.translatedRoot
  exponent := Elkies28.K28Z019.datum081.exponent
  root0 := Elkies28.K28Z019.datum081.root
  root1 := Elkies28.K28Z019.datum082.root
  root2 := Elkies28.K28Z019.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66498, by decide⟩ ⟨66499, by decide⟩ ⟨66500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144728) = [(66498, 2), (66499, 2), (66500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum081 (mem332 Elkies28.K28Z019.datum081 hm0) ⟨66498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum082 (mem332 Elkies28.K28Z019.datum082 hm1) ⟨66499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum083 (mem332 Elkies28.K28Z019.datum083 hm2) ⟨66500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144728

namespace Row144729
local instance : Fact (Nat.Prime 837283) := ⟨Elkies28.K28Z019.datum095.prime⟩
noncomputable def split : SplitData 837283 where
  t0 := Elkies28.K28Z019.datum095.translatedRoot
  t1 := Elkies28.K28Z019.datum096.translatedRoot
  t2 := Elkies28.K28Z019.datum097.translatedRoot
  exponent := Elkies28.K28Z019.datum095.exponent
  root0 := Elkies28.K28Z019.datum095.root
  root1 := Elkies28.K28Z019.datum096.root
  root2 := Elkies28.K28Z019.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66512, by decide⟩ ⟨66513, by decide⟩ ⟨66514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144729) = [(66512, 2), (66513, 2), (66514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum095 (mem332 Elkies28.K28Z019.datum095 hm0) ⟨66512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum096 (mem332 Elkies28.K28Z019.datum096 hm1) ⟨66513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum097 (mem332 Elkies28.K28Z019.datum097 hm2) ⟨66514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144729

namespace Row144730
local instance : Fact (Nat.Prime 837409) := ⟨Elkies28.K28Z019.datum102.prime⟩
noncomputable def split : SplitData 837409 where
  t0 := Elkies28.K28Z019.datum102.translatedRoot
  t1 := Elkies28.K28Z019.datum103.translatedRoot
  t2 := Elkies28.K28Z019.datum104.translatedRoot
  exponent := Elkies28.K28Z019.datum102.exponent
  root0 := Elkies28.K28Z019.datum102.root
  root1 := Elkies28.K28Z019.datum103.root
  root2 := Elkies28.K28Z019.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66519, by decide⟩ ⟨66520, by decide⟩ ⟨66521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144730) = [(66519, 2), (66520, 2), (66521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum102 (mem332 Elkies28.K28Z019.datum102 hm0) ⟨66519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum103 (mem332 Elkies28.K28Z019.datum103 hm1) ⟨66520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum104 (mem332 Elkies28.K28Z019.datum104 hm2) ⟨66521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144730

namespace Row144731
local instance : Fact (Nat.Prime 837461) := ⟨Elkies28.K28Z019.datum107.prime⟩
noncomputable def split : SplitData 837461 where
  t0 := Elkies28.K28Z019.datum107.translatedRoot
  t1 := Elkies28.K28Z019.datum108.translatedRoot
  t2 := Elkies28.K28Z019.datum109.translatedRoot
  exponent := Elkies28.K28Z019.datum107.exponent
  root0 := Elkies28.K28Z019.datum107.root
  root1 := Elkies28.K28Z019.datum108.root
  root2 := Elkies28.K28Z019.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66524, by decide⟩ ⟨66525, by decide⟩ ⟨66526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144731) = [(66524, 2), (66525, 2), (66526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum107 (mem332 Elkies28.K28Z019.datum107 hm0) ⟨66524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum108 (mem332 Elkies28.K28Z019.datum108 hm1) ⟨66525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum109 (mem332 Elkies28.K28Z019.datum109 hm2) ⟨66526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144731

namespace Row144732
local instance : Fact (Nat.Prime 837583) := ⟨Elkies28.K28Z019.datum115.prime⟩
noncomputable def split : SplitData 837583 where
  t0 := Elkies28.K28Z019.datum115.translatedRoot
  t1 := Elkies28.K28Z019.datum116.translatedRoot
  t2 := Elkies28.K28Z019.datum117.translatedRoot
  exponent := Elkies28.K28Z019.datum115.exponent
  root0 := Elkies28.K28Z019.datum115.root
  root1 := Elkies28.K28Z019.datum116.root
  root2 := Elkies28.K28Z019.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66532, by decide⟩ ⟨66533, by decide⟩ ⟨66534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144732) = [(66532, 2), (66533, 2), (66534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum115 (mem332 Elkies28.K28Z019.datum115 hm0) ⟨66532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum116 (mem332 Elkies28.K28Z019.datum116 hm1) ⟨66533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum117 (mem332 Elkies28.K28Z019.datum117 hm2) ⟨66534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144732

namespace Row144733
local instance : Fact (Nat.Prime 837659) := ⟨Elkies28.K28Z019.datum121.prime⟩
noncomputable def split : SplitData 837659 where
  t0 := Elkies28.K28Z019.datum121.translatedRoot
  t1 := Elkies28.K28Z019.datum122.translatedRoot
  t2 := Elkies28.K28Z019.datum123.translatedRoot
  exponent := Elkies28.K28Z019.datum121.exponent
  root0 := Elkies28.K28Z019.datum121.root
  root1 := Elkies28.K28Z019.datum122.root
  root2 := Elkies28.K28Z019.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66538, by decide⟩ ⟨66539, by decide⟩ ⟨66540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144733) = [(66538, 2), (66539, 2), (66540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum121 (mem332 Elkies28.K28Z019.datum121 hm0) ⟨66538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum122 (mem332 Elkies28.K28Z019.datum122 hm1) ⟨66539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum123 (mem332 Elkies28.K28Z019.datum123 hm2) ⟨66540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144733

namespace Row144734
local instance : Fact (Nat.Prime 837677) := ⟨Elkies28.K28Z019.datum126.prime⟩
noncomputable def split : SplitData 837677 where
  t0 := Elkies28.K28Z019.datum126.translatedRoot
  t1 := Elkies28.K28Z019.datum127.translatedRoot
  t2 := Elkies28.K28Z019.datum128.translatedRoot
  exponent := Elkies28.K28Z019.datum126.exponent
  root0 := Elkies28.K28Z019.datum126.root
  root1 := Elkies28.K28Z019.datum127.root
  root2 := Elkies28.K28Z019.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66543, by decide⟩ ⟨66544, by decide⟩ ⟨66545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144734) = [(66543, 2), (66544, 2), (66545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum126 (mem332 Elkies28.K28Z019.datum126 hm0) ⟨66543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum127 (mem332 Elkies28.K28Z019.datum127 hm1) ⟨66544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum128 (mem332 Elkies28.K28Z019.datum128 hm2) ⟨66545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144734

namespace Row144735
local instance : Fact (Nat.Prime 837797) := ⟨Elkies28.K28Z019.datum133.prime⟩
noncomputable def split : SplitData 837797 where
  t0 := Elkies28.K28Z019.datum133.translatedRoot
  t1 := Elkies28.K28Z019.datum134.translatedRoot
  t2 := Elkies28.K28Z019.datum135.translatedRoot
  exponent := Elkies28.K28Z019.datum133.exponent
  root0 := Elkies28.K28Z019.datum133.root
  root1 := Elkies28.K28Z019.datum134.root
  root2 := Elkies28.K28Z019.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66550, by decide⟩ ⟨66551, by decide⟩ ⟨66552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144735) = [(66550, 2), (66551, 2), (66552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum133 (mem332 Elkies28.K28Z019.datum133 hm0) ⟨66550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum134 (mem332 Elkies28.K28Z019.datum134 hm1) ⟨66551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum135 (mem332 Elkies28.K28Z019.datum135 hm2) ⟨66552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144735

namespace Row144736
local instance : Fact (Nat.Prime 837833) := ⟨Elkies28.K28Z019.datum137.prime⟩
noncomputable def split : SplitData 837833 where
  t0 := Elkies28.K28Z019.datum137.translatedRoot
  t1 := Elkies28.K28Z019.datum138.translatedRoot
  t2 := Elkies28.K28Z019.datum139.translatedRoot
  exponent := Elkies28.K28Z019.datum137.exponent
  root0 := Elkies28.K28Z019.datum137.root
  root1 := Elkies28.K28Z019.datum138.root
  root2 := Elkies28.K28Z019.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66554, by decide⟩ ⟨66555, by decide⟩ ⟨66556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144736) = [(66554, 2), (66555, 2), (66556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum137 (mem332 Elkies28.K28Z019.datum137 hm0) ⟨66554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum138 (mem332 Elkies28.K28Z019.datum138 hm1) ⟨66555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum139 (mem332 Elkies28.K28Z019.datum139 hm2) ⟨66556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144736

namespace Row144737
local instance : Fact (Nat.Prime 838037) := ⟨Elkies28.K28Z019.datum148.prime⟩
noncomputable def split : SplitData 838037 where
  t0 := Elkies28.K28Z019.datum148.translatedRoot
  t1 := Elkies28.K28Z019.datum149.translatedRoot
  t2 := Elkies28.K28Z019.datum150.translatedRoot
  exponent := Elkies28.K28Z019.datum148.exponent
  root0 := Elkies28.K28Z019.datum148.root
  root1 := Elkies28.K28Z019.datum149.root
  root2 := Elkies28.K28Z019.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66565, by decide⟩ ⟨66566, by decide⟩ ⟨66567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144737) = [(66565, 2), (66566, 2), (66567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum148 (mem332 Elkies28.K28Z019.datum148 hm0) ⟨66565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum149 (mem332 Elkies28.K28Z019.datum149 hm1) ⟨66566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum150 (mem332 Elkies28.K28Z019.datum150 hm2) ⟨66567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144737

namespace Row144738
local instance : Fact (Nat.Prime 838099) := ⟨Elkies28.K28Z019.datum156.prime⟩
noncomputable def split : SplitData 838099 where
  t0 := Elkies28.K28Z019.datum156.translatedRoot
  t1 := Elkies28.K28Z019.datum157.translatedRoot
  t2 := Elkies28.K28Z019.datum158.translatedRoot
  exponent := Elkies28.K28Z019.datum156.exponent
  root0 := Elkies28.K28Z019.datum156.root
  root1 := Elkies28.K28Z019.datum157.root
  root2 := Elkies28.K28Z019.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66573, by decide⟩ ⟨66574, by decide⟩ ⟨66575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144738) = [(66573, 2), (66574, 2), (66575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum156 (mem332 Elkies28.K28Z019.datum156 hm0) ⟨66573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum157 (mem332 Elkies28.K28Z019.datum157 hm1) ⟨66574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum158 (mem332 Elkies28.K28Z019.datum158 hm2) ⟨66575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144738

namespace Row144739
local instance : Fact (Nat.Prime 838157) := ⟨Elkies28.K28Z019.datum162.prime⟩
noncomputable def split : SplitData 838157 where
  t0 := Elkies28.K28Z019.datum162.translatedRoot
  t1 := Elkies28.K28Z019.datum163.translatedRoot
  t2 := Elkies28.K28Z019.datum164.translatedRoot
  exponent := Elkies28.K28Z019.datum162.exponent
  root0 := Elkies28.K28Z019.datum162.root
  root1 := Elkies28.K28Z019.datum163.root
  root2 := Elkies28.K28Z019.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66579, by decide⟩ ⟨66580, by decide⟩ ⟨66581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144739) = [(66579, 2), (66580, 2), (66581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum162 (mem332 Elkies28.K28Z019.datum162 hm0) ⟨66579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum163 (mem332 Elkies28.K28Z019.datum163 hm1) ⟨66580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum164 (mem332 Elkies28.K28Z019.datum164 hm2) ⟨66581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144739

namespace Row144740
local instance : Fact (Nat.Prime 838169) := ⟨Elkies28.K28Z019.datum165.prime⟩
noncomputable def split : SplitData 838169 where
  t0 := Elkies28.K28Z019.datum165.translatedRoot
  t1 := Elkies28.K28Z019.datum166.translatedRoot
  t2 := Elkies28.K28Z019.datum167.translatedRoot
  exponent := Elkies28.K28Z019.datum165.exponent
  root0 := Elkies28.K28Z019.datum165.root
  root1 := Elkies28.K28Z019.datum166.root
  root2 := Elkies28.K28Z019.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66582, by decide⟩ ⟨66583, by decide⟩ ⟨66584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144740) = [(66582, 2), (66583, 2), (66584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum165 (mem332 Elkies28.K28Z019.datum165 hm0) ⟨66582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum166 (mem332 Elkies28.K28Z019.datum166 hm1) ⟨66583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum167 (mem332 Elkies28.K28Z019.datum167 hm2) ⟨66584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144740

namespace Row144741
local instance : Fact (Nat.Prime 838193) := ⟨Elkies28.K28Z019.datum168.prime⟩
noncomputable def split : SplitData 838193 where
  t0 := Elkies28.K28Z019.datum168.translatedRoot
  t1 := Elkies28.K28Z019.datum169.translatedRoot
  t2 := Elkies28.K28Z019.datum170.translatedRoot
  exponent := Elkies28.K28Z019.datum168.exponent
  root0 := Elkies28.K28Z019.datum168.root
  root1 := Elkies28.K28Z019.datum169.root
  root2 := Elkies28.K28Z019.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66585, by decide⟩ ⟨66586, by decide⟩ ⟨66587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144741) = [(66585, 2), (66586, 2), (66587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum168 (mem332 Elkies28.K28Z019.datum168 hm0) ⟨66585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum169 (mem332 Elkies28.K28Z019.datum169 hm1) ⟨66586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum170 (mem332 Elkies28.K28Z019.datum170 hm2) ⟨66587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144741

namespace Row144742
local instance : Fact (Nat.Prime 838249) := ⟨Elkies28.K28Z019.datum173.prime⟩
noncomputable def split : SplitData 838249 where
  t0 := Elkies28.K28Z019.datum173.translatedRoot
  t1 := Elkies28.K28Z019.datum174.translatedRoot
  t2 := Elkies28.K28Z019.datum175.translatedRoot
  exponent := Elkies28.K28Z019.datum173.exponent
  root0 := Elkies28.K28Z019.datum173.root
  root1 := Elkies28.K28Z019.datum174.root
  root2 := Elkies28.K28Z019.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66590, by decide⟩ ⟨66591, by decide⟩ ⟨66592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144742) = [(66590, 2), (66591, 2), (66592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum173 (mem332 Elkies28.K28Z019.datum173 hm0) ⟨66590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum174 (mem332 Elkies28.K28Z019.datum174 hm1) ⟨66591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum175 (mem332 Elkies28.K28Z019.datum175 hm2) ⟨66592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144742

namespace Row144743
local instance : Fact (Nat.Prime 838379) := ⟨Elkies28.K28Z019.datum179.prime⟩
noncomputable def split : SplitData 838379 where
  t0 := Elkies28.K28Z019.datum179.translatedRoot
  t1 := Elkies28.K28Z019.datum180.translatedRoot
  t2 := Elkies28.K28Z019.datum181.translatedRoot
  exponent := Elkies28.K28Z019.datum179.exponent
  root0 := Elkies28.K28Z019.datum179.root
  root1 := Elkies28.K28Z019.datum180.root
  root2 := Elkies28.K28Z019.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66596, by decide⟩ ⟨66597, by decide⟩ ⟨66598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144743) = [(66596, 2), (66597, 2), (66598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum179 (mem332 Elkies28.K28Z019.datum179 hm0) ⟨66596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum180 (mem332 Elkies28.K28Z019.datum180 hm1) ⟨66597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum181 (mem332 Elkies28.K28Z019.datum181 hm2) ⟨66598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144743

namespace Row144744
local instance : Fact (Nat.Prime 838391) := ⟨Elkies28.K28Z019.datum182.prime⟩
noncomputable def split : SplitData 838391 where
  t0 := Elkies28.K28Z019.datum182.translatedRoot
  t1 := Elkies28.K28Z019.datum183.translatedRoot
  t2 := Elkies28.K28Z019.datum184.translatedRoot
  exponent := Elkies28.K28Z019.datum182.exponent
  root0 := Elkies28.K28Z019.datum182.root
  root1 := Elkies28.K28Z019.datum183.root
  root2 := Elkies28.K28Z019.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66599, by decide⟩ ⟨66600, by decide⟩ ⟨66601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144744) = [(66599, 2), (66600, 2), (66601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ Elkies28.K28C332.rawData := by simp [Elkies28.K28C332.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum182 (mem332 Elkies28.K28Z019.datum182 hm0) ⟨66599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum183 (mem333 Elkies28.K28Z019.datum183 hm1) ⟨66600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum184 (mem333 Elkies28.K28Z019.datum184 hm2) ⟨66601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144744

namespace Row144745
local instance : Fact (Nat.Prime 838483) := ⟨Elkies28.K28Z019.datum191.prime⟩
noncomputable def split : SplitData 838483 where
  t0 := Elkies28.K28Z019.datum191.translatedRoot
  t1 := Elkies28.K28Z019.datum192.translatedRoot
  t2 := Elkies28.K28Z019.datum193.translatedRoot
  exponent := Elkies28.K28Z019.datum191.exponent
  root0 := Elkies28.K28Z019.datum191.root
  root1 := Elkies28.K28Z019.datum192.root
  root2 := Elkies28.K28Z019.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66608, by decide⟩ ⟨66609, by decide⟩ ⟨66610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144745) = [(66608, 2), (66609, 2), (66610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum191 (mem333 Elkies28.K28Z019.datum191 hm0) ⟨66608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum192 (mem333 Elkies28.K28Z019.datum192 hm1) ⟨66609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum193 (mem333 Elkies28.K28Z019.datum193 hm2) ⟨66610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144745

namespace Row144746
local instance : Fact (Nat.Prime 838553) := ⟨Elkies28.K28Z019.datum194.prime⟩
noncomputable def split : SplitData 838553 where
  t0 := Elkies28.K28Z019.datum194.translatedRoot
  t1 := Elkies28.K28Z019.datum195.translatedRoot
  t2 := Elkies28.K28Z019.datum196.translatedRoot
  exponent := Elkies28.K28Z019.datum194.exponent
  root0 := Elkies28.K28Z019.datum194.root
  root1 := Elkies28.K28Z019.datum195.root
  root2 := Elkies28.K28Z019.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66611, by decide⟩ ⟨66612, by decide⟩ ⟨66613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144746) = [(66611, 2), (66612, 2), (66613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum194 (mem333 Elkies28.K28Z019.datum194 hm0) ⟨66611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum195 (mem333 Elkies28.K28Z019.datum195 hm1) ⟨66612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum196 (mem333 Elkies28.K28Z019.datum196 hm2) ⟨66613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144746

namespace Row144747
local instance : Fact (Nat.Prime 838657) := ⟨Elkies28.K28Z019.datum202.prime⟩
noncomputable def split : SplitData 838657 where
  t0 := Elkies28.K28Z019.datum202.translatedRoot
  t1 := Elkies28.K28Z019.datum203.translatedRoot
  t2 := Elkies28.K28Z019.datum204.translatedRoot
  exponent := Elkies28.K28Z019.datum202.exponent
  root0 := Elkies28.K28Z019.datum202.root
  root1 := Elkies28.K28Z019.datum203.root
  root2 := Elkies28.K28Z019.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66619, by decide⟩ ⟨66620, by decide⟩ ⟨66621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144747) = [(66619, 2), (66620, 2), (66621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum202 (mem333 Elkies28.K28Z019.datum202 hm0) ⟨66619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum203 (mem333 Elkies28.K28Z019.datum203 hm1) ⟨66620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum204 (mem333 Elkies28.K28Z019.datum204 hm2) ⟨66621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144747

def part000 : List (Fin 149155) := [rowFin 144648, rowFin 144649, rowFin 144650, rowFin 144651, rowFin 144652, rowFin 144653, rowFin 144654, rowFin 144655, rowFin 144656, rowFin 144657]

def part001 : List (Fin 149155) := [rowFin 144658, rowFin 144659, rowFin 144660, rowFin 144661, rowFin 144662, rowFin 144663, rowFin 144664, rowFin 144665, rowFin 144666, rowFin 144667]

def part002 : List (Fin 149155) := [rowFin 144668, rowFin 144669, rowFin 144670, rowFin 144671, rowFin 144672, rowFin 144673, rowFin 144674, rowFin 144675, rowFin 144676, rowFin 144677]

def part003 : List (Fin 149155) := [rowFin 144678, rowFin 144679, rowFin 144680, rowFin 144681, rowFin 144682, rowFin 144683, rowFin 144684, rowFin 144685, rowFin 144686, rowFin 144687]

def part004 : List (Fin 149155) := [rowFin 144688, rowFin 144689, rowFin 144690, rowFin 144691, rowFin 144692, rowFin 144693, rowFin 144694, rowFin 144695, rowFin 144696, rowFin 144697]

def part005 : List (Fin 149155) := [rowFin 144698, rowFin 144699, rowFin 144700, rowFin 144701, rowFin 144702, rowFin 144703, rowFin 144704, rowFin 144705, rowFin 144706, rowFin 144707]

def part006 : List (Fin 149155) := [rowFin 144708, rowFin 144709, rowFin 144710, rowFin 144711, rowFin 144712, rowFin 144713, rowFin 144714, rowFin 144715, rowFin 144716, rowFin 144717]

def part007 : List (Fin 149155) := [rowFin 144718, rowFin 144719, rowFin 144720, rowFin 144721, rowFin 144722, rowFin 144723, rowFin 144724, rowFin 144725, rowFin 144726, rowFin 144727]

def part008 : List (Fin 149155) := [rowFin 144728, rowFin 144729, rowFin 144730, rowFin 144731, rowFin 144732, rowFin 144733, rowFin 144734, rowFin 144735, rowFin 144736, rowFin 144737]

def part009 : List (Fin 149155) := [rowFin 144738, rowFin 144739, rowFin 144740, rowFin 144741, rowFin 144742, rowFin 144743, rowFin 144744, rowFin 144745, rowFin 144746, rowFin 144747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144648.done (And.intro Row144649.done (And.intro Row144650.done (And.intro Row144651.done (And.intro Row144652.done (And.intro Row144653.done (And.intro Row144654.done (And.intro Row144655.done (And.intro Row144656.done (Row144657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144658.done (And.intro Row144659.done (And.intro Row144660.done (And.intro Row144661.done (And.intro Row144662.done (And.intro Row144663.done (And.intro Row144664.done (And.intro Row144665.done (And.intro Row144666.done (Row144667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144668.done (And.intro Row144669.done (And.intro Row144670.done (And.intro Row144671.done (And.intro Row144672.done (And.intro Row144673.done (And.intro Row144674.done (And.intro Row144675.done (And.intro Row144676.done (Row144677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144678.done (And.intro Row144679.done (And.intro Row144680.done (And.intro Row144681.done (And.intro Row144682.done (And.intro Row144683.done (And.intro Row144684.done (And.intro Row144685.done (And.intro Row144686.done (Row144687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144688.done (And.intro Row144689.done (And.intro Row144690.done (And.intro Row144691.done (And.intro Row144692.done (And.intro Row144693.done (And.intro Row144694.done (And.intro Row144695.done (And.intro Row144696.done (Row144697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144698.done (And.intro Row144699.done (And.intro Row144700.done (And.intro Row144701.done (And.intro Row144702.done (And.intro Row144703.done (And.intro Row144704.done (And.intro Row144705.done (And.intro Row144706.done (Row144707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144708.done (And.intro Row144709.done (And.intro Row144710.done (And.intro Row144711.done (And.intro Row144712.done (And.intro Row144713.done (And.intro Row144714.done (And.intro Row144715.done (And.intro Row144716.done (Row144717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144718.done (And.intro Row144719.done (And.intro Row144720.done (And.intro Row144721.done (And.intro Row144722.done (And.intro Row144723.done (And.intro Row144724.done (And.intro Row144725.done (And.intro Row144726.done (Row144727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144728.done (And.intro Row144729.done (And.intro Row144730.done (And.intro Row144731.done (And.intro Row144732.done (And.intro Row144733.done (And.intro Row144734.done (And.intro Row144735.done (And.intro Row144736.done (Row144737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144738.done (And.intro Row144739.done (And.intro Row144740.done (And.intro Row144741.done (And.intro Row144742.done (And.intro Row144743.done (And.intro Row144744.done (And.intro Row144745.done (And.intro Row144746.done (Row144747.done)))))))))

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
end Elkies28.ScalarShards.G111
