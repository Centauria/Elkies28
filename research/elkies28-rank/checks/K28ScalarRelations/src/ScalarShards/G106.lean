import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z015
import roots.K28Z016

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G106
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem315 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C315.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem316 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C316.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem317 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C317.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

namespace Row144148
local instance : Fact (Nat.Prime 790021) := ⟨Elkies28.K28Z015.datum608.prime⟩
noncomputable def split : SplitData 790021 where
  t0 := Elkies28.K28Z015.datum608.translatedRoot
  t1 := Elkies28.K28Z015.datum609.translatedRoot
  t2 := Elkies28.K28Z015.datum610.translatedRoot
  exponent := Elkies28.K28Z015.datum608.exponent
  root0 := Elkies28.K28Z015.datum608.root
  root1 := Elkies28.K28Z015.datum609.root
  root2 := Elkies28.K28Z015.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63025, by decide⟩ ⟨63026, by decide⟩ ⟨63027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144148) = [(63025, 2), (63026, 2), (63027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum608 (mem315 Elkies28.K28Z015.datum608 hm0) ⟨63025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum609 (mem315 Elkies28.K28Z015.datum609 hm1) ⟨63026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum610 (mem315 Elkies28.K28Z015.datum610 hm2) ⟨63027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144148

namespace Row144149
local instance : Fact (Nat.Prime 790043) := ⟨Elkies28.K28Z015.datum612.prime⟩
noncomputable def split : SplitData 790043 where
  t0 := Elkies28.K28Z015.datum612.translatedRoot
  t1 := Elkies28.K28Z015.datum613.translatedRoot
  t2 := Elkies28.K28Z015.datum614.translatedRoot
  exponent := Elkies28.K28Z015.datum612.exponent
  root0 := Elkies28.K28Z015.datum612.root
  root1 := Elkies28.K28Z015.datum613.root
  root2 := Elkies28.K28Z015.datum614.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63029, by decide⟩ ⟨63030, by decide⟩ ⟨63031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144149) = [(63029, 2), (63030, 2), (63031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum612 (mem315 Elkies28.K28Z015.datum612 hm0) ⟨63029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum613 (mem315 Elkies28.K28Z015.datum613 hm1) ⟨63030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum614 (mem315 Elkies28.K28Z015.datum614 hm2) ⟨63031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144149

namespace Row144150
local instance : Fact (Nat.Prime 790169) := ⟨Elkies28.K28Z015.datum619.prime⟩
noncomputable def split : SplitData 790169 where
  t0 := Elkies28.K28Z015.datum619.translatedRoot
  t1 := Elkies28.K28Z015.datum620.translatedRoot
  t2 := Elkies28.K28Z015.datum621.translatedRoot
  exponent := Elkies28.K28Z015.datum619.exponent
  root0 := Elkies28.K28Z015.datum619.root
  root1 := Elkies28.K28Z015.datum620.root
  root2 := Elkies28.K28Z015.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63036, by decide⟩ ⟨63037, by decide⟩ ⟨63038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144150) = [(63036, 2), (63037, 2), (63038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum619 (mem315 Elkies28.K28Z015.datum619 hm0) ⟨63036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum620 (mem315 Elkies28.K28Z015.datum620 hm1) ⟨63037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum621 (mem315 Elkies28.K28Z015.datum621 hm2) ⟨63038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144150

namespace Row144151
local instance : Fact (Nat.Prime 790189) := ⟨Elkies28.K28Z015.datum622.prime⟩
noncomputable def split : SplitData 790189 where
  t0 := Elkies28.K28Z015.datum622.translatedRoot
  t1 := Elkies28.K28Z015.datum623.translatedRoot
  t2 := Elkies28.K28Z015.datum624.translatedRoot
  exponent := Elkies28.K28Z015.datum622.exponent
  root0 := Elkies28.K28Z015.datum622.root
  root1 := Elkies28.K28Z015.datum623.root
  root2 := Elkies28.K28Z015.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63039, by decide⟩ ⟨63040, by decide⟩ ⟨63041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144151) = [(63039, 2), (63040, 2), (63041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum622 (mem315 Elkies28.K28Z015.datum622 hm0) ⟨63039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum623 (mem315 Elkies28.K28Z015.datum623 hm1) ⟨63040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum624 (mem315 Elkies28.K28Z015.datum624 hm2) ⟨63041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144151

namespace Row144152
local instance : Fact (Nat.Prime 790241) := ⟨Elkies28.K28Z015.datum627.prime⟩
noncomputable def split : SplitData 790241 where
  t0 := Elkies28.K28Z015.datum627.translatedRoot
  t1 := Elkies28.K28Z015.datum628.translatedRoot
  t2 := Elkies28.K28Z015.datum629.translatedRoot
  exponent := Elkies28.K28Z015.datum627.exponent
  root0 := Elkies28.K28Z015.datum627.root
  root1 := Elkies28.K28Z015.datum628.root
  root2 := Elkies28.K28Z015.datum629.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63044, by decide⟩ ⟨63045, by decide⟩ ⟨63046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144152) = [(63044, 2), (63045, 2), (63046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum627 (mem315 Elkies28.K28Z015.datum627 hm0) ⟨63044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum628 (mem315 Elkies28.K28Z015.datum628 hm1) ⟨63045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum629 (mem315 Elkies28.K28Z015.datum629 hm2) ⟨63046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144152

namespace Row144153
local instance : Fact (Nat.Prime 790271) := ⟨Elkies28.K28Z015.datum631.prime⟩
noncomputable def split : SplitData 790271 where
  t0 := Elkies28.K28Z015.datum631.translatedRoot
  t1 := Elkies28.K28Z015.datum632.translatedRoot
  t2 := Elkies28.K28Z015.datum633.translatedRoot
  exponent := Elkies28.K28Z015.datum631.exponent
  root0 := Elkies28.K28Z015.datum631.root
  root1 := Elkies28.K28Z015.datum632.root
  root2 := Elkies28.K28Z015.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63048, by decide⟩ ⟨63049, by decide⟩ ⟨63050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144153) = [(63048, 2), (63049, 2), (63050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum631 (mem315 Elkies28.K28Z015.datum631 hm0) ⟨63048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum632 (mem315 Elkies28.K28Z015.datum632 hm1) ⟨63049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum633 (mem315 Elkies28.K28Z015.datum633 hm2) ⟨63050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144153

namespace Row144154
local instance : Fact (Nat.Prime 790277) := ⟨Elkies28.K28Z015.datum634.prime⟩
noncomputable def split : SplitData 790277 where
  t0 := Elkies28.K28Z015.datum634.translatedRoot
  t1 := Elkies28.K28Z015.datum635.translatedRoot
  t2 := Elkies28.K28Z015.datum636.translatedRoot
  exponent := Elkies28.K28Z015.datum634.exponent
  root0 := Elkies28.K28Z015.datum634.root
  root1 := Elkies28.K28Z015.datum635.root
  root2 := Elkies28.K28Z015.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63051, by decide⟩ ⟨63052, by decide⟩ ⟨63053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144154) = [(63051, 2), (63052, 2), (63053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum634 (mem315 Elkies28.K28Z015.datum634 hm0) ⟨63051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum635 (mem315 Elkies28.K28Z015.datum635 hm1) ⟨63052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum636 (mem315 Elkies28.K28Z015.datum636 hm2) ⟨63053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144154

namespace Row144155
local instance : Fact (Nat.Prime 790481) := ⟨Elkies28.K28Z015.datum648.prime⟩
noncomputable def split : SplitData 790481 where
  t0 := Elkies28.K28Z015.datum648.translatedRoot
  t1 := Elkies28.K28Z015.datum649.translatedRoot
  t2 := Elkies28.K28Z015.datum650.translatedRoot
  exponent := Elkies28.K28Z015.datum648.exponent
  root0 := Elkies28.K28Z015.datum648.root
  root1 := Elkies28.K28Z015.datum649.root
  root2 := Elkies28.K28Z015.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63065, by decide⟩ ⟨63066, by decide⟩ ⟨63067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144155) = [(63065, 2), (63066, 2), (63067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum648 (mem315 Elkies28.K28Z015.datum648 hm0) ⟨63065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum649 (mem315 Elkies28.K28Z015.datum649 hm1) ⟨63066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum650 (mem315 Elkies28.K28Z015.datum650 hm2) ⟨63067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144155

namespace Row144156
local instance : Fact (Nat.Prime 790513) := ⟨Elkies28.K28Z015.datum652.prime⟩
noncomputable def split : SplitData 790513 where
  t0 := Elkies28.K28Z015.datum652.translatedRoot
  t1 := Elkies28.K28Z015.datum653.translatedRoot
  t2 := Elkies28.K28Z015.datum654.translatedRoot
  exponent := Elkies28.K28Z015.datum652.exponent
  root0 := Elkies28.K28Z015.datum652.root
  root1 := Elkies28.K28Z015.datum653.root
  root2 := Elkies28.K28Z015.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63069, by decide⟩ ⟨63070, by decide⟩ ⟨63071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144156) = [(63069, 2), (63070, 2), (63071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum652 (mem315 Elkies28.K28Z015.datum652 hm0) ⟨63069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum653 (mem315 Elkies28.K28Z015.datum653 hm1) ⟨63070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum654 (mem315 Elkies28.K28Z015.datum654 hm2) ⟨63071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144156

namespace Row144157
local instance : Fact (Nat.Prime 790649) := ⟨Elkies28.K28Z015.datum660.prime⟩
noncomputable def split : SplitData 790649 where
  t0 := Elkies28.K28Z015.datum660.translatedRoot
  t1 := Elkies28.K28Z015.datum661.translatedRoot
  t2 := Elkies28.K28Z015.datum662.translatedRoot
  exponent := Elkies28.K28Z015.datum660.exponent
  root0 := Elkies28.K28Z015.datum660.root
  root1 := Elkies28.K28Z015.datum661.root
  root2 := Elkies28.K28Z015.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63077, by decide⟩ ⟨63078, by decide⟩ ⟨63079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144157) = [(63077, 2), (63078, 2), (63079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum660 (mem315 Elkies28.K28Z015.datum660 hm0) ⟨63077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum661 (mem315 Elkies28.K28Z015.datum661 hm1) ⟨63078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum662 (mem315 Elkies28.K28Z015.datum662 hm2) ⟨63079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144157

namespace Row144158
local instance : Fact (Nat.Prime 790651) := ⟨Elkies28.K28Z015.datum663.prime⟩
noncomputable def split : SplitData 790651 where
  t0 := Elkies28.K28Z015.datum663.translatedRoot
  t1 := Elkies28.K28Z015.datum664.translatedRoot
  t2 := Elkies28.K28Z015.datum665.translatedRoot
  exponent := Elkies28.K28Z015.datum663.exponent
  root0 := Elkies28.K28Z015.datum663.root
  root1 := Elkies28.K28Z015.datum664.root
  root2 := Elkies28.K28Z015.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63080, by decide⟩ ⟨63081, by decide⟩ ⟨63082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144158) = [(63080, 2), (63081, 2), (63082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum663 (mem315 Elkies28.K28Z015.datum663 hm0) ⟨63080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum664 (mem315 Elkies28.K28Z015.datum664 hm1) ⟨63081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum665 (mem315 Elkies28.K28Z015.datum665 hm2) ⟨63082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144158

namespace Row144159
local instance : Fact (Nat.Prime 790747) := ⟨Elkies28.K28Z015.datum669.prime⟩
noncomputable def split : SplitData 790747 where
  t0 := Elkies28.K28Z015.datum669.translatedRoot
  t1 := Elkies28.K28Z015.datum670.translatedRoot
  t2 := Elkies28.K28Z015.datum671.translatedRoot
  exponent := Elkies28.K28Z015.datum669.exponent
  root0 := Elkies28.K28Z015.datum669.root
  root1 := Elkies28.K28Z015.datum670.root
  root2 := Elkies28.K28Z015.datum671.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63086, by decide⟩ ⟨63087, by decide⟩ ⟨63088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144159) = [(63086, 2), (63087, 2), (63088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum669 (mem315 Elkies28.K28Z015.datum669 hm0) ⟨63086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum670 (mem315 Elkies28.K28Z015.datum670 hm1) ⟨63087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum671 (mem315 Elkies28.K28Z015.datum671 hm2) ⟨63088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144159

namespace Row144160
local instance : Fact (Nat.Prime 790817) := ⟨Elkies28.K28Z015.datum673.prime⟩
noncomputable def split : SplitData 790817 where
  t0 := Elkies28.K28Z015.datum673.translatedRoot
  t1 := Elkies28.K28Z015.datum674.translatedRoot
  t2 := Elkies28.K28Z015.datum675.translatedRoot
  exponent := Elkies28.K28Z015.datum673.exponent
  root0 := Elkies28.K28Z015.datum673.root
  root1 := Elkies28.K28Z015.datum674.root
  root2 := Elkies28.K28Z015.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63090, by decide⟩ ⟨63091, by decide⟩ ⟨63092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144160) = [(63090, 2), (63091, 2), (63092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum673 (mem315 Elkies28.K28Z015.datum673 hm0) ⟨63090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum674 (mem315 Elkies28.K28Z015.datum674 hm1) ⟨63091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum675 (mem315 Elkies28.K28Z015.datum675 hm2) ⟨63092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144160

namespace Row144161
local instance : Fact (Nat.Prime 790861) := ⟨Elkies28.K28Z015.datum679.prime⟩
noncomputable def split : SplitData 790861 where
  t0 := Elkies28.K28Z015.datum679.translatedRoot
  t1 := Elkies28.K28Z015.datum680.translatedRoot
  t2 := Elkies28.K28Z015.datum681.translatedRoot
  exponent := Elkies28.K28Z015.datum679.exponent
  root0 := Elkies28.K28Z015.datum679.root
  root1 := Elkies28.K28Z015.datum680.root
  root2 := Elkies28.K28Z015.datum681.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63096, by decide⟩ ⟨63097, by decide⟩ ⟨63098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144161) = [(63096, 2), (63097, 2), (63098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum679 (mem315 Elkies28.K28Z015.datum679 hm0) ⟨63096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum680 (mem315 Elkies28.K28Z015.datum680 hm1) ⟨63097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum681 (mem315 Elkies28.K28Z015.datum681 hm2) ⟨63098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144161

namespace Row144162
local instance : Fact (Nat.Prime 790927) := ⟨Elkies28.K28Z015.datum683.prime⟩
noncomputable def split : SplitData 790927 where
  t0 := Elkies28.K28Z015.datum683.translatedRoot
  t1 := Elkies28.K28Z015.datum684.translatedRoot
  t2 := Elkies28.K28Z015.datum685.translatedRoot
  exponent := Elkies28.K28Z015.datum683.exponent
  root0 := Elkies28.K28Z015.datum683.root
  root1 := Elkies28.K28Z015.datum684.root
  root2 := Elkies28.K28Z015.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63100, by decide⟩ ⟨63101, by decide⟩ ⟨63102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144162) = [(63100, 2), (63101, 2), (63102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum683 (mem315 Elkies28.K28Z015.datum683 hm0) ⟨63100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum684 (mem315 Elkies28.K28Z015.datum684 hm1) ⟨63101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum685 (mem315 Elkies28.K28Z015.datum685 hm2) ⟨63102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144162

namespace Row144163
local instance : Fact (Nat.Prime 790957) := ⟨Elkies28.K28Z015.datum686.prime⟩
noncomputable def split : SplitData 790957 where
  t0 := Elkies28.K28Z015.datum686.translatedRoot
  t1 := Elkies28.K28Z015.datum687.translatedRoot
  t2 := Elkies28.K28Z015.datum688.translatedRoot
  exponent := Elkies28.K28Z015.datum686.exponent
  root0 := Elkies28.K28Z015.datum686.root
  root1 := Elkies28.K28Z015.datum687.root
  root2 := Elkies28.K28Z015.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63103, by decide⟩ ⟨63104, by decide⟩ ⟨63105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144163) = [(63103, 2), (63104, 2), (63105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum686 (mem315 Elkies28.K28Z015.datum686 hm0) ⟨63103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum687 (mem315 Elkies28.K28Z015.datum687 hm1) ⟨63104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum688 (mem315 Elkies28.K28Z015.datum688 hm2) ⟨63105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144163

namespace Row144164
local instance : Fact (Nat.Prime 790961) := ⟨Elkies28.K28Z015.datum689.prime⟩
noncomputable def split : SplitData 790961 where
  t0 := Elkies28.K28Z015.datum689.translatedRoot
  t1 := Elkies28.K28Z015.datum690.translatedRoot
  t2 := Elkies28.K28Z015.datum691.translatedRoot
  exponent := Elkies28.K28Z015.datum689.exponent
  root0 := Elkies28.K28Z015.datum689.root
  root1 := Elkies28.K28Z015.datum690.root
  root2 := Elkies28.K28Z015.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63106, by decide⟩ ⟨63107, by decide⟩ ⟨63108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144164) = [(63106, 2), (63107, 2), (63108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum689 (mem315 Elkies28.K28Z015.datum689 hm0) ⟨63106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum690 (mem315 Elkies28.K28Z015.datum690 hm1) ⟨63107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum691 (mem315 Elkies28.K28Z015.datum691 hm2) ⟨63108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144164

namespace Row144165
local instance : Fact (Nat.Prime 790967) := ⟨Elkies28.K28Z015.datum692.prime⟩
noncomputable def split : SplitData 790967 where
  t0 := Elkies28.K28Z015.datum692.translatedRoot
  t1 := Elkies28.K28Z015.datum693.translatedRoot
  t2 := Elkies28.K28Z015.datum694.translatedRoot
  exponent := Elkies28.K28Z015.datum692.exponent
  root0 := Elkies28.K28Z015.datum692.root
  root1 := Elkies28.K28Z015.datum693.root
  root2 := Elkies28.K28Z015.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63109, by decide⟩ ⟨63110, by decide⟩ ⟨63111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144165) = [(63109, 2), (63110, 2), (63111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum692 (mem315 Elkies28.K28Z015.datum692 hm0) ⟨63109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum693 (mem315 Elkies28.K28Z015.datum693 hm1) ⟨63110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum694 (mem315 Elkies28.K28Z015.datum694 hm2) ⟨63111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144165

namespace Row144166
local instance : Fact (Nat.Prime 790969) := ⟨Elkies28.K28Z015.datum695.prime⟩
noncomputable def split : SplitData 790969 where
  t0 := Elkies28.K28Z015.datum695.translatedRoot
  t1 := Elkies28.K28Z015.datum696.translatedRoot
  t2 := Elkies28.K28Z015.datum697.translatedRoot
  exponent := Elkies28.K28Z015.datum695.exponent
  root0 := Elkies28.K28Z015.datum695.root
  root1 := Elkies28.K28Z015.datum696.root
  root2 := Elkies28.K28Z015.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63112, by decide⟩ ⟨63113, by decide⟩ ⟨63114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144166) = [(63112, 2), (63113, 2), (63114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum695 (mem315 Elkies28.K28Z015.datum695 hm0) ⟨63112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum696 (mem315 Elkies28.K28Z015.datum696 hm1) ⟨63113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum697 (mem315 Elkies28.K28Z015.datum697 hm2) ⟨63114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144166

namespace Row144167
local instance : Fact (Nat.Prime 790991) := ⟨Elkies28.K28Z015.datum698.prime⟩
noncomputable def split : SplitData 790991 where
  t0 := Elkies28.K28Z015.datum698.translatedRoot
  t1 := Elkies28.K28Z015.datum699.translatedRoot
  t2 := Elkies28.K28Z015.datum700.translatedRoot
  exponent := Elkies28.K28Z015.datum698.exponent
  root0 := Elkies28.K28Z015.datum698.root
  root1 := Elkies28.K28Z015.datum699.root
  root2 := Elkies28.K28Z015.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63115, by decide⟩ ⟨63116, by decide⟩ ⟨63117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144167) = [(63115, 2), (63116, 2), (63117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum698 (mem315 Elkies28.K28Z015.datum698 hm0) ⟨63115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum699 (mem315 Elkies28.K28Z015.datum699 hm1) ⟨63116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum700 (mem315 Elkies28.K28Z015.datum700 hm2) ⟨63117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144167

namespace Row144168
local instance : Fact (Nat.Prime 791159) := ⟨Elkies28.K28Z015.datum705.prime⟩
noncomputable def split : SplitData 791159 where
  t0 := Elkies28.K28Z015.datum705.translatedRoot
  t1 := Elkies28.K28Z015.datum706.translatedRoot
  t2 := Elkies28.K28Z015.datum707.translatedRoot
  exponent := Elkies28.K28Z015.datum705.exponent
  root0 := Elkies28.K28Z015.datum705.root
  root1 := Elkies28.K28Z015.datum706.root
  root2 := Elkies28.K28Z015.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63122, by decide⟩ ⟨63123, by decide⟩ ⟨63124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144168) = [(63122, 2), (63123, 2), (63124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum705 (mem315 Elkies28.K28Z015.datum705 hm0) ⟨63122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum706 (mem315 Elkies28.K28Z015.datum706 hm1) ⟨63123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum707 (mem315 Elkies28.K28Z015.datum707 hm2) ⟨63124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144168

namespace Row144169
local instance : Fact (Nat.Prime 791677) := ⟨Elkies28.K28Z015.datum727.prime⟩
noncomputable def split : SplitData 791677 where
  t0 := Elkies28.K28Z015.datum727.translatedRoot
  t1 := Elkies28.K28Z015.datum728.translatedRoot
  t2 := Elkies28.K28Z015.datum729.translatedRoot
  exponent := Elkies28.K28Z015.datum727.exponent
  root0 := Elkies28.K28Z015.datum727.root
  root1 := Elkies28.K28Z015.datum728.root
  root2 := Elkies28.K28Z015.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63144, by decide⟩ ⟨63145, by decide⟩ ⟨63146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144169) = [(63144, 2), (63145, 2), (63146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum727 (mem315 Elkies28.K28Z015.datum727 hm0) ⟨63144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum728 (mem315 Elkies28.K28Z015.datum728 hm1) ⟨63145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum729 (mem315 Elkies28.K28Z015.datum729 hm2) ⟨63146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144169

namespace Row144170
local instance : Fact (Nat.Prime 791789) := ⟨Elkies28.K28Z015.datum733.prime⟩
noncomputable def split : SplitData 791789 where
  t0 := Elkies28.K28Z015.datum733.translatedRoot
  t1 := Elkies28.K28Z015.datum734.translatedRoot
  t2 := Elkies28.K28Z015.datum735.translatedRoot
  exponent := Elkies28.K28Z015.datum733.exponent
  root0 := Elkies28.K28Z015.datum733.root
  root1 := Elkies28.K28Z015.datum734.root
  root2 := Elkies28.K28Z015.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63150, by decide⟩ ⟨63151, by decide⟩ ⟨63152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144170) = [(63150, 2), (63151, 2), (63152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum733 (mem315 Elkies28.K28Z015.datum733 hm0) ⟨63150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum734 (mem315 Elkies28.K28Z015.datum734 hm1) ⟨63151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum735 (mem315 Elkies28.K28Z015.datum735 hm2) ⟨63152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144170

namespace Row144171
local instance : Fact (Nat.Prime 791801) := ⟨Elkies28.K28Z015.datum736.prime⟩
noncomputable def split : SplitData 791801 where
  t0 := Elkies28.K28Z015.datum736.translatedRoot
  t1 := Elkies28.K28Z015.datum737.translatedRoot
  t2 := Elkies28.K28Z015.datum738.translatedRoot
  exponent := Elkies28.K28Z015.datum736.exponent
  root0 := Elkies28.K28Z015.datum736.root
  root1 := Elkies28.K28Z015.datum737.root
  root2 := Elkies28.K28Z015.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63153, by decide⟩ ⟨63154, by decide⟩ ⟨63155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144171) = [(63153, 2), (63154, 2), (63155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum736 (mem315 Elkies28.K28Z015.datum736 hm0) ⟨63153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum737 (mem315 Elkies28.K28Z015.datum737 hm1) ⟨63154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum738 (mem315 Elkies28.K28Z015.datum738 hm2) ⟨63155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144171

namespace Row144172
local instance : Fact (Nat.Prime 791803) := ⟨Elkies28.K28Z015.datum739.prime⟩
noncomputable def split : SplitData 791803 where
  t0 := Elkies28.K28Z015.datum739.translatedRoot
  t1 := Elkies28.K28Z015.datum740.translatedRoot
  t2 := Elkies28.K28Z015.datum741.translatedRoot
  exponent := Elkies28.K28Z015.datum739.exponent
  root0 := Elkies28.K28Z015.datum739.root
  root1 := Elkies28.K28Z015.datum740.root
  root2 := Elkies28.K28Z015.datum741.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63156, by decide⟩ ⟨63157, by decide⟩ ⟨63158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144172) = [(63156, 2), (63157, 2), (63158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum739 (mem315 Elkies28.K28Z015.datum739 hm0) ⟨63156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum740 (mem315 Elkies28.K28Z015.datum740 hm1) ⟨63157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum741 (mem315 Elkies28.K28Z015.datum741 hm2) ⟨63158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144172

namespace Row144173
local instance : Fact (Nat.Prime 791899) := ⟨Elkies28.K28Z015.datum746.prime⟩
noncomputable def split : SplitData 791899 where
  t0 := Elkies28.K28Z015.datum746.translatedRoot
  t1 := Elkies28.K28Z015.datum747.translatedRoot
  t2 := Elkies28.K28Z015.datum748.translatedRoot
  exponent := Elkies28.K28Z015.datum746.exponent
  root0 := Elkies28.K28Z015.datum746.root
  root1 := Elkies28.K28Z015.datum747.root
  root2 := Elkies28.K28Z015.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63163, by decide⟩ ⟨63164, by decide⟩ ⟨63165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144173) = [(63163, 2), (63164, 2), (63165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum746 (mem315 Elkies28.K28Z015.datum746 hm0) ⟨63163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum747 (mem315 Elkies28.K28Z015.datum747 hm1) ⟨63164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum748 (mem315 Elkies28.K28Z015.datum748 hm2) ⟨63165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144173

namespace Row144174
local instance : Fact (Nat.Prime 792061) := ⟨Elkies28.K28Z015.datum759.prime⟩
noncomputable def split : SplitData 792061 where
  t0 := Elkies28.K28Z015.datum759.translatedRoot
  t1 := Elkies28.K28Z015.datum760.translatedRoot
  t2 := Elkies28.K28Z015.datum761.translatedRoot
  exponent := Elkies28.K28Z015.datum759.exponent
  root0 := Elkies28.K28Z015.datum759.root
  root1 := Elkies28.K28Z015.datum760.root
  root2 := Elkies28.K28Z015.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63176, by decide⟩ ⟨63177, by decide⟩ ⟨63178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144174) = [(63176, 2), (63177, 2), (63178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum759 (mem315 Elkies28.K28Z015.datum759 hm0) ⟨63176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum760 (mem315 Elkies28.K28Z015.datum760 hm1) ⟨63177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum761 (mem315 Elkies28.K28Z015.datum761 hm2) ⟨63178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144174

namespace Row144175
local instance : Fact (Nat.Prime 792073) := ⟨Elkies28.K28Z015.datum763.prime⟩
noncomputable def split : SplitData 792073 where
  t0 := Elkies28.K28Z015.datum763.translatedRoot
  t1 := Elkies28.K28Z015.datum764.translatedRoot
  t2 := Elkies28.K28Z015.datum765.translatedRoot
  exponent := Elkies28.K28Z015.datum763.exponent
  root0 := Elkies28.K28Z015.datum763.root
  root1 := Elkies28.K28Z015.datum764.root
  root2 := Elkies28.K28Z015.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63180, by decide⟩ ⟨63181, by decide⟩ ⟨63182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144175) = [(63180, 2), (63181, 2), (63182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum763 (mem315 Elkies28.K28Z015.datum763 hm0) ⟨63180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum764 (mem315 Elkies28.K28Z015.datum764 hm1) ⟨63181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum765 (mem315 Elkies28.K28Z015.datum765 hm2) ⟨63182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144175

namespace Row144176
local instance : Fact (Nat.Prime 792131) := ⟨Elkies28.K28Z015.datum767.prime⟩
noncomputable def split : SplitData 792131 where
  t0 := Elkies28.K28Z015.datum767.translatedRoot
  t1 := Elkies28.K28Z015.datum768.translatedRoot
  t2 := Elkies28.K28Z015.datum769.translatedRoot
  exponent := Elkies28.K28Z015.datum767.exponent
  root0 := Elkies28.K28Z015.datum767.root
  root1 := Elkies28.K28Z015.datum768.root
  root2 := Elkies28.K28Z015.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63184, by decide⟩ ⟨63185, by decide⟩ ⟨63186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144176) = [(63184, 2), (63185, 2), (63186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum767 (mem315 Elkies28.K28Z015.datum767 hm0) ⟨63184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum768 (mem315 Elkies28.K28Z015.datum768 hm1) ⟨63185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum769 (mem315 Elkies28.K28Z015.datum769 hm2) ⟨63186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144176

namespace Row144177
local instance : Fact (Nat.Prime 792179) := ⟨Elkies28.K28Z015.datum772.prime⟩
noncomputable def split : SplitData 792179 where
  t0 := Elkies28.K28Z015.datum772.translatedRoot
  t1 := Elkies28.K28Z015.datum773.translatedRoot
  t2 := Elkies28.K28Z015.datum774.translatedRoot
  exponent := Elkies28.K28Z015.datum772.exponent
  root0 := Elkies28.K28Z015.datum772.root
  root1 := Elkies28.K28Z015.datum773.root
  root2 := Elkies28.K28Z015.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63189, by decide⟩ ⟨63190, by decide⟩ ⟨63191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144177) = [(63189, 2), (63190, 2), (63191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum772 (mem315 Elkies28.K28Z015.datum772 hm0) ⟨63189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum773 (mem315 Elkies28.K28Z015.datum773 hm1) ⟨63190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum774 (mem315 Elkies28.K28Z015.datum774 hm2) ⟨63191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144177

namespace Row144178
local instance : Fact (Nat.Prime 792229) := ⟨Elkies28.K28Z015.datum777.prime⟩
noncomputable def split : SplitData 792229 where
  t0 := Elkies28.K28Z015.datum777.translatedRoot
  t1 := Elkies28.K28Z015.datum778.translatedRoot
  t2 := Elkies28.K28Z015.datum779.translatedRoot
  exponent := Elkies28.K28Z015.datum777.exponent
  root0 := Elkies28.K28Z015.datum777.root
  root1 := Elkies28.K28Z015.datum778.root
  root2 := Elkies28.K28Z015.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63194, by decide⟩ ⟨63195, by decide⟩ ⟨63196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144178) = [(63194, 2), (63195, 2), (63196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum777 (mem315 Elkies28.K28Z015.datum777 hm0) ⟨63194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum778 (mem315 Elkies28.K28Z015.datum778 hm1) ⟨63195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum779 (mem315 Elkies28.K28Z015.datum779 hm2) ⟨63196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144178

namespace Row144179
local instance : Fact (Nat.Prime 792257) := ⟨Elkies28.K28Z015.datum780.prime⟩
noncomputable def split : SplitData 792257 where
  t0 := Elkies28.K28Z015.datum780.translatedRoot
  t1 := Elkies28.K28Z015.datum781.translatedRoot
  t2 := Elkies28.K28Z015.datum782.translatedRoot
  exponent := Elkies28.K28Z015.datum780.exponent
  root0 := Elkies28.K28Z015.datum780.root
  root1 := Elkies28.K28Z015.datum781.root
  root2 := Elkies28.K28Z015.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63197, by decide⟩ ⟨63198, by decide⟩ ⟨63199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144179) = [(63197, 2), (63198, 2), (63199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum780 (mem315 Elkies28.K28Z015.datum780 hm0) ⟨63197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum781 (mem315 Elkies28.K28Z015.datum781 hm1) ⟨63198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum782 (mem315 Elkies28.K28Z015.datum782 hm2) ⟨63199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144179

namespace Row144180
local instance : Fact (Nat.Prime 792299) := ⟨Elkies28.K28Z015.datum786.prime⟩
noncomputable def split : SplitData 792299 where
  t0 := Elkies28.K28Z015.datum786.translatedRoot
  t1 := Elkies28.K28Z015.datum787.translatedRoot
  t2 := Elkies28.K28Z015.datum788.translatedRoot
  exponent := Elkies28.K28Z015.datum786.exponent
  root0 := Elkies28.K28Z015.datum786.root
  root1 := Elkies28.K28Z015.datum787.root
  root2 := Elkies28.K28Z015.datum788.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63203, by decide⟩ ⟨63204, by decide⟩ ⟨63205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144180) = [(63203, 2), (63204, 2), (63205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum786 (mem316 Elkies28.K28Z015.datum786 hm0) ⟨63203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum787 (mem316 Elkies28.K28Z015.datum787 hm1) ⟨63204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum788 (mem316 Elkies28.K28Z015.datum788 hm2) ⟨63205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144180

namespace Row144181
local instance : Fact (Nat.Prime 792301) := ⟨Elkies28.K28Z015.datum789.prime⟩
noncomputable def split : SplitData 792301 where
  t0 := Elkies28.K28Z015.datum789.translatedRoot
  t1 := Elkies28.K28Z015.datum790.translatedRoot
  t2 := Elkies28.K28Z015.datum791.translatedRoot
  exponent := Elkies28.K28Z015.datum789.exponent
  root0 := Elkies28.K28Z015.datum789.root
  root1 := Elkies28.K28Z015.datum790.root
  root2 := Elkies28.K28Z015.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63206, by decide⟩ ⟨63207, by decide⟩ ⟨63208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144181) = [(63206, 2), (63207, 2), (63208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum789 (mem316 Elkies28.K28Z015.datum789 hm0) ⟨63206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum790 (mem316 Elkies28.K28Z015.datum790 hm1) ⟨63207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum791 (mem316 Elkies28.K28Z015.datum791 hm2) ⟨63208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144181

namespace Row144182
local instance : Fact (Nat.Prime 792317) := ⟨Elkies28.K28Z015.datum793.prime⟩
noncomputable def split : SplitData 792317 where
  t0 := Elkies28.K28Z015.datum793.translatedRoot
  t1 := Elkies28.K28Z015.datum794.translatedRoot
  t2 := Elkies28.K28Z015.datum795.translatedRoot
  exponent := Elkies28.K28Z015.datum793.exponent
  root0 := Elkies28.K28Z015.datum793.root
  root1 := Elkies28.K28Z015.datum794.root
  root2 := Elkies28.K28Z015.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63210, by decide⟩ ⟨63211, by decide⟩ ⟨63212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144182) = [(63210, 2), (63211, 2), (63212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum793 (mem316 Elkies28.K28Z015.datum793 hm0) ⟨63210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum794 (mem316 Elkies28.K28Z015.datum794 hm1) ⟨63211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum795 (mem316 Elkies28.K28Z015.datum795 hm2) ⟨63212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144182

namespace Row144183
local instance : Fact (Nat.Prime 792461) := ⟨Elkies28.K28Z015.datum798.prime⟩
noncomputable def split : SplitData 792461 where
  t0 := Elkies28.K28Z015.datum798.translatedRoot
  t1 := Elkies28.K28Z015.datum799.translatedRoot
  t2 := Elkies28.K28Z015.datum800.translatedRoot
  exponent := Elkies28.K28Z015.datum798.exponent
  root0 := Elkies28.K28Z015.datum798.root
  root1 := Elkies28.K28Z015.datum799.root
  root2 := Elkies28.K28Z015.datum800.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63215, by decide⟩ ⟨63216, by decide⟩ ⟨63217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144183) = [(63215, 2), (63216, 2), (63217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum798 (mem316 Elkies28.K28Z015.datum798 hm0) ⟨63215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum799 (mem316 Elkies28.K28Z015.datum799 hm1) ⟨63216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum800 (mem316 Elkies28.K28Z015.datum800 hm2) ⟨63217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144183

namespace Row144184
local instance : Fact (Nat.Prime 792487) := ⟨Elkies28.K28Z015.datum803.prime⟩
noncomputable def split : SplitData 792487 where
  t0 := Elkies28.K28Z015.datum803.translatedRoot
  t1 := Elkies28.K28Z015.datum804.translatedRoot
  t2 := Elkies28.K28Z015.datum805.translatedRoot
  exponent := Elkies28.K28Z015.datum803.exponent
  root0 := Elkies28.K28Z015.datum803.root
  root1 := Elkies28.K28Z015.datum804.root
  root2 := Elkies28.K28Z015.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63220, by decide⟩ ⟨63221, by decide⟩ ⟨63222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144184) = [(63220, 2), (63221, 2), (63222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum803 (mem316 Elkies28.K28Z015.datum803 hm0) ⟨63220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum804 (mem316 Elkies28.K28Z015.datum804 hm1) ⟨63221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum805 (mem316 Elkies28.K28Z015.datum805 hm2) ⟨63222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144184

namespace Row144185
local instance : Fact (Nat.Prime 792521) := ⟨Elkies28.K28Z015.datum806.prime⟩
noncomputable def split : SplitData 792521 where
  t0 := Elkies28.K28Z015.datum806.translatedRoot
  t1 := Elkies28.K28Z015.datum807.translatedRoot
  t2 := Elkies28.K28Z015.datum808.translatedRoot
  exponent := Elkies28.K28Z015.datum806.exponent
  root0 := Elkies28.K28Z015.datum806.root
  root1 := Elkies28.K28Z015.datum807.root
  root2 := Elkies28.K28Z015.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63223, by decide⟩ ⟨63224, by decide⟩ ⟨63225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144185) = [(63223, 2), (63224, 2), (63225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum806 (mem316 Elkies28.K28Z015.datum806 hm0) ⟨63223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum807 (mem316 Elkies28.K28Z015.datum807 hm1) ⟨63224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum808 (mem316 Elkies28.K28Z015.datum808 hm2) ⟨63225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144185

namespace Row144186
local instance : Fact (Nat.Prime 792563) := ⟨Elkies28.K28Z015.datum812.prime⟩
noncomputable def split : SplitData 792563 where
  t0 := Elkies28.K28Z015.datum812.translatedRoot
  t1 := Elkies28.K28Z015.datum813.translatedRoot
  t2 := Elkies28.K28Z015.datum814.translatedRoot
  exponent := Elkies28.K28Z015.datum812.exponent
  root0 := Elkies28.K28Z015.datum812.root
  root1 := Elkies28.K28Z015.datum813.root
  root2 := Elkies28.K28Z015.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63229, by decide⟩ ⟨63230, by decide⟩ ⟨63231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144186) = [(63229, 2), (63230, 2), (63231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum812 (mem316 Elkies28.K28Z015.datum812 hm0) ⟨63229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum813 (mem316 Elkies28.K28Z015.datum813 hm1) ⟨63230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum814 (mem316 Elkies28.K28Z015.datum814 hm2) ⟨63231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144186

namespace Row144187
local instance : Fact (Nat.Prime 792601) := ⟨Elkies28.K28Z015.datum816.prime⟩
noncomputable def split : SplitData 792601 where
  t0 := Elkies28.K28Z015.datum816.translatedRoot
  t1 := Elkies28.K28Z015.datum817.translatedRoot
  t2 := Elkies28.K28Z015.datum818.translatedRoot
  exponent := Elkies28.K28Z015.datum816.exponent
  root0 := Elkies28.K28Z015.datum816.root
  root1 := Elkies28.K28Z015.datum817.root
  root2 := Elkies28.K28Z015.datum818.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63233, by decide⟩ ⟨63234, by decide⟩ ⟨63235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144187) = [(63233, 2), (63234, 2), (63235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum816 (mem316 Elkies28.K28Z015.datum816 hm0) ⟨63233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum817 (mem316 Elkies28.K28Z015.datum817 hm1) ⟨63234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum818 (mem316 Elkies28.K28Z015.datum818 hm2) ⟨63235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144187

namespace Row144188
local instance : Fact (Nat.Prime 792679) := ⟨Elkies28.K28Z015.datum820.prime⟩
noncomputable def split : SplitData 792679 where
  t0 := Elkies28.K28Z015.datum820.translatedRoot
  t1 := Elkies28.K28Z015.datum821.translatedRoot
  t2 := Elkies28.K28Z015.datum822.translatedRoot
  exponent := Elkies28.K28Z015.datum820.exponent
  root0 := Elkies28.K28Z015.datum820.root
  root1 := Elkies28.K28Z015.datum821.root
  root2 := Elkies28.K28Z015.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63237, by decide⟩ ⟨63238, by decide⟩ ⟨63239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144188) = [(63237, 2), (63238, 2), (63239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum820 (mem316 Elkies28.K28Z015.datum820 hm0) ⟨63237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum821 (mem316 Elkies28.K28Z015.datum821 hm1) ⟨63238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum822 (mem316 Elkies28.K28Z015.datum822 hm2) ⟨63239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144188

namespace Row144189
local instance : Fact (Nat.Prime 792983) := ⟨Elkies28.K28Z015.datum832.prime⟩
noncomputable def split : SplitData 792983 where
  t0 := Elkies28.K28Z015.datum832.translatedRoot
  t1 := Elkies28.K28Z015.datum833.translatedRoot
  t2 := Elkies28.K28Z015.datum834.translatedRoot
  exponent := Elkies28.K28Z015.datum832.exponent
  root0 := Elkies28.K28Z015.datum832.root
  root1 := Elkies28.K28Z015.datum833.root
  root2 := Elkies28.K28Z015.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63249, by decide⟩ ⟨63250, by decide⟩ ⟨63251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144189) = [(63249, 2), (63250, 2), (63251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum832 (mem316 Elkies28.K28Z015.datum832 hm0) ⟨63249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum833 (mem316 Elkies28.K28Z015.datum833 hm1) ⟨63250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum834 (mem316 Elkies28.K28Z015.datum834 hm2) ⟨63251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144189

namespace Row144190
local instance : Fact (Nat.Prime 793099) := ⟨Elkies28.K28Z015.datum838.prime⟩
noncomputable def split : SplitData 793099 where
  t0 := Elkies28.K28Z015.datum838.translatedRoot
  t1 := Elkies28.K28Z015.datum839.translatedRoot
  t2 := Elkies28.K28Z015.datum840.translatedRoot
  exponent := Elkies28.K28Z015.datum838.exponent
  root0 := Elkies28.K28Z015.datum838.root
  root1 := Elkies28.K28Z015.datum839.root
  root2 := Elkies28.K28Z015.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63255, by decide⟩ ⟨63256, by decide⟩ ⟨63257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144190) = [(63255, 2), (63256, 2), (63257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum838 (mem316 Elkies28.K28Z015.datum838 hm0) ⟨63255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum839 (mem316 Elkies28.K28Z015.datum839 hm1) ⟨63256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum840 (mem316 Elkies28.K28Z015.datum840 hm2) ⟨63257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144190

namespace Row144191
local instance : Fact (Nat.Prime 793129) := ⟨Elkies28.K28Z015.datum843.prime⟩
noncomputable def split : SplitData 793129 where
  t0 := Elkies28.K28Z015.datum843.translatedRoot
  t1 := Elkies28.K28Z015.datum844.translatedRoot
  t2 := Elkies28.K28Z015.datum845.translatedRoot
  exponent := Elkies28.K28Z015.datum843.exponent
  root0 := Elkies28.K28Z015.datum843.root
  root1 := Elkies28.K28Z015.datum844.root
  root2 := Elkies28.K28Z015.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63260, by decide⟩ ⟨63261, by decide⟩ ⟨63262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144191) = [(63260, 2), (63261, 2), (63262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum843 (mem316 Elkies28.K28Z015.datum843 hm0) ⟨63260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum844 (mem316 Elkies28.K28Z015.datum844 hm1) ⟨63261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum845 (mem316 Elkies28.K28Z015.datum845 hm2) ⟨63262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144191

namespace Row144192
local instance : Fact (Nat.Prime 793399) := ⟨Elkies28.K28Z015.datum854.prime⟩
noncomputable def split : SplitData 793399 where
  t0 := Elkies28.K28Z015.datum854.translatedRoot
  t1 := Elkies28.K28Z015.datum855.translatedRoot
  t2 := Elkies28.K28Z015.datum856.translatedRoot
  exponent := Elkies28.K28Z015.datum854.exponent
  root0 := Elkies28.K28Z015.datum854.root
  root1 := Elkies28.K28Z015.datum855.root
  root2 := Elkies28.K28Z015.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63271, by decide⟩ ⟨63272, by decide⟩ ⟨63273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144192) = [(63271, 2), (63272, 2), (63273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum854 (mem316 Elkies28.K28Z015.datum854 hm0) ⟨63271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum855 (mem316 Elkies28.K28Z015.datum855 hm1) ⟨63272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum856 (mem316 Elkies28.K28Z015.datum856 hm2) ⟨63273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144192

namespace Row144193
local instance : Fact (Nat.Prime 793487) := ⟨Elkies28.K28Z015.datum859.prime⟩
noncomputable def split : SplitData 793487 where
  t0 := Elkies28.K28Z015.datum859.translatedRoot
  t1 := Elkies28.K28Z015.datum860.translatedRoot
  t2 := Elkies28.K28Z015.datum861.translatedRoot
  exponent := Elkies28.K28Z015.datum859.exponent
  root0 := Elkies28.K28Z015.datum859.root
  root1 := Elkies28.K28Z015.datum860.root
  root2 := Elkies28.K28Z015.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63276, by decide⟩ ⟨63277, by decide⟩ ⟨63278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144193) = [(63276, 2), (63277, 2), (63278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum859 (mem316 Elkies28.K28Z015.datum859 hm0) ⟨63276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum860 (mem316 Elkies28.K28Z015.datum860 hm1) ⟨63277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum861 (mem316 Elkies28.K28Z015.datum861 hm2) ⟨63278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144193

namespace Row144194
local instance : Fact (Nat.Prime 793699) := ⟨Elkies28.K28Z015.datum875.prime⟩
noncomputable def split : SplitData 793699 where
  t0 := Elkies28.K28Z015.datum875.translatedRoot
  t1 := Elkies28.K28Z015.datum876.translatedRoot
  t2 := Elkies28.K28Z015.datum877.translatedRoot
  exponent := Elkies28.K28Z015.datum875.exponent
  root0 := Elkies28.K28Z015.datum875.root
  root1 := Elkies28.K28Z015.datum876.root
  root2 := Elkies28.K28Z015.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63292, by decide⟩ ⟨63293, by decide⟩ ⟨63294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144194) = [(63292, 2), (63293, 2), (63294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum875 (mem316 Elkies28.K28Z015.datum875 hm0) ⟨63292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum876 (mem316 Elkies28.K28Z015.datum876 hm1) ⟨63293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum877 (mem316 Elkies28.K28Z015.datum877 hm2) ⟨63294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144194

namespace Row144195
local instance : Fact (Nat.Prime 793711) := ⟨Elkies28.K28Z015.datum878.prime⟩
noncomputable def split : SplitData 793711 where
  t0 := Elkies28.K28Z015.datum878.translatedRoot
  t1 := Elkies28.K28Z015.datum879.translatedRoot
  t2 := Elkies28.K28Z015.datum880.translatedRoot
  exponent := Elkies28.K28Z015.datum878.exponent
  root0 := Elkies28.K28Z015.datum878.root
  root1 := Elkies28.K28Z015.datum879.root
  root2 := Elkies28.K28Z015.datum880.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63295, by decide⟩ ⟨63296, by decide⟩ ⟨63297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144195) = [(63295, 2), (63296, 2), (63297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum878 (mem316 Elkies28.K28Z015.datum878 hm0) ⟨63295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum879 (mem316 Elkies28.K28Z015.datum879 hm1) ⟨63296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum880 (mem316 Elkies28.K28Z015.datum880 hm2) ⟨63297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144195

namespace Row144196
local instance : Fact (Nat.Prime 793739) := ⟨Elkies28.K28Z015.datum884.prime⟩
noncomputable def split : SplitData 793739 where
  t0 := Elkies28.K28Z015.datum884.translatedRoot
  t1 := Elkies28.K28Z015.datum885.translatedRoot
  t2 := Elkies28.K28Z015.datum886.translatedRoot
  exponent := Elkies28.K28Z015.datum884.exponent
  root0 := Elkies28.K28Z015.datum884.root
  root1 := Elkies28.K28Z015.datum885.root
  root2 := Elkies28.K28Z015.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63301, by decide⟩ ⟨63302, by decide⟩ ⟨63303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144196) = [(63301, 2), (63302, 2), (63303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum884 (mem316 Elkies28.K28Z015.datum884 hm0) ⟨63301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum885 (mem316 Elkies28.K28Z015.datum885 hm1) ⟨63302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum886 (mem316 Elkies28.K28Z015.datum886 hm2) ⟨63303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144196

namespace Row144197
local instance : Fact (Nat.Prime 793769) := ⟨Elkies28.K28Z015.datum887.prime⟩
noncomputable def split : SplitData 793769 where
  t0 := Elkies28.K28Z015.datum887.translatedRoot
  t1 := Elkies28.K28Z015.datum888.translatedRoot
  t2 := Elkies28.K28Z015.datum889.translatedRoot
  exponent := Elkies28.K28Z015.datum887.exponent
  root0 := Elkies28.K28Z015.datum887.root
  root1 := Elkies28.K28Z015.datum888.root
  root2 := Elkies28.K28Z015.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63304, by decide⟩ ⟨63305, by decide⟩ ⟨63306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144197) = [(63304, 2), (63305, 2), (63306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum887 (mem316 Elkies28.K28Z015.datum887 hm0) ⟨63304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum888 (mem316 Elkies28.K28Z015.datum888 hm1) ⟨63305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum889 (mem316 Elkies28.K28Z015.datum889 hm2) ⟨63306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144197

namespace Row144198
local instance : Fact (Nat.Prime 793787) := ⟨Elkies28.K28Z015.datum890.prime⟩
noncomputable def split : SplitData 793787 where
  t0 := Elkies28.K28Z015.datum890.translatedRoot
  t1 := Elkies28.K28Z015.datum891.translatedRoot
  t2 := Elkies28.K28Z015.datum892.translatedRoot
  exponent := Elkies28.K28Z015.datum890.exponent
  root0 := Elkies28.K28Z015.datum890.root
  root1 := Elkies28.K28Z015.datum891.root
  root2 := Elkies28.K28Z015.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63307, by decide⟩ ⟨63308, by decide⟩ ⟨63309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144198) = [(63307, 2), (63308, 2), (63309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum890 (mem316 Elkies28.K28Z015.datum890 hm0) ⟨63307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum891 (mem316 Elkies28.K28Z015.datum891 hm1) ⟨63308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum892 (mem316 Elkies28.K28Z015.datum892 hm2) ⟨63309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144198

namespace Row144199
local instance : Fact (Nat.Prime 793979) := ⟨Elkies28.K28Z015.datum901.prime⟩
noncomputable def split : SplitData 793979 where
  t0 := Elkies28.K28Z015.datum901.translatedRoot
  t1 := Elkies28.K28Z015.datum902.translatedRoot
  t2 := Elkies28.K28Z015.datum903.translatedRoot
  exponent := Elkies28.K28Z015.datum901.exponent
  root0 := Elkies28.K28Z015.datum901.root
  root1 := Elkies28.K28Z015.datum902.root
  root2 := Elkies28.K28Z015.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63318, by decide⟩ ⟨63319, by decide⟩ ⟨63320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144199) = [(63318, 2), (63319, 2), (63320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum901 (mem316 Elkies28.K28Z015.datum901 hm0) ⟨63318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum902 (mem316 Elkies28.K28Z015.datum902 hm1) ⟨63319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum903 (mem316 Elkies28.K28Z015.datum903 hm2) ⟨63320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144199

namespace Row144200
local instance : Fact (Nat.Prime 794063) := ⟨Elkies28.K28Z015.datum908.prime⟩
noncomputable def split : SplitData 794063 where
  t0 := Elkies28.K28Z015.datum908.translatedRoot
  t1 := Elkies28.K28Z015.datum909.translatedRoot
  t2 := Elkies28.K28Z015.datum910.translatedRoot
  exponent := Elkies28.K28Z015.datum908.exponent
  root0 := Elkies28.K28Z015.datum908.root
  root1 := Elkies28.K28Z015.datum909.root
  root2 := Elkies28.K28Z015.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63325, by decide⟩ ⟨63326, by decide⟩ ⟨63327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144200) = [(63325, 2), (63326, 2), (63327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum908 (mem316 Elkies28.K28Z015.datum908 hm0) ⟨63325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum909 (mem316 Elkies28.K28Z015.datum909 hm1) ⟨63326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum910 (mem316 Elkies28.K28Z015.datum910 hm2) ⟨63327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144200

namespace Row144201
local instance : Fact (Nat.Prime 794089) := ⟨Elkies28.K28Z015.datum913.prime⟩
noncomputable def split : SplitData 794089 where
  t0 := Elkies28.K28Z015.datum913.translatedRoot
  t1 := Elkies28.K28Z015.datum914.translatedRoot
  t2 := Elkies28.K28Z015.datum915.translatedRoot
  exponent := Elkies28.K28Z015.datum913.exponent
  root0 := Elkies28.K28Z015.datum913.root
  root1 := Elkies28.K28Z015.datum914.root
  root2 := Elkies28.K28Z015.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63330, by decide⟩ ⟨63331, by decide⟩ ⟨63332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144201) = [(63330, 2), (63331, 2), (63332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum913 (mem316 Elkies28.K28Z015.datum913 hm0) ⟨63330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum914 (mem316 Elkies28.K28Z015.datum914 hm1) ⟨63331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum915 (mem316 Elkies28.K28Z015.datum915 hm2) ⟨63332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144201

namespace Row144202
local instance : Fact (Nat.Prime 794153) := ⟨Elkies28.K28Z015.datum921.prime⟩
noncomputable def split : SplitData 794153 where
  t0 := Elkies28.K28Z015.datum921.translatedRoot
  t1 := Elkies28.K28Z015.datum922.translatedRoot
  t2 := Elkies28.K28Z015.datum923.translatedRoot
  exponent := Elkies28.K28Z015.datum921.exponent
  root0 := Elkies28.K28Z015.datum921.root
  root1 := Elkies28.K28Z015.datum922.root
  root2 := Elkies28.K28Z015.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63338, by decide⟩ ⟨63339, by decide⟩ ⟨63340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144202) = [(63338, 2), (63339, 2), (63340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum921 (mem316 Elkies28.K28Z015.datum921 hm0) ⟨63338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum922 (mem316 Elkies28.K28Z015.datum922 hm1) ⟨63339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum923 (mem316 Elkies28.K28Z015.datum923 hm2) ⟨63340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144202

namespace Row144203
local instance : Fact (Nat.Prime 794173) := ⟨Elkies28.K28Z015.datum925.prime⟩
noncomputable def split : SplitData 794173 where
  t0 := Elkies28.K28Z015.datum925.translatedRoot
  t1 := Elkies28.K28Z015.datum926.translatedRoot
  t2 := Elkies28.K28Z015.datum927.translatedRoot
  exponent := Elkies28.K28Z015.datum925.exponent
  root0 := Elkies28.K28Z015.datum925.root
  root1 := Elkies28.K28Z015.datum926.root
  root2 := Elkies28.K28Z015.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63342, by decide⟩ ⟨63343, by decide⟩ ⟨63344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144203) = [(63342, 2), (63343, 2), (63344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum925 (mem316 Elkies28.K28Z015.datum925 hm0) ⟨63342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum926 (mem316 Elkies28.K28Z015.datum926 hm1) ⟨63343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum927 (mem316 Elkies28.K28Z015.datum927 hm2) ⟨63344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144203

namespace Row144204
local instance : Fact (Nat.Prime 794179) := ⟨Elkies28.K28Z015.datum928.prime⟩
noncomputable def split : SplitData 794179 where
  t0 := Elkies28.K28Z015.datum928.translatedRoot
  t1 := Elkies28.K28Z015.datum929.translatedRoot
  t2 := Elkies28.K28Z015.datum930.translatedRoot
  exponent := Elkies28.K28Z015.datum928.exponent
  root0 := Elkies28.K28Z015.datum928.root
  root1 := Elkies28.K28Z015.datum929.root
  root2 := Elkies28.K28Z015.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63345, by decide⟩ ⟨63346, by decide⟩ ⟨63347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144204) = [(63345, 2), (63346, 2), (63347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum928 (mem316 Elkies28.K28Z015.datum928 hm0) ⟨63345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum929 (mem316 Elkies28.K28Z015.datum929 hm1) ⟨63346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum930 (mem316 Elkies28.K28Z015.datum930 hm2) ⟨63347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144204

namespace Row144205
local instance : Fact (Nat.Prime 794203) := ⟨Elkies28.K28Z015.datum933.prime⟩
noncomputable def split : SplitData 794203 where
  t0 := Elkies28.K28Z015.datum933.translatedRoot
  t1 := Elkies28.K28Z015.datum934.translatedRoot
  t2 := Elkies28.K28Z015.datum935.translatedRoot
  exponent := Elkies28.K28Z015.datum933.exponent
  root0 := Elkies28.K28Z015.datum933.root
  root1 := Elkies28.K28Z015.datum934.root
  root2 := Elkies28.K28Z015.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63350, by decide⟩ ⟨63351, by decide⟩ ⟨63352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144205) = [(63350, 2), (63351, 2), (63352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum933 (mem316 Elkies28.K28Z015.datum933 hm0) ⟨63350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum934 (mem316 Elkies28.K28Z015.datum934 hm1) ⟨63351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum935 (mem316 Elkies28.K28Z015.datum935 hm2) ⟨63352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144205

namespace Row144206
local instance : Fact (Nat.Prime 794239) := ⟨Elkies28.K28Z015.datum937.prime⟩
noncomputable def split : SplitData 794239 where
  t0 := Elkies28.K28Z015.datum937.translatedRoot
  t1 := Elkies28.K28Z015.datum938.translatedRoot
  t2 := Elkies28.K28Z015.datum939.translatedRoot
  exponent := Elkies28.K28Z015.datum937.exponent
  root0 := Elkies28.K28Z015.datum937.root
  root1 := Elkies28.K28Z015.datum938.root
  root2 := Elkies28.K28Z015.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63354, by decide⟩ ⟨63355, by decide⟩ ⟨63356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144206) = [(63354, 2), (63355, 2), (63356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum937 (mem316 Elkies28.K28Z015.datum937 hm0) ⟨63354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum938 (mem316 Elkies28.K28Z015.datum938 hm1) ⟨63355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum939 (mem316 Elkies28.K28Z015.datum939 hm2) ⟨63356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144206

namespace Row144207
local instance : Fact (Nat.Prime 794249) := ⟨Elkies28.K28Z015.datum940.prime⟩
noncomputable def split : SplitData 794249 where
  t0 := Elkies28.K28Z015.datum940.translatedRoot
  t1 := Elkies28.K28Z015.datum941.translatedRoot
  t2 := Elkies28.K28Z015.datum942.translatedRoot
  exponent := Elkies28.K28Z015.datum940.exponent
  root0 := Elkies28.K28Z015.datum940.root
  root1 := Elkies28.K28Z015.datum941.root
  root2 := Elkies28.K28Z015.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63357, by decide⟩ ⟨63358, by decide⟩ ⟨63359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144207) = [(63357, 2), (63358, 2), (63359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum940 (mem316 Elkies28.K28Z015.datum940 hm0) ⟨63357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum941 (mem316 Elkies28.K28Z015.datum941 hm1) ⟨63358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum942 (mem316 Elkies28.K28Z015.datum942 hm2) ⟨63359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144207

namespace Row144208
local instance : Fact (Nat.Prime 794327) := ⟨Elkies28.K28Z015.datum943.prime⟩
noncomputable def split : SplitData 794327 where
  t0 := Elkies28.K28Z015.datum943.translatedRoot
  t1 := Elkies28.K28Z015.datum944.translatedRoot
  t2 := Elkies28.K28Z015.datum945.translatedRoot
  exponent := Elkies28.K28Z015.datum943.exponent
  root0 := Elkies28.K28Z015.datum943.root
  root1 := Elkies28.K28Z015.datum944.root
  root2 := Elkies28.K28Z015.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63360, by decide⟩ ⟨63361, by decide⟩ ⟨63362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144208) = [(63360, 2), (63361, 2), (63362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum943 (mem316 Elkies28.K28Z015.datum943 hm0) ⟨63360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum944 (mem316 Elkies28.K28Z015.datum944 hm1) ⟨63361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum945 (mem316 Elkies28.K28Z015.datum945 hm2) ⟨63362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144208

namespace Row144209
local instance : Fact (Nat.Prime 794407) := ⟨Elkies28.K28Z015.datum950.prime⟩
noncomputable def split : SplitData 794407 where
  t0 := Elkies28.K28Z015.datum950.translatedRoot
  t1 := Elkies28.K28Z015.datum951.translatedRoot
  t2 := Elkies28.K28Z015.datum952.translatedRoot
  exponent := Elkies28.K28Z015.datum950.exponent
  root0 := Elkies28.K28Z015.datum950.root
  root1 := Elkies28.K28Z015.datum951.root
  root2 := Elkies28.K28Z015.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63367, by decide⟩ ⟨63368, by decide⟩ ⟨63369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144209) = [(63367, 2), (63368, 2), (63369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum950 (mem316 Elkies28.K28Z015.datum950 hm0) ⟨63367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum951 (mem316 Elkies28.K28Z015.datum951 hm1) ⟨63368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum952 (mem316 Elkies28.K28Z015.datum952 hm2) ⟨63369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144209

namespace Row144210
local instance : Fact (Nat.Prime 794471) := ⟨Elkies28.K28Z015.datum955.prime⟩
noncomputable def split : SplitData 794471 where
  t0 := Elkies28.K28Z015.datum955.translatedRoot
  t1 := Elkies28.K28Z015.datum956.translatedRoot
  t2 := Elkies28.K28Z015.datum957.translatedRoot
  exponent := Elkies28.K28Z015.datum955.exponent
  root0 := Elkies28.K28Z015.datum955.root
  root1 := Elkies28.K28Z015.datum956.root
  root2 := Elkies28.K28Z015.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63372, by decide⟩ ⟨63373, by decide⟩ ⟨63374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144210) = [(63372, 2), (63373, 2), (63374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum955 (mem316 Elkies28.K28Z015.datum955 hm0) ⟨63372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum956 (mem316 Elkies28.K28Z015.datum956 hm1) ⟨63373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum957 (mem316 Elkies28.K28Z015.datum957 hm2) ⟨63374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144210

namespace Row144211
local instance : Fact (Nat.Prime 794477) := ⟨Elkies28.K28Z015.datum958.prime⟩
noncomputable def split : SplitData 794477 where
  t0 := Elkies28.K28Z015.datum958.translatedRoot
  t1 := Elkies28.K28Z015.datum959.translatedRoot
  t2 := Elkies28.K28Z015.datum960.translatedRoot
  exponent := Elkies28.K28Z015.datum958.exponent
  root0 := Elkies28.K28Z015.datum958.root
  root1 := Elkies28.K28Z015.datum959.root
  root2 := Elkies28.K28Z015.datum960.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63375, by decide⟩ ⟨63376, by decide⟩ ⟨63377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144211) = [(63375, 2), (63376, 2), (63377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum958 (mem316 Elkies28.K28Z015.datum958 hm0) ⟨63375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum959 (mem316 Elkies28.K28Z015.datum959 hm1) ⟨63376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum960 (mem316 Elkies28.K28Z015.datum960 hm2) ⟨63377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144211

namespace Row144212
local instance : Fact (Nat.Prime 794531) := ⟨Elkies28.K28Z015.datum964.prime⟩
noncomputable def split : SplitData 794531 where
  t0 := Elkies28.K28Z015.datum964.translatedRoot
  t1 := Elkies28.K28Z015.datum965.translatedRoot
  t2 := Elkies28.K28Z015.datum966.translatedRoot
  exponent := Elkies28.K28Z015.datum964.exponent
  root0 := Elkies28.K28Z015.datum964.root
  root1 := Elkies28.K28Z015.datum965.root
  root2 := Elkies28.K28Z015.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63381, by decide⟩ ⟨63382, by decide⟩ ⟨63383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144212) = [(63381, 2), (63382, 2), (63383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum964 (mem316 Elkies28.K28Z015.datum964 hm0) ⟨63381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum965 (mem316 Elkies28.K28Z015.datum965 hm1) ⟨63382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum966 (mem316 Elkies28.K28Z015.datum966 hm2) ⟨63383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144212

namespace Row144213
local instance : Fact (Nat.Prime 794551) := ⟨Elkies28.K28Z015.datum969.prime⟩
noncomputable def split : SplitData 794551 where
  t0 := Elkies28.K28Z015.datum969.translatedRoot
  t1 := Elkies28.K28Z015.datum970.translatedRoot
  t2 := Elkies28.K28Z015.datum971.translatedRoot
  exponent := Elkies28.K28Z015.datum969.exponent
  root0 := Elkies28.K28Z015.datum969.root
  root1 := Elkies28.K28Z015.datum970.root
  root2 := Elkies28.K28Z015.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63386, by decide⟩ ⟨63387, by decide⟩ ⟨63388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144213) = [(63386, 2), (63387, 2), (63388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum969 (mem316 Elkies28.K28Z015.datum969 hm0) ⟨63386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum970 (mem316 Elkies28.K28Z015.datum970 hm1) ⟨63387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum971 (mem316 Elkies28.K28Z015.datum971 hm2) ⟨63388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144213

namespace Row144214
local instance : Fact (Nat.Prime 794557) := ⟨Elkies28.K28Z015.datum972.prime⟩
noncomputable def split : SplitData 794557 where
  t0 := Elkies28.K28Z015.datum972.translatedRoot
  t1 := Elkies28.K28Z015.datum973.translatedRoot
  t2 := Elkies28.K28Z015.datum974.translatedRoot
  exponent := Elkies28.K28Z015.datum972.exponent
  root0 := Elkies28.K28Z015.datum972.root
  root1 := Elkies28.K28Z015.datum973.root
  root2 := Elkies28.K28Z015.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63389, by decide⟩ ⟨63390, by decide⟩ ⟨63391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144214) = [(63389, 2), (63390, 2), (63391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum972 (mem316 Elkies28.K28Z015.datum972 hm0) ⟨63389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum973 (mem316 Elkies28.K28Z015.datum973 hm1) ⟨63390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum974 (mem316 Elkies28.K28Z015.datum974 hm2) ⟨63391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144214

namespace Row144215
local instance : Fact (Nat.Prime 794593) := ⟨Elkies28.K28Z015.datum977.prime⟩
noncomputable def split : SplitData 794593 where
  t0 := Elkies28.K28Z015.datum977.translatedRoot
  t1 := Elkies28.K28Z015.datum978.translatedRoot
  t2 := Elkies28.K28Z015.datum979.translatedRoot
  exponent := Elkies28.K28Z015.datum977.exponent
  root0 := Elkies28.K28Z015.datum977.root
  root1 := Elkies28.K28Z015.datum978.root
  root2 := Elkies28.K28Z015.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63394, by decide⟩ ⟨63395, by decide⟩ ⟨63396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144215) = [(63394, 2), (63395, 2), (63396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ Elkies28.K28C316.rawData := by simp [Elkies28.K28C316.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum977 (mem316 Elkies28.K28Z015.datum977 hm0) ⟨63394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum978 (mem316 Elkies28.K28Z015.datum978 hm1) ⟨63395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum979 (mem316 Elkies28.K28Z015.datum979 hm2) ⟨63396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144215

namespace Row144216
local instance : Fact (Nat.Prime 794831) := ⟨Elkies28.K28Z015.datum988.prime⟩
noncomputable def split : SplitData 794831 where
  t0 := Elkies28.K28Z015.datum988.translatedRoot
  t1 := Elkies28.K28Z015.datum989.translatedRoot
  t2 := Elkies28.K28Z015.datum990.translatedRoot
  exponent := Elkies28.K28Z015.datum988.exponent
  root0 := Elkies28.K28Z015.datum988.root
  root1 := Elkies28.K28Z015.datum989.root
  root2 := Elkies28.K28Z015.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63405, by decide⟩ ⟨63406, by decide⟩ ⟨63407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144216) = [(63405, 2), (63406, 2), (63407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum988 (mem317 Elkies28.K28Z015.datum988 hm0) ⟨63405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum989 (mem317 Elkies28.K28Z015.datum989 hm1) ⟨63406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum990 (mem317 Elkies28.K28Z015.datum990 hm2) ⟨63407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144216

namespace Row144217
local instance : Fact (Nat.Prime 794879) := ⟨Elkies28.K28Z015.datum991.prime⟩
noncomputable def split : SplitData 794879 where
  t0 := Elkies28.K28Z015.datum991.translatedRoot
  t1 := Elkies28.K28Z015.datum992.translatedRoot
  t2 := Elkies28.K28Z015.datum993.translatedRoot
  exponent := Elkies28.K28Z015.datum991.exponent
  root0 := Elkies28.K28Z015.datum991.root
  root1 := Elkies28.K28Z015.datum992.root
  root2 := Elkies28.K28Z015.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63408, by decide⟩ ⟨63409, by decide⟩ ⟨63410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144217) = [(63408, 2), (63409, 2), (63410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum991 (mem317 Elkies28.K28Z015.datum991 hm0) ⟨63408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum992 (mem317 Elkies28.K28Z015.datum992 hm1) ⟨63409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum993 (mem317 Elkies28.K28Z015.datum993 hm2) ⟨63410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144217

namespace Row144218
local instance : Fact (Nat.Prime 795007) := ⟨Elkies28.K28Z016.datum001.prime⟩
noncomputable def split : SplitData 795007 where
  t0 := Elkies28.K28Z016.datum001.translatedRoot
  t1 := Elkies28.K28Z016.datum002.translatedRoot
  t2 := Elkies28.K28Z016.datum003.translatedRoot
  exponent := Elkies28.K28Z016.datum001.exponent
  root0 := Elkies28.K28Z016.datum001.root
  root1 := Elkies28.K28Z016.datum002.root
  root2 := Elkies28.K28Z016.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63418, by decide⟩ ⟨63419, by decide⟩ ⟨63420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144218) = [(63418, 2), (63419, 2), (63420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum001 (mem317 Elkies28.K28Z016.datum001 hm0) ⟨63418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum002 (mem317 Elkies28.K28Z016.datum002 hm1) ⟨63419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum003 (mem317 Elkies28.K28Z016.datum003 hm2) ⟨63420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144218

namespace Row144219
local instance : Fact (Nat.Prime 795079) := ⟨Elkies28.K28Z016.datum006.prime⟩
noncomputable def split : SplitData 795079 where
  t0 := Elkies28.K28Z016.datum006.translatedRoot
  t1 := Elkies28.K28Z016.datum007.translatedRoot
  t2 := Elkies28.K28Z016.datum008.translatedRoot
  exponent := Elkies28.K28Z016.datum006.exponent
  root0 := Elkies28.K28Z016.datum006.root
  root1 := Elkies28.K28Z016.datum007.root
  root2 := Elkies28.K28Z016.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63423, by decide⟩ ⟨63424, by decide⟩ ⟨63425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144219) = [(63423, 2), (63424, 2), (63425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum006 (mem317 Elkies28.K28Z016.datum006 hm0) ⟨63423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum007 (mem317 Elkies28.K28Z016.datum007 hm1) ⟨63424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum008 (mem317 Elkies28.K28Z016.datum008 hm2) ⟨63425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144219

namespace Row144220
local instance : Fact (Nat.Prime 795187) := ⟨Elkies28.K28Z016.datum014.prime⟩
noncomputable def split : SplitData 795187 where
  t0 := Elkies28.K28Z016.datum014.translatedRoot
  t1 := Elkies28.K28Z016.datum015.translatedRoot
  t2 := Elkies28.K28Z016.datum016.translatedRoot
  exponent := Elkies28.K28Z016.datum014.exponent
  root0 := Elkies28.K28Z016.datum014.root
  root1 := Elkies28.K28Z016.datum015.root
  root2 := Elkies28.K28Z016.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63431, by decide⟩ ⟨63432, by decide⟩ ⟨63433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144220) = [(63431, 2), (63432, 2), (63433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum014 (mem317 Elkies28.K28Z016.datum014 hm0) ⟨63431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum015 (mem317 Elkies28.K28Z016.datum015 hm1) ⟨63432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum016 (mem317 Elkies28.K28Z016.datum016 hm2) ⟨63433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144220

namespace Row144221
local instance : Fact (Nat.Prime 795203) := ⟨Elkies28.K28Z016.datum017.prime⟩
noncomputable def split : SplitData 795203 where
  t0 := Elkies28.K28Z016.datum017.translatedRoot
  t1 := Elkies28.K28Z016.datum018.translatedRoot
  t2 := Elkies28.K28Z016.datum019.translatedRoot
  exponent := Elkies28.K28Z016.datum017.exponent
  root0 := Elkies28.K28Z016.datum017.root
  root1 := Elkies28.K28Z016.datum018.root
  root2 := Elkies28.K28Z016.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63434, by decide⟩ ⟨63435, by decide⟩ ⟨63436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144221) = [(63434, 2), (63435, 2), (63436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum017 (mem317 Elkies28.K28Z016.datum017 hm0) ⟨63434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum018 (mem317 Elkies28.K28Z016.datum018 hm1) ⟨63435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum019 (mem317 Elkies28.K28Z016.datum019 hm2) ⟨63436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144221

namespace Row144222
local instance : Fact (Nat.Prime 795217) := ⟨Elkies28.K28Z016.datum020.prime⟩
noncomputable def split : SplitData 795217 where
  t0 := Elkies28.K28Z016.datum020.translatedRoot
  t1 := Elkies28.K28Z016.datum021.translatedRoot
  t2 := Elkies28.K28Z016.datum022.translatedRoot
  exponent := Elkies28.K28Z016.datum020.exponent
  root0 := Elkies28.K28Z016.datum020.root
  root1 := Elkies28.K28Z016.datum021.root
  root2 := Elkies28.K28Z016.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63437, by decide⟩ ⟨63438, by decide⟩ ⟨63439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144222) = [(63437, 2), (63438, 2), (63439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum020 (mem317 Elkies28.K28Z016.datum020 hm0) ⟨63437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum021 (mem317 Elkies28.K28Z016.datum021 hm1) ⟨63438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum022 (mem317 Elkies28.K28Z016.datum022 hm2) ⟨63439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144222

namespace Row144223
local instance : Fact (Nat.Prime 795299) := ⟨Elkies28.K28Z016.datum027.prime⟩
noncomputable def split : SplitData 795299 where
  t0 := Elkies28.K28Z016.datum027.translatedRoot
  t1 := Elkies28.K28Z016.datum028.translatedRoot
  t2 := Elkies28.K28Z016.datum029.translatedRoot
  exponent := Elkies28.K28Z016.datum027.exponent
  root0 := Elkies28.K28Z016.datum027.root
  root1 := Elkies28.K28Z016.datum028.root
  root2 := Elkies28.K28Z016.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63444, by decide⟩ ⟨63445, by decide⟩ ⟨63446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144223) = [(63444, 2), (63445, 2), (63446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum027 (mem317 Elkies28.K28Z016.datum027 hm0) ⟨63444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum028 (mem317 Elkies28.K28Z016.datum028 hm1) ⟨63445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum029 (mem317 Elkies28.K28Z016.datum029 hm2) ⟨63446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144223

namespace Row144224
local instance : Fact (Nat.Prime 795527) := ⟨Elkies28.K28Z016.datum041.prime⟩
noncomputable def split : SplitData 795527 where
  t0 := Elkies28.K28Z016.datum041.translatedRoot
  t1 := Elkies28.K28Z016.datum042.translatedRoot
  t2 := Elkies28.K28Z016.datum043.translatedRoot
  exponent := Elkies28.K28Z016.datum041.exponent
  root0 := Elkies28.K28Z016.datum041.root
  root1 := Elkies28.K28Z016.datum042.root
  root2 := Elkies28.K28Z016.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63458, by decide⟩ ⟨63459, by decide⟩ ⟨63460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144224) = [(63458, 2), (63459, 2), (63460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum041 (mem317 Elkies28.K28Z016.datum041 hm0) ⟨63458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum042 (mem317 Elkies28.K28Z016.datum042 hm1) ⟨63459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum043 (mem317 Elkies28.K28Z016.datum043 hm2) ⟨63460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144224

namespace Row144225
local instance : Fact (Nat.Prime 795581) := ⟨Elkies28.K28Z016.datum046.prime⟩
noncomputable def split : SplitData 795581 where
  t0 := Elkies28.K28Z016.datum046.translatedRoot
  t1 := Elkies28.K28Z016.datum047.translatedRoot
  t2 := Elkies28.K28Z016.datum048.translatedRoot
  exponent := Elkies28.K28Z016.datum046.exponent
  root0 := Elkies28.K28Z016.datum046.root
  root1 := Elkies28.K28Z016.datum047.root
  root2 := Elkies28.K28Z016.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63463, by decide⟩ ⟨63464, by decide⟩ ⟨63465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144225) = [(63463, 2), (63464, 2), (63465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum046 (mem317 Elkies28.K28Z016.datum046 hm0) ⟨63463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum047 (mem317 Elkies28.K28Z016.datum047 hm1) ⟨63464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum048 (mem317 Elkies28.K28Z016.datum048 hm2) ⟨63465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144225

namespace Row144226
local instance : Fact (Nat.Prime 795601) := ⟨Elkies28.K28Z016.datum050.prime⟩
noncomputable def split : SplitData 795601 where
  t0 := Elkies28.K28Z016.datum050.translatedRoot
  t1 := Elkies28.K28Z016.datum051.translatedRoot
  t2 := Elkies28.K28Z016.datum052.translatedRoot
  exponent := Elkies28.K28Z016.datum050.exponent
  root0 := Elkies28.K28Z016.datum050.root
  root1 := Elkies28.K28Z016.datum051.root
  root2 := Elkies28.K28Z016.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63467, by decide⟩ ⟨63468, by decide⟩ ⟨63469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144226) = [(63467, 2), (63468, 2), (63469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum050 (mem317 Elkies28.K28Z016.datum050 hm0) ⟨63467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum051 (mem317 Elkies28.K28Z016.datum051 hm1) ⟨63468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum052 (mem317 Elkies28.K28Z016.datum052 hm2) ⟨63469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144226

namespace Row144227
local instance : Fact (Nat.Prime 795647) := ⟨Elkies28.K28Z016.datum054.prime⟩
noncomputable def split : SplitData 795647 where
  t0 := Elkies28.K28Z016.datum054.translatedRoot
  t1 := Elkies28.K28Z016.datum055.translatedRoot
  t2 := Elkies28.K28Z016.datum056.translatedRoot
  exponent := Elkies28.K28Z016.datum054.exponent
  root0 := Elkies28.K28Z016.datum054.root
  root1 := Elkies28.K28Z016.datum055.root
  root2 := Elkies28.K28Z016.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63471, by decide⟩ ⟨63472, by decide⟩ ⟨63473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144227) = [(63471, 2), (63472, 2), (63473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum054 (mem317 Elkies28.K28Z016.datum054 hm0) ⟨63471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum055 (mem317 Elkies28.K28Z016.datum055 hm1) ⟨63472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum056 (mem317 Elkies28.K28Z016.datum056 hm2) ⟨63473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144227

namespace Row144228
local instance : Fact (Nat.Prime 795703) := ⟨Elkies28.K28Z016.datum061.prime⟩
noncomputable def split : SplitData 795703 where
  t0 := Elkies28.K28Z016.datum061.translatedRoot
  t1 := Elkies28.K28Z016.datum062.translatedRoot
  t2 := Elkies28.K28Z016.datum063.translatedRoot
  exponent := Elkies28.K28Z016.datum061.exponent
  root0 := Elkies28.K28Z016.datum061.root
  root1 := Elkies28.K28Z016.datum062.root
  root2 := Elkies28.K28Z016.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63478, by decide⟩ ⟨63479, by decide⟩ ⟨63480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144228) = [(63478, 2), (63479, 2), (63480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum061 (mem317 Elkies28.K28Z016.datum061 hm0) ⟨63478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum062 (mem317 Elkies28.K28Z016.datum062 hm1) ⟨63479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum063 (mem317 Elkies28.K28Z016.datum063 hm2) ⟨63480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144228

namespace Row144229
local instance : Fact (Nat.Prime 795763) := ⟨Elkies28.K28Z016.datum067.prime⟩
noncomputable def split : SplitData 795763 where
  t0 := Elkies28.K28Z016.datum067.translatedRoot
  t1 := Elkies28.K28Z016.datum068.translatedRoot
  t2 := Elkies28.K28Z016.datum069.translatedRoot
  exponent := Elkies28.K28Z016.datum067.exponent
  root0 := Elkies28.K28Z016.datum067.root
  root1 := Elkies28.K28Z016.datum068.root
  root2 := Elkies28.K28Z016.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63484, by decide⟩ ⟨63485, by decide⟩ ⟨63486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144229) = [(63484, 2), (63485, 2), (63486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum067 (mem317 Elkies28.K28Z016.datum067 hm0) ⟨63484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum068 (mem317 Elkies28.K28Z016.datum068 hm1) ⟨63485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum069 (mem317 Elkies28.K28Z016.datum069 hm2) ⟨63486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144229

namespace Row144230
local instance : Fact (Nat.Prime 795803) := ⟨Elkies28.K28Z016.datum073.prime⟩
noncomputable def split : SplitData 795803 where
  t0 := Elkies28.K28Z016.datum073.translatedRoot
  t1 := Elkies28.K28Z016.datum074.translatedRoot
  t2 := Elkies28.K28Z016.datum075.translatedRoot
  exponent := Elkies28.K28Z016.datum073.exponent
  root0 := Elkies28.K28Z016.datum073.root
  root1 := Elkies28.K28Z016.datum074.root
  root2 := Elkies28.K28Z016.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63490, by decide⟩ ⟨63491, by decide⟩ ⟨63492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144230) = [(63490, 2), (63491, 2), (63492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum073 (mem317 Elkies28.K28Z016.datum073 hm0) ⟨63490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum074 (mem317 Elkies28.K28Z016.datum074 hm1) ⟨63491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum075 (mem317 Elkies28.K28Z016.datum075 hm2) ⟨63492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144230

namespace Row144231
local instance : Fact (Nat.Prime 795913) := ⟨Elkies28.K28Z016.datum079.prime⟩
noncomputable def split : SplitData 795913 where
  t0 := Elkies28.K28Z016.datum079.translatedRoot
  t1 := Elkies28.K28Z016.datum080.translatedRoot
  t2 := Elkies28.K28Z016.datum081.translatedRoot
  exponent := Elkies28.K28Z016.datum079.exponent
  root0 := Elkies28.K28Z016.datum079.root
  root1 := Elkies28.K28Z016.datum080.root
  root2 := Elkies28.K28Z016.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63496, by decide⟩ ⟨63497, by decide⟩ ⟨63498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144231) = [(63496, 2), (63497, 2), (63498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum079 (mem317 Elkies28.K28Z016.datum079 hm0) ⟨63496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum080 (mem317 Elkies28.K28Z016.datum080 hm1) ⟨63497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum081 (mem317 Elkies28.K28Z016.datum081 hm2) ⟨63498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144231

namespace Row144232
local instance : Fact (Nat.Prime 795941) := ⟨Elkies28.K28Z016.datum083.prime⟩
noncomputable def split : SplitData 795941 where
  t0 := Elkies28.K28Z016.datum083.translatedRoot
  t1 := Elkies28.K28Z016.datum084.translatedRoot
  t2 := Elkies28.K28Z016.datum085.translatedRoot
  exponent := Elkies28.K28Z016.datum083.exponent
  root0 := Elkies28.K28Z016.datum083.root
  root1 := Elkies28.K28Z016.datum084.root
  root2 := Elkies28.K28Z016.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63500, by decide⟩ ⟨63501, by decide⟩ ⟨63502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144232) = [(63500, 2), (63501, 2), (63502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum083 (mem317 Elkies28.K28Z016.datum083 hm0) ⟨63500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum084 (mem317 Elkies28.K28Z016.datum084 hm1) ⟨63501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum085 (mem317 Elkies28.K28Z016.datum085 hm2) ⟨63502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144232

namespace Row144233
local instance : Fact (Nat.Prime 795997) := ⟨Elkies28.K28Z016.datum089.prime⟩
noncomputable def split : SplitData 795997 where
  t0 := Elkies28.K28Z016.datum089.translatedRoot
  t1 := Elkies28.K28Z016.datum090.translatedRoot
  t2 := Elkies28.K28Z016.datum091.translatedRoot
  exponent := Elkies28.K28Z016.datum089.exponent
  root0 := Elkies28.K28Z016.datum089.root
  root1 := Elkies28.K28Z016.datum090.root
  root2 := Elkies28.K28Z016.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63506, by decide⟩ ⟨63507, by decide⟩ ⟨63508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144233) = [(63506, 2), (63507, 2), (63508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum089 (mem317 Elkies28.K28Z016.datum089 hm0) ⟨63506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum090 (mem317 Elkies28.K28Z016.datum090 hm1) ⟨63507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum091 (mem317 Elkies28.K28Z016.datum091 hm2) ⟨63508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144233

namespace Row144234
local instance : Fact (Nat.Prime 796063) := ⟨Elkies28.K28Z016.datum093.prime⟩
noncomputable def split : SplitData 796063 where
  t0 := Elkies28.K28Z016.datum093.translatedRoot
  t1 := Elkies28.K28Z016.datum094.translatedRoot
  t2 := Elkies28.K28Z016.datum095.translatedRoot
  exponent := Elkies28.K28Z016.datum093.exponent
  root0 := Elkies28.K28Z016.datum093.root
  root1 := Elkies28.K28Z016.datum094.root
  root2 := Elkies28.K28Z016.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63510, by decide⟩ ⟨63511, by decide⟩ ⟨63512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144234) = [(63510, 2), (63511, 2), (63512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum093 (mem317 Elkies28.K28Z016.datum093 hm0) ⟨63510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum094 (mem317 Elkies28.K28Z016.datum094 hm1) ⟨63511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum095 (mem317 Elkies28.K28Z016.datum095 hm2) ⟨63512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144234

namespace Row144235
local instance : Fact (Nat.Prime 796171) := ⟨Elkies28.K28Z016.datum101.prime⟩
noncomputable def split : SplitData 796171 where
  t0 := Elkies28.K28Z016.datum101.translatedRoot
  t1 := Elkies28.K28Z016.datum102.translatedRoot
  t2 := Elkies28.K28Z016.datum103.translatedRoot
  exponent := Elkies28.K28Z016.datum101.exponent
  root0 := Elkies28.K28Z016.datum101.root
  root1 := Elkies28.K28Z016.datum102.root
  root2 := Elkies28.K28Z016.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63518, by decide⟩ ⟨63519, by decide⟩ ⟨63520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144235) = [(63518, 2), (63519, 2), (63520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum101 (mem317 Elkies28.K28Z016.datum101 hm0) ⟨63518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum102 (mem317 Elkies28.K28Z016.datum102 hm1) ⟨63519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum103 (mem317 Elkies28.K28Z016.datum103 hm2) ⟨63520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144235

namespace Row144236
local instance : Fact (Nat.Prime 796181) := ⟨Elkies28.K28Z016.datum104.prime⟩
noncomputable def split : SplitData 796181 where
  t0 := Elkies28.K28Z016.datum104.translatedRoot
  t1 := Elkies28.K28Z016.datum105.translatedRoot
  t2 := Elkies28.K28Z016.datum106.translatedRoot
  exponent := Elkies28.K28Z016.datum104.exponent
  root0 := Elkies28.K28Z016.datum104.root
  root1 := Elkies28.K28Z016.datum105.root
  root2 := Elkies28.K28Z016.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63521, by decide⟩ ⟨63522, by decide⟩ ⟨63523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144236) = [(63521, 2), (63522, 2), (63523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum104 (mem317 Elkies28.K28Z016.datum104 hm0) ⟨63521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum105 (mem317 Elkies28.K28Z016.datum105 hm1) ⟨63522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum106 (mem317 Elkies28.K28Z016.datum106 hm2) ⟨63523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144236

namespace Row144237
local instance : Fact (Nat.Prime 796217) := ⟨Elkies28.K28Z016.datum108.prime⟩
noncomputable def split : SplitData 796217 where
  t0 := Elkies28.K28Z016.datum108.translatedRoot
  t1 := Elkies28.K28Z016.datum109.translatedRoot
  t2 := Elkies28.K28Z016.datum110.translatedRoot
  exponent := Elkies28.K28Z016.datum108.exponent
  root0 := Elkies28.K28Z016.datum108.root
  root1 := Elkies28.K28Z016.datum109.root
  root2 := Elkies28.K28Z016.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63525, by decide⟩ ⟨63526, by decide⟩ ⟨63527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144237) = [(63525, 2), (63526, 2), (63527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum108 (mem317 Elkies28.K28Z016.datum108 hm0) ⟨63525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum109 (mem317 Elkies28.K28Z016.datum109 hm1) ⟨63526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum110 (mem317 Elkies28.K28Z016.datum110 hm2) ⟨63527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144237

namespace Row144238
local instance : Fact (Nat.Prime 796493) := ⟨Elkies28.K28Z016.datum121.prime⟩
noncomputable def split : SplitData 796493 where
  t0 := Elkies28.K28Z016.datum121.translatedRoot
  t1 := Elkies28.K28Z016.datum122.translatedRoot
  t2 := Elkies28.K28Z016.datum123.translatedRoot
  exponent := Elkies28.K28Z016.datum121.exponent
  root0 := Elkies28.K28Z016.datum121.root
  root1 := Elkies28.K28Z016.datum122.root
  root2 := Elkies28.K28Z016.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63538, by decide⟩ ⟨63539, by decide⟩ ⟨63540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144238) = [(63538, 2), (63539, 2), (63540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum121 (mem317 Elkies28.K28Z016.datum121 hm0) ⟨63538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum122 (mem317 Elkies28.K28Z016.datum122 hm1) ⟨63539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum123 (mem317 Elkies28.K28Z016.datum123 hm2) ⟨63540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144238

namespace Row144239
local instance : Fact (Nat.Prime 796561) := ⟨Elkies28.K28Z016.datum126.prime⟩
noncomputable def split : SplitData 796561 where
  t0 := Elkies28.K28Z016.datum126.translatedRoot
  t1 := Elkies28.K28Z016.datum127.translatedRoot
  t2 := Elkies28.K28Z016.datum128.translatedRoot
  exponent := Elkies28.K28Z016.datum126.exponent
  root0 := Elkies28.K28Z016.datum126.root
  root1 := Elkies28.K28Z016.datum127.root
  root2 := Elkies28.K28Z016.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63543, by decide⟩ ⟨63544, by decide⟩ ⟨63545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144239) = [(63543, 2), (63544, 2), (63545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum126 (mem317 Elkies28.K28Z016.datum126 hm0) ⟨63543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum127 (mem317 Elkies28.K28Z016.datum127 hm1) ⟨63544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum128 (mem317 Elkies28.K28Z016.datum128 hm2) ⟨63545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144239

namespace Row144240
local instance : Fact (Nat.Prime 796591) := ⟨Elkies28.K28Z016.datum130.prime⟩
noncomputable def split : SplitData 796591 where
  t0 := Elkies28.K28Z016.datum130.translatedRoot
  t1 := Elkies28.K28Z016.datum131.translatedRoot
  t2 := Elkies28.K28Z016.datum132.translatedRoot
  exponent := Elkies28.K28Z016.datum130.exponent
  root0 := Elkies28.K28Z016.datum130.root
  root1 := Elkies28.K28Z016.datum131.root
  root2 := Elkies28.K28Z016.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63547, by decide⟩ ⟨63548, by decide⟩ ⟨63549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144240) = [(63547, 2), (63548, 2), (63549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum130 (mem317 Elkies28.K28Z016.datum130 hm0) ⟨63547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum131 (mem317 Elkies28.K28Z016.datum131 hm1) ⟨63548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum132 (mem317 Elkies28.K28Z016.datum132 hm2) ⟨63549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144240

namespace Row144241
local instance : Fact (Nat.Prime 796619) := ⟨Elkies28.K28Z016.datum133.prime⟩
noncomputable def split : SplitData 796619 where
  t0 := Elkies28.K28Z016.datum133.translatedRoot
  t1 := Elkies28.K28Z016.datum134.translatedRoot
  t2 := Elkies28.K28Z016.datum135.translatedRoot
  exponent := Elkies28.K28Z016.datum133.exponent
  root0 := Elkies28.K28Z016.datum133.root
  root1 := Elkies28.K28Z016.datum134.root
  root2 := Elkies28.K28Z016.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63550, by decide⟩ ⟨63551, by decide⟩ ⟨63552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144241) = [(63550, 2), (63551, 2), (63552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum133 (mem317 Elkies28.K28Z016.datum133 hm0) ⟨63550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum134 (mem317 Elkies28.K28Z016.datum134 hm1) ⟨63551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum135 (mem317 Elkies28.K28Z016.datum135 hm2) ⟨63552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144241

namespace Row144242
local instance : Fact (Nat.Prime 796687) := ⟨Elkies28.K28Z016.datum138.prime⟩
noncomputable def split : SplitData 796687 where
  t0 := Elkies28.K28Z016.datum138.translatedRoot
  t1 := Elkies28.K28Z016.datum139.translatedRoot
  t2 := Elkies28.K28Z016.datum140.translatedRoot
  exponent := Elkies28.K28Z016.datum138.exponent
  root0 := Elkies28.K28Z016.datum138.root
  root1 := Elkies28.K28Z016.datum139.root
  root2 := Elkies28.K28Z016.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63555, by decide⟩ ⟨63556, by decide⟩ ⟨63557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144242) = [(63555, 2), (63556, 2), (63557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum138 (mem317 Elkies28.K28Z016.datum138 hm0) ⟨63555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum139 (mem317 Elkies28.K28Z016.datum139 hm1) ⟨63556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum140 (mem317 Elkies28.K28Z016.datum140 hm2) ⟨63557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144242

namespace Row144243
local instance : Fact (Nat.Prime 796709) := ⟨Elkies28.K28Z016.datum142.prime⟩
noncomputable def split : SplitData 796709 where
  t0 := Elkies28.K28Z016.datum142.translatedRoot
  t1 := Elkies28.K28Z016.datum143.translatedRoot
  t2 := Elkies28.K28Z016.datum144.translatedRoot
  exponent := Elkies28.K28Z016.datum142.exponent
  root0 := Elkies28.K28Z016.datum142.root
  root1 := Elkies28.K28Z016.datum143.root
  root2 := Elkies28.K28Z016.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63559, by decide⟩ ⟨63560, by decide⟩ ⟨63561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144243) = [(63559, 2), (63560, 2), (63561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum142 (mem317 Elkies28.K28Z016.datum142 hm0) ⟨63559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum143 (mem317 Elkies28.K28Z016.datum143 hm1) ⟨63560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum144 (mem317 Elkies28.K28Z016.datum144 hm2) ⟨63561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144243

namespace Row144244
local instance : Fact (Nat.Prime 796801) := ⟨Elkies28.K28Z016.datum152.prime⟩
noncomputable def split : SplitData 796801 where
  t0 := Elkies28.K28Z016.datum152.translatedRoot
  t1 := Elkies28.K28Z016.datum153.translatedRoot
  t2 := Elkies28.K28Z016.datum154.translatedRoot
  exponent := Elkies28.K28Z016.datum152.exponent
  root0 := Elkies28.K28Z016.datum152.root
  root1 := Elkies28.K28Z016.datum153.root
  root2 := Elkies28.K28Z016.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63569, by decide⟩ ⟨63570, by decide⟩ ⟨63571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144244) = [(63569, 2), (63570, 2), (63571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum152 (mem317 Elkies28.K28Z016.datum152 hm0) ⟨63569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum153 (mem317 Elkies28.K28Z016.datum153 hm1) ⟨63570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum154 (mem317 Elkies28.K28Z016.datum154 hm2) ⟨63571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144244

namespace Row144245
local instance : Fact (Nat.Prime 797003) := ⟨Elkies28.K28Z016.datum164.prime⟩
noncomputable def split : SplitData 797003 where
  t0 := Elkies28.K28Z016.datum164.translatedRoot
  t1 := Elkies28.K28Z016.datum165.translatedRoot
  t2 := Elkies28.K28Z016.datum166.translatedRoot
  exponent := Elkies28.K28Z016.datum164.exponent
  root0 := Elkies28.K28Z016.datum164.root
  root1 := Elkies28.K28Z016.datum165.root
  root2 := Elkies28.K28Z016.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63581, by decide⟩ ⟨63582, by decide⟩ ⟨63583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144245) = [(63581, 2), (63582, 2), (63583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum164 (mem317 Elkies28.K28Z016.datum164 hm0) ⟨63581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum165 (mem317 Elkies28.K28Z016.datum165 hm1) ⟨63582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum166 (mem317 Elkies28.K28Z016.datum166 hm2) ⟨63583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144245

namespace Row144246
local instance : Fact (Nat.Prime 797021) := ⟨Elkies28.K28Z016.datum167.prime⟩
noncomputable def split : SplitData 797021 where
  t0 := Elkies28.K28Z016.datum167.translatedRoot
  t1 := Elkies28.K28Z016.datum168.translatedRoot
  t2 := Elkies28.K28Z016.datum169.translatedRoot
  exponent := Elkies28.K28Z016.datum167.exponent
  root0 := Elkies28.K28Z016.datum167.root
  root1 := Elkies28.K28Z016.datum168.root
  root2 := Elkies28.K28Z016.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63584, by decide⟩ ⟨63585, by decide⟩ ⟨63586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144246) = [(63584, 2), (63585, 2), (63586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum167 (mem317 Elkies28.K28Z016.datum167 hm0) ⟨63584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum168 (mem317 Elkies28.K28Z016.datum168 hm1) ⟨63585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum169 (mem317 Elkies28.K28Z016.datum169 hm2) ⟨63586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144246

namespace Row144247
local instance : Fact (Nat.Prime 797057) := ⟨Elkies28.K28Z016.datum173.prime⟩
noncomputable def split : SplitData 797057 where
  t0 := Elkies28.K28Z016.datum173.translatedRoot
  t1 := Elkies28.K28Z016.datum174.translatedRoot
  t2 := Elkies28.K28Z016.datum175.translatedRoot
  exponent := Elkies28.K28Z016.datum173.exponent
  root0 := Elkies28.K28Z016.datum173.root
  root1 := Elkies28.K28Z016.datum174.root
  root2 := Elkies28.K28Z016.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63590, by decide⟩ ⟨63591, by decide⟩ ⟨63592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144247) = [(63590, 2), (63591, 2), (63592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ Elkies28.K28C317.rawData := by simp [Elkies28.K28C317.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum173 (mem317 Elkies28.K28Z016.datum173 hm0) ⟨63590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum174 (mem317 Elkies28.K28Z016.datum174 hm1) ⟨63591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum175 (mem317 Elkies28.K28Z016.datum175 hm2) ⟨63592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144247

def part000 : List (Fin 149155) := [rowFin 144148, rowFin 144149, rowFin 144150, rowFin 144151, rowFin 144152, rowFin 144153, rowFin 144154, rowFin 144155, rowFin 144156, rowFin 144157]

def part001 : List (Fin 149155) := [rowFin 144158, rowFin 144159, rowFin 144160, rowFin 144161, rowFin 144162, rowFin 144163, rowFin 144164, rowFin 144165, rowFin 144166, rowFin 144167]

def part002 : List (Fin 149155) := [rowFin 144168, rowFin 144169, rowFin 144170, rowFin 144171, rowFin 144172, rowFin 144173, rowFin 144174, rowFin 144175, rowFin 144176, rowFin 144177]

def part003 : List (Fin 149155) := [rowFin 144178, rowFin 144179, rowFin 144180, rowFin 144181, rowFin 144182, rowFin 144183, rowFin 144184, rowFin 144185, rowFin 144186, rowFin 144187]

def part004 : List (Fin 149155) := [rowFin 144188, rowFin 144189, rowFin 144190, rowFin 144191, rowFin 144192, rowFin 144193, rowFin 144194, rowFin 144195, rowFin 144196, rowFin 144197]

def part005 : List (Fin 149155) := [rowFin 144198, rowFin 144199, rowFin 144200, rowFin 144201, rowFin 144202, rowFin 144203, rowFin 144204, rowFin 144205, rowFin 144206, rowFin 144207]

def part006 : List (Fin 149155) := [rowFin 144208, rowFin 144209, rowFin 144210, rowFin 144211, rowFin 144212, rowFin 144213, rowFin 144214, rowFin 144215, rowFin 144216, rowFin 144217]

def part007 : List (Fin 149155) := [rowFin 144218, rowFin 144219, rowFin 144220, rowFin 144221, rowFin 144222, rowFin 144223, rowFin 144224, rowFin 144225, rowFin 144226, rowFin 144227]

def part008 : List (Fin 149155) := [rowFin 144228, rowFin 144229, rowFin 144230, rowFin 144231, rowFin 144232, rowFin 144233, rowFin 144234, rowFin 144235, rowFin 144236, rowFin 144237]

def part009 : List (Fin 149155) := [rowFin 144238, rowFin 144239, rowFin 144240, rowFin 144241, rowFin 144242, rowFin 144243, rowFin 144244, rowFin 144245, rowFin 144246, rowFin 144247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144148.done (And.intro Row144149.done (And.intro Row144150.done (And.intro Row144151.done (And.intro Row144152.done (And.intro Row144153.done (And.intro Row144154.done (And.intro Row144155.done (And.intro Row144156.done (Row144157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144158.done (And.intro Row144159.done (And.intro Row144160.done (And.intro Row144161.done (And.intro Row144162.done (And.intro Row144163.done (And.intro Row144164.done (And.intro Row144165.done (And.intro Row144166.done (Row144167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144168.done (And.intro Row144169.done (And.intro Row144170.done (And.intro Row144171.done (And.intro Row144172.done (And.intro Row144173.done (And.intro Row144174.done (And.intro Row144175.done (And.intro Row144176.done (Row144177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144178.done (And.intro Row144179.done (And.intro Row144180.done (And.intro Row144181.done (And.intro Row144182.done (And.intro Row144183.done (And.intro Row144184.done (And.intro Row144185.done (And.intro Row144186.done (Row144187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144188.done (And.intro Row144189.done (And.intro Row144190.done (And.intro Row144191.done (And.intro Row144192.done (And.intro Row144193.done (And.intro Row144194.done (And.intro Row144195.done (And.intro Row144196.done (Row144197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144198.done (And.intro Row144199.done (And.intro Row144200.done (And.intro Row144201.done (And.intro Row144202.done (And.intro Row144203.done (And.intro Row144204.done (And.intro Row144205.done (And.intro Row144206.done (Row144207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144208.done (And.intro Row144209.done (And.intro Row144210.done (And.intro Row144211.done (And.intro Row144212.done (And.intro Row144213.done (And.intro Row144214.done (And.intro Row144215.done (And.intro Row144216.done (Row144217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144218.done (And.intro Row144219.done (And.intro Row144220.done (And.intro Row144221.done (And.intro Row144222.done (And.intro Row144223.done (And.intro Row144224.done (And.intro Row144225.done (And.intro Row144226.done (Row144227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144228.done (And.intro Row144229.done (And.intro Row144230.done (And.intro Row144231.done (And.intro Row144232.done (And.intro Row144233.done (And.intro Row144234.done (And.intro Row144235.done (And.intro Row144236.done (Row144237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144238.done (And.intro Row144239.done (And.intro Row144240.done (And.intro Row144241.done (And.intro Row144242.done (And.intro Row144243.done (And.intro Row144244.done (And.intro Row144245.done (And.intro Row144246.done (Row144247.done)))))))))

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
end Elkies28.ScalarShards.G106
