import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z021
import roots.K28Z022

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G116
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem345 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C345.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem346 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C346.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem347 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C347.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem348 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C348.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row145148
local instance : Fact (Nat.Prime 871349) := ⟨Elkies28.K28Z021.datum611.prime⟩
noncomputable def split : SplitData 871349 where
  t0 := Elkies28.K28Z021.datum611.translatedRoot
  t1 := Elkies28.K28Z021.datum612.translatedRoot
  t2 := Elkies28.K28Z021.datum613.translatedRoot
  exponent := Elkies28.K28Z021.datum611.exponent
  root0 := Elkies28.K28Z021.datum611.root
  root1 := Elkies28.K28Z021.datum612.root
  root2 := Elkies28.K28Z021.datum613.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69028, by decide⟩ ⟨69029, by decide⟩ ⟨69030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145148) = [(69028, 2), (69029, 2), (69030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum611 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum612 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum613 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum611 (mem345 Elkies28.K28Z021.datum611 hm0) ⟨69028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum612 (mem345 Elkies28.K28Z021.datum612 hm1) ⟨69029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum613 (mem345 Elkies28.K28Z021.datum613 hm2) ⟨69030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145148

namespace Row145149
local instance : Fact (Nat.Prime 871463) := ⟨Elkies28.K28Z021.datum617.prime⟩
noncomputable def split : SplitData 871463 where
  t0 := Elkies28.K28Z021.datum617.translatedRoot
  t1 := Elkies28.K28Z021.datum618.translatedRoot
  t2 := Elkies28.K28Z021.datum619.translatedRoot
  exponent := Elkies28.K28Z021.datum617.exponent
  root0 := Elkies28.K28Z021.datum617.root
  root1 := Elkies28.K28Z021.datum618.root
  root2 := Elkies28.K28Z021.datum619.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69034, by decide⟩ ⟨69035, by decide⟩ ⟨69036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145149) = [(69034, 2), (69035, 2), (69036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum617 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum618 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum619 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum617 (mem345 Elkies28.K28Z021.datum617 hm0) ⟨69034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum618 (mem345 Elkies28.K28Z021.datum618 hm1) ⟨69035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum619 (mem345 Elkies28.K28Z021.datum619 hm2) ⟨69036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145149

namespace Row145150
local instance : Fact (Nat.Prime 871517) := ⟨Elkies28.K28Z021.datum622.prime⟩
noncomputable def split : SplitData 871517 where
  t0 := Elkies28.K28Z021.datum622.translatedRoot
  t1 := Elkies28.K28Z021.datum623.translatedRoot
  t2 := Elkies28.K28Z021.datum624.translatedRoot
  exponent := Elkies28.K28Z021.datum622.exponent
  root0 := Elkies28.K28Z021.datum622.root
  root1 := Elkies28.K28Z021.datum623.root
  root2 := Elkies28.K28Z021.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69039, by decide⟩ ⟨69040, by decide⟩ ⟨69041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145150) = [(69039, 2), (69040, 2), (69041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum622 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum623 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum624 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum622 (mem345 Elkies28.K28Z021.datum622 hm0) ⟨69039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum623 (mem345 Elkies28.K28Z021.datum623 hm1) ⟨69040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum624 (mem345 Elkies28.K28Z021.datum624 hm2) ⟨69041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145150

namespace Row145151
local instance : Fact (Nat.Prime 871531) := ⟨Elkies28.K28Z021.datum625.prime⟩
noncomputable def split : SplitData 871531 where
  t0 := Elkies28.K28Z021.datum625.translatedRoot
  t1 := Elkies28.K28Z021.datum626.translatedRoot
  t2 := Elkies28.K28Z021.datum627.translatedRoot
  exponent := Elkies28.K28Z021.datum625.exponent
  root0 := Elkies28.K28Z021.datum625.root
  root1 := Elkies28.K28Z021.datum626.root
  root2 := Elkies28.K28Z021.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69042, by decide⟩ ⟨69043, by decide⟩ ⟨69044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145151) = [(69042, 2), (69043, 2), (69044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum625 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum626 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum627 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum625 (mem345 Elkies28.K28Z021.datum625 hm0) ⟨69042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum626 (mem345 Elkies28.K28Z021.datum626 hm1) ⟨69043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum627 (mem345 Elkies28.K28Z021.datum627 hm2) ⟨69044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145151

namespace Row145152
local instance : Fact (Nat.Prime 871649) := ⟨Elkies28.K28Z021.datum632.prime⟩
noncomputable def split : SplitData 871649 where
  t0 := Elkies28.K28Z021.datum632.translatedRoot
  t1 := Elkies28.K28Z021.datum633.translatedRoot
  t2 := Elkies28.K28Z021.datum634.translatedRoot
  exponent := Elkies28.K28Z021.datum632.exponent
  root0 := Elkies28.K28Z021.datum632.root
  root1 := Elkies28.K28Z021.datum633.root
  root2 := Elkies28.K28Z021.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69049, by decide⟩ ⟨69050, by decide⟩ ⟨69051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145152) = [(69049, 2), (69050, 2), (69051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum632 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum633 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum634 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum632 (mem345 Elkies28.K28Z021.datum632 hm0) ⟨69049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum633 (mem345 Elkies28.K28Z021.datum633 hm1) ⟨69050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum634 (mem345 Elkies28.K28Z021.datum634 hm2) ⟨69051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145152

namespace Row145153
local instance : Fact (Nat.Prime 871687) := ⟨Elkies28.K28Z021.datum638.prime⟩
noncomputable def split : SplitData 871687 where
  t0 := Elkies28.K28Z021.datum638.translatedRoot
  t1 := Elkies28.K28Z021.datum639.translatedRoot
  t2 := Elkies28.K28Z021.datum640.translatedRoot
  exponent := Elkies28.K28Z021.datum638.exponent
  root0 := Elkies28.K28Z021.datum638.root
  root1 := Elkies28.K28Z021.datum639.root
  root2 := Elkies28.K28Z021.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69055, by decide⟩ ⟨69056, by decide⟩ ⟨69057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145153) = [(69055, 2), (69056, 2), (69057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum638 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum639 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum640 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum638 (mem345 Elkies28.K28Z021.datum638 hm0) ⟨69055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum639 (mem345 Elkies28.K28Z021.datum639 hm1) ⟨69056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum640 (mem345 Elkies28.K28Z021.datum640 hm2) ⟨69057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145153

namespace Row145154
local instance : Fact (Nat.Prime 871763) := ⟨Elkies28.K28Z021.datum641.prime⟩
noncomputable def split : SplitData 871763 where
  t0 := Elkies28.K28Z021.datum641.translatedRoot
  t1 := Elkies28.K28Z021.datum642.translatedRoot
  t2 := Elkies28.K28Z021.datum643.translatedRoot
  exponent := Elkies28.K28Z021.datum641.exponent
  root0 := Elkies28.K28Z021.datum641.root
  root1 := Elkies28.K28Z021.datum642.root
  root2 := Elkies28.K28Z021.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69058, by decide⟩ ⟨69059, by decide⟩ ⟨69060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145154) = [(69058, 2), (69059, 2), (69060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum641 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum642 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum643 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum641 (mem345 Elkies28.K28Z021.datum641 hm0) ⟨69058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum642 (mem345 Elkies28.K28Z021.datum642 hm1) ⟨69059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum643 (mem345 Elkies28.K28Z021.datum643 hm2) ⟨69060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145154

namespace Row145155
local instance : Fact (Nat.Prime 871817) := ⟨Elkies28.K28Z021.datum646.prime⟩
noncomputable def split : SplitData 871817 where
  t0 := Elkies28.K28Z021.datum646.translatedRoot
  t1 := Elkies28.K28Z021.datum647.translatedRoot
  t2 := Elkies28.K28Z021.datum648.translatedRoot
  exponent := Elkies28.K28Z021.datum646.exponent
  root0 := Elkies28.K28Z021.datum646.root
  root1 := Elkies28.K28Z021.datum647.root
  root2 := Elkies28.K28Z021.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69063, by decide⟩ ⟨69064, by decide⟩ ⟨69065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145155) = [(69063, 2), (69064, 2), (69065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum646 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum647 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum648 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum646 (mem345 Elkies28.K28Z021.datum646 hm0) ⟨69063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum647 (mem345 Elkies28.K28Z021.datum647 hm1) ⟨69064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum648 (mem345 Elkies28.K28Z021.datum648 hm2) ⟨69065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145155

namespace Row145156
local instance : Fact (Nat.Prime 871883) := ⟨Elkies28.K28Z021.datum651.prime⟩
noncomputable def split : SplitData 871883 where
  t0 := Elkies28.K28Z021.datum651.translatedRoot
  t1 := Elkies28.K28Z021.datum652.translatedRoot
  t2 := Elkies28.K28Z021.datum653.translatedRoot
  exponent := Elkies28.K28Z021.datum651.exponent
  root0 := Elkies28.K28Z021.datum651.root
  root1 := Elkies28.K28Z021.datum652.root
  root2 := Elkies28.K28Z021.datum653.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69068, by decide⟩ ⟨69069, by decide⟩ ⟨69070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145156) = [(69068, 2), (69069, 2), (69070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum651 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum652 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum653 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum651 (mem345 Elkies28.K28Z021.datum651 hm0) ⟨69068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum652 (mem345 Elkies28.K28Z021.datum652 hm1) ⟨69069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum653 (mem345 Elkies28.K28Z021.datum653 hm2) ⟨69070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145156

namespace Row145157
local instance : Fact (Nat.Prime 871931) := ⟨Elkies28.K28Z021.datum655.prime⟩
noncomputable def split : SplitData 871931 where
  t0 := Elkies28.K28Z021.datum655.translatedRoot
  t1 := Elkies28.K28Z021.datum656.translatedRoot
  t2 := Elkies28.K28Z021.datum657.translatedRoot
  exponent := Elkies28.K28Z021.datum655.exponent
  root0 := Elkies28.K28Z021.datum655.root
  root1 := Elkies28.K28Z021.datum656.root
  root2 := Elkies28.K28Z021.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69072, by decide⟩ ⟨69073, by decide⟩ ⟨69074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145157) = [(69072, 2), (69073, 2), (69074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum655 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum656 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum657 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum655 (mem345 Elkies28.K28Z021.datum655 hm0) ⟨69072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum656 (mem345 Elkies28.K28Z021.datum656 hm1) ⟨69073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum657 (mem345 Elkies28.K28Z021.datum657 hm2) ⟨69074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145157

namespace Row145158
local instance : Fact (Nat.Prime 871957) := ⟨Elkies28.K28Z021.datum658.prime⟩
noncomputable def split : SplitData 871957 where
  t0 := Elkies28.K28Z021.datum658.translatedRoot
  t1 := Elkies28.K28Z021.datum659.translatedRoot
  t2 := Elkies28.K28Z021.datum660.translatedRoot
  exponent := Elkies28.K28Z021.datum658.exponent
  root0 := Elkies28.K28Z021.datum658.root
  root1 := Elkies28.K28Z021.datum659.root
  root2 := Elkies28.K28Z021.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69075, by decide⟩ ⟨69076, by decide⟩ ⟨69077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145158) = [(69075, 2), (69076, 2), (69077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum658 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum659 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum660 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum658 (mem345 Elkies28.K28Z021.datum658 hm0) ⟨69075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum659 (mem345 Elkies28.K28Z021.datum659 hm1) ⟨69076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum660 (mem345 Elkies28.K28Z021.datum660 hm2) ⟨69077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145158

namespace Row145159
local instance : Fact (Nat.Prime 871973) := ⟨Elkies28.K28Z021.datum662.prime⟩
noncomputable def split : SplitData 871973 where
  t0 := Elkies28.K28Z021.datum662.translatedRoot
  t1 := Elkies28.K28Z021.datum663.translatedRoot
  t2 := Elkies28.K28Z021.datum664.translatedRoot
  exponent := Elkies28.K28Z021.datum662.exponent
  root0 := Elkies28.K28Z021.datum662.root
  root1 := Elkies28.K28Z021.datum663.root
  root2 := Elkies28.K28Z021.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69079, by decide⟩ ⟨69080, by decide⟩ ⟨69081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145159) = [(69079, 2), (69080, 2), (69081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum662 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum663 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum664 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum662 (mem345 Elkies28.K28Z021.datum662 hm0) ⟨69079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum663 (mem345 Elkies28.K28Z021.datum663 hm1) ⟨69080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum664 (mem345 Elkies28.K28Z021.datum664 hm2) ⟨69081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145159

namespace Row145160
local instance : Fact (Nat.Prime 871993) := ⟨Elkies28.K28Z021.datum665.prime⟩
noncomputable def split : SplitData 871993 where
  t0 := Elkies28.K28Z021.datum665.translatedRoot
  t1 := Elkies28.K28Z021.datum666.translatedRoot
  t2 := Elkies28.K28Z021.datum667.translatedRoot
  exponent := Elkies28.K28Z021.datum665.exponent
  root0 := Elkies28.K28Z021.datum665.root
  root1 := Elkies28.K28Z021.datum666.root
  root2 := Elkies28.K28Z021.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69082, by decide⟩ ⟨69083, by decide⟩ ⟨69084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145160) = [(69082, 2), (69083, 2), (69084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum665 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum666 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum667 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum665 (mem345 Elkies28.K28Z021.datum665 hm0) ⟨69082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum666 (mem345 Elkies28.K28Z021.datum666 hm1) ⟨69083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum667 (mem345 Elkies28.K28Z021.datum667 hm2) ⟨69084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145160

namespace Row145161
local instance : Fact (Nat.Prime 872017) := ⟨Elkies28.K28Z021.datum668.prime⟩
noncomputable def split : SplitData 872017 where
  t0 := Elkies28.K28Z021.datum668.translatedRoot
  t1 := Elkies28.K28Z021.datum669.translatedRoot
  t2 := Elkies28.K28Z021.datum670.translatedRoot
  exponent := Elkies28.K28Z021.datum668.exponent
  root0 := Elkies28.K28Z021.datum668.root
  root1 := Elkies28.K28Z021.datum669.root
  root2 := Elkies28.K28Z021.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69085, by decide⟩ ⟨69086, by decide⟩ ⟨69087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145161) = [(69085, 2), (69086, 2), (69087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum668 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum669 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum670 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum668 (mem345 Elkies28.K28Z021.datum668 hm0) ⟨69085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum669 (mem345 Elkies28.K28Z021.datum669 hm1) ⟨69086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum670 (mem345 Elkies28.K28Z021.datum670 hm2) ⟨69087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145161

namespace Row145162
local instance : Fact (Nat.Prime 872077) := ⟨Elkies28.K28Z021.datum675.prime⟩
noncomputable def split : SplitData 872077 where
  t0 := Elkies28.K28Z021.datum675.translatedRoot
  t1 := Elkies28.K28Z021.datum676.translatedRoot
  t2 := Elkies28.K28Z021.datum677.translatedRoot
  exponent := Elkies28.K28Z021.datum675.exponent
  root0 := Elkies28.K28Z021.datum675.root
  root1 := Elkies28.K28Z021.datum676.root
  root2 := Elkies28.K28Z021.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69092, by decide⟩ ⟨69093, by decide⟩ ⟨69094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145162) = [(69092, 2), (69093, 2), (69094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum675 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum676 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum677 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum675 (mem345 Elkies28.K28Z021.datum675 hm0) ⟨69092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum676 (mem345 Elkies28.K28Z021.datum676 hm1) ⟨69093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum677 (mem345 Elkies28.K28Z021.datum677 hm2) ⟨69094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145162

namespace Row145163
local instance : Fact (Nat.Prime 872177) := ⟨Elkies28.K28Z021.datum685.prime⟩
noncomputable def split : SplitData 872177 where
  t0 := Elkies28.K28Z021.datum685.translatedRoot
  t1 := Elkies28.K28Z021.datum686.translatedRoot
  t2 := Elkies28.K28Z021.datum687.translatedRoot
  exponent := Elkies28.K28Z021.datum685.exponent
  root0 := Elkies28.K28Z021.datum685.root
  root1 := Elkies28.K28Z021.datum686.root
  root2 := Elkies28.K28Z021.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69102, by decide⟩ ⟨69103, by decide⟩ ⟨69104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145163) = [(69102, 2), (69103, 2), (69104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum685 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum686 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum687 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum685 (mem345 Elkies28.K28Z021.datum685 hm0) ⟨69102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum686 (mem345 Elkies28.K28Z021.datum686 hm1) ⟨69103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum687 (mem345 Elkies28.K28Z021.datum687 hm2) ⟨69104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145163

namespace Row145164
local instance : Fact (Nat.Prime 872203) := ⟨Elkies28.K28Z021.datum689.prime⟩
noncomputable def split : SplitData 872203 where
  t0 := Elkies28.K28Z021.datum689.translatedRoot
  t1 := Elkies28.K28Z021.datum690.translatedRoot
  t2 := Elkies28.K28Z021.datum691.translatedRoot
  exponent := Elkies28.K28Z021.datum689.exponent
  root0 := Elkies28.K28Z021.datum689.root
  root1 := Elkies28.K28Z021.datum690.root
  root2 := Elkies28.K28Z021.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69106, by decide⟩ ⟨69107, by decide⟩ ⟨69108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145164) = [(69106, 2), (69107, 2), (69108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum690 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum691 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum689 (mem345 Elkies28.K28Z021.datum689 hm0) ⟨69106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum690 (mem345 Elkies28.K28Z021.datum690 hm1) ⟨69107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum691 (mem345 Elkies28.K28Z021.datum691 hm2) ⟨69108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145164

namespace Row145165
local instance : Fact (Nat.Prime 872231) := ⟨Elkies28.K28Z021.datum692.prime⟩
noncomputable def split : SplitData 872231 where
  t0 := Elkies28.K28Z021.datum692.translatedRoot
  t1 := Elkies28.K28Z021.datum693.translatedRoot
  t2 := Elkies28.K28Z021.datum694.translatedRoot
  exponent := Elkies28.K28Z021.datum692.exponent
  root0 := Elkies28.K28Z021.datum692.root
  root1 := Elkies28.K28Z021.datum693.root
  root2 := Elkies28.K28Z021.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69109, by decide⟩ ⟨69110, by decide⟩ ⟨69111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145165) = [(69109, 2), (69110, 2), (69111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum692 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum693 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum694 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum692 (mem345 Elkies28.K28Z021.datum692 hm0) ⟨69109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum693 (mem345 Elkies28.K28Z021.datum693 hm1) ⟨69110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum694 (mem345 Elkies28.K28Z021.datum694 hm2) ⟨69111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145165

namespace Row145166
local instance : Fact (Nat.Prime 872317) := ⟨Elkies28.K28Z021.datum701.prime⟩
noncomputable def split : SplitData 872317 where
  t0 := Elkies28.K28Z021.datum701.translatedRoot
  t1 := Elkies28.K28Z021.datum702.translatedRoot
  t2 := Elkies28.K28Z021.datum703.translatedRoot
  exponent := Elkies28.K28Z021.datum701.exponent
  root0 := Elkies28.K28Z021.datum701.root
  root1 := Elkies28.K28Z021.datum702.root
  root2 := Elkies28.K28Z021.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69118, by decide⟩ ⟨69119, by decide⟩ ⟨69120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145166) = [(69118, 2), (69119, 2), (69120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum701 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum702 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum703 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum701 (mem345 Elkies28.K28Z021.datum701 hm0) ⟨69118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum702 (mem345 Elkies28.K28Z021.datum702 hm1) ⟨69119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum703 (mem345 Elkies28.K28Z021.datum703 hm2) ⟨69120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145166

namespace Row145167
local instance : Fact (Nat.Prime 872369) := ⟨Elkies28.K28Z021.datum707.prime⟩
noncomputable def split : SplitData 872369 where
  t0 := Elkies28.K28Z021.datum707.translatedRoot
  t1 := Elkies28.K28Z021.datum708.translatedRoot
  t2 := Elkies28.K28Z021.datum709.translatedRoot
  exponent := Elkies28.K28Z021.datum707.exponent
  root0 := Elkies28.K28Z021.datum707.root
  root1 := Elkies28.K28Z021.datum708.root
  root2 := Elkies28.K28Z021.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69124, by decide⟩ ⟨69125, by decide⟩ ⟨69126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145167) = [(69124, 2), (69125, 2), (69126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum707 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum708 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum709 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum707 (mem345 Elkies28.K28Z021.datum707 hm0) ⟨69124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum708 (mem345 Elkies28.K28Z021.datum708 hm1) ⟨69125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum709 (mem345 Elkies28.K28Z021.datum709 hm2) ⟨69126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145167

namespace Row145168
local instance : Fact (Nat.Prime 872561) := ⟨Elkies28.K28Z021.datum717.prime⟩
noncomputable def split : SplitData 872561 where
  t0 := Elkies28.K28Z021.datum717.translatedRoot
  t1 := Elkies28.K28Z021.datum718.translatedRoot
  t2 := Elkies28.K28Z021.datum719.translatedRoot
  exponent := Elkies28.K28Z021.datum717.exponent
  root0 := Elkies28.K28Z021.datum717.root
  root1 := Elkies28.K28Z021.datum718.root
  root2 := Elkies28.K28Z021.datum719.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69134, by decide⟩ ⟨69135, by decide⟩ ⟨69136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145168) = [(69134, 2), (69135, 2), (69136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum717 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum718 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum719 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum717 (mem345 Elkies28.K28Z021.datum717 hm0) ⟨69134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum718 (mem345 Elkies28.K28Z021.datum718 hm1) ⟨69135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum719 (mem345 Elkies28.K28Z021.datum719 hm2) ⟨69136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145168

namespace Row145169
local instance : Fact (Nat.Prime 872567) := ⟨Elkies28.K28Z021.datum720.prime⟩
noncomputable def split : SplitData 872567 where
  t0 := Elkies28.K28Z021.datum720.translatedRoot
  t1 := Elkies28.K28Z021.datum721.translatedRoot
  t2 := Elkies28.K28Z021.datum722.translatedRoot
  exponent := Elkies28.K28Z021.datum720.exponent
  root0 := Elkies28.K28Z021.datum720.root
  root1 := Elkies28.K28Z021.datum721.root
  root2 := Elkies28.K28Z021.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69137, by decide⟩ ⟨69138, by decide⟩ ⟨69139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145169) = [(69137, 2), (69138, 2), (69139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum720 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum721 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum722 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum720 (mem345 Elkies28.K28Z021.datum720 hm0) ⟨69137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum721 (mem345 Elkies28.K28Z021.datum721 hm1) ⟨69138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum722 (mem345 Elkies28.K28Z021.datum722 hm2) ⟨69139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145169

namespace Row145170
local instance : Fact (Nat.Prime 872731) := ⟨Elkies28.K28Z021.datum726.prime⟩
noncomputable def split : SplitData 872731 where
  t0 := Elkies28.K28Z021.datum726.translatedRoot
  t1 := Elkies28.K28Z021.datum727.translatedRoot
  t2 := Elkies28.K28Z021.datum728.translatedRoot
  exponent := Elkies28.K28Z021.datum726.exponent
  root0 := Elkies28.K28Z021.datum726.root
  root1 := Elkies28.K28Z021.datum727.root
  root2 := Elkies28.K28Z021.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69143, by decide⟩ ⟨69144, by decide⟩ ⟨69145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145170) = [(69143, 2), (69144, 2), (69145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum726 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum727 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum728 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum726 (mem345 Elkies28.K28Z021.datum726 hm0) ⟨69143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum727 (mem345 Elkies28.K28Z021.datum727 hm1) ⟨69144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum728 (mem345 Elkies28.K28Z021.datum728 hm2) ⟨69145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145170

namespace Row145171
local instance : Fact (Nat.Prime 872749) := ⟨Elkies28.K28Z021.datum730.prime⟩
noncomputable def split : SplitData 872749 where
  t0 := Elkies28.K28Z021.datum730.translatedRoot
  t1 := Elkies28.K28Z021.datum731.translatedRoot
  t2 := Elkies28.K28Z021.datum732.translatedRoot
  exponent := Elkies28.K28Z021.datum730.exponent
  root0 := Elkies28.K28Z021.datum730.root
  root1 := Elkies28.K28Z021.datum731.root
  root2 := Elkies28.K28Z021.datum732.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69147, by decide⟩ ⟨69148, by decide⟩ ⟨69149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145171) = [(69147, 2), (69148, 2), (69149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum730 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum731 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum732 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum730 (mem345 Elkies28.K28Z021.datum730 hm0) ⟨69147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum731 (mem345 Elkies28.K28Z021.datum731 hm1) ⟨69148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum732 (mem345 Elkies28.K28Z021.datum732 hm2) ⟨69149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145171

namespace Row145172
local instance : Fact (Nat.Prime 872863) := ⟨Elkies28.K28Z021.datum733.prime⟩
noncomputable def split : SplitData 872863 where
  t0 := Elkies28.K28Z021.datum733.translatedRoot
  t1 := Elkies28.K28Z021.datum734.translatedRoot
  t2 := Elkies28.K28Z021.datum735.translatedRoot
  exponent := Elkies28.K28Z021.datum733.exponent
  root0 := Elkies28.K28Z021.datum733.root
  root1 := Elkies28.K28Z021.datum734.root
  root2 := Elkies28.K28Z021.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69150, by decide⟩ ⟨69151, by decide⟩ ⟨69152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145172) = [(69150, 2), (69151, 2), (69152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum733 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum734 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum735 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum733 (mem345 Elkies28.K28Z021.datum733 hm0) ⟨69150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum734 (mem345 Elkies28.K28Z021.datum734 hm1) ⟨69151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum735 (mem345 Elkies28.K28Z021.datum735 hm2) ⟨69152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145172

namespace Row145173
local instance : Fact (Nat.Prime 872923) := ⟨Elkies28.K28Z021.datum736.prime⟩
noncomputable def split : SplitData 872923 where
  t0 := Elkies28.K28Z021.datum736.translatedRoot
  t1 := Elkies28.K28Z021.datum737.translatedRoot
  t2 := Elkies28.K28Z021.datum738.translatedRoot
  exponent := Elkies28.K28Z021.datum736.exponent
  root0 := Elkies28.K28Z021.datum736.root
  root1 := Elkies28.K28Z021.datum737.root
  root2 := Elkies28.K28Z021.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69153, by decide⟩ ⟨69154, by decide⟩ ⟨69155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145173) = [(69153, 2), (69154, 2), (69155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum736 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum737 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum738 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum736 (mem345 Elkies28.K28Z021.datum736 hm0) ⟨69153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum737 (mem345 Elkies28.K28Z021.datum737 hm1) ⟨69154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum738 (mem345 Elkies28.K28Z021.datum738 hm2) ⟨69155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145173

namespace Row145174
local instance : Fact (Nat.Prime 873109) := ⟨Elkies28.K28Z021.datum746.prime⟩
noncomputable def split : SplitData 873109 where
  t0 := Elkies28.K28Z021.datum746.translatedRoot
  t1 := Elkies28.K28Z021.datum747.translatedRoot
  t2 := Elkies28.K28Z021.datum748.translatedRoot
  exponent := Elkies28.K28Z021.datum746.exponent
  root0 := Elkies28.K28Z021.datum746.root
  root1 := Elkies28.K28Z021.datum747.root
  root2 := Elkies28.K28Z021.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69163, by decide⟩ ⟨69164, by decide⟩ ⟨69165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145174) = [(69163, 2), (69164, 2), (69165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum746 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum747 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum748 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum746 (mem345 Elkies28.K28Z021.datum746 hm0) ⟨69163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum747 (mem345 Elkies28.K28Z021.datum747 hm1) ⟨69164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum748 (mem345 Elkies28.K28Z021.datum748 hm2) ⟨69165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145174

namespace Row145175
local instance : Fact (Nat.Prime 873113) := ⟨Elkies28.K28Z021.datum749.prime⟩
noncomputable def split : SplitData 873113 where
  t0 := Elkies28.K28Z021.datum749.translatedRoot
  t1 := Elkies28.K28Z021.datum750.translatedRoot
  t2 := Elkies28.K28Z021.datum751.translatedRoot
  exponent := Elkies28.K28Z021.datum749.exponent
  root0 := Elkies28.K28Z021.datum749.root
  root1 := Elkies28.K28Z021.datum750.root
  root2 := Elkies28.K28Z021.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69166, by decide⟩ ⟨69167, by decide⟩ ⟨69168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145175) = [(69166, 2), (69167, 2), (69168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum749 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum750 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum751 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum749 (mem345 Elkies28.K28Z021.datum749 hm0) ⟨69166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum750 (mem345 Elkies28.K28Z021.datum750 hm1) ⟨69167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum751 (mem345 Elkies28.K28Z021.datum751 hm2) ⟨69168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145175

namespace Row145176
local instance : Fact (Nat.Prime 873121) := ⟨Elkies28.K28Z021.datum752.prime⟩
noncomputable def split : SplitData 873121 where
  t0 := Elkies28.K28Z021.datum752.translatedRoot
  t1 := Elkies28.K28Z021.datum753.translatedRoot
  t2 := Elkies28.K28Z021.datum754.translatedRoot
  exponent := Elkies28.K28Z021.datum752.exponent
  root0 := Elkies28.K28Z021.datum752.root
  root1 := Elkies28.K28Z021.datum753.root
  root2 := Elkies28.K28Z021.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69169, by decide⟩ ⟨69170, by decide⟩ ⟨69171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145176) = [(69169, 2), (69170, 2), (69171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum752 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum753 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum754 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum752 (mem345 Elkies28.K28Z021.datum752 hm0) ⟨69169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum753 (mem345 Elkies28.K28Z021.datum753 hm1) ⟨69170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum754 (mem345 Elkies28.K28Z021.datum754 hm2) ⟨69171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145176

namespace Row145177
local instance : Fact (Nat.Prime 873263) := ⟨Elkies28.K28Z021.datum759.prime⟩
noncomputable def split : SplitData 873263 where
  t0 := Elkies28.K28Z021.datum759.translatedRoot
  t1 := Elkies28.K28Z021.datum760.translatedRoot
  t2 := Elkies28.K28Z021.datum761.translatedRoot
  exponent := Elkies28.K28Z021.datum759.exponent
  root0 := Elkies28.K28Z021.datum759.root
  root1 := Elkies28.K28Z021.datum760.root
  root2 := Elkies28.K28Z021.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69176, by decide⟩ ⟨69177, by decide⟩ ⟨69178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145177) = [(69176, 2), (69177, 2), (69178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum759 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum760 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum761 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum759 (mem345 Elkies28.K28Z021.datum759 hm0) ⟨69176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum760 (mem345 Elkies28.K28Z021.datum760 hm1) ⟨69177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum761 (mem345 Elkies28.K28Z021.datum761 hm2) ⟨69178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145177

namespace Row145178
local instance : Fact (Nat.Prime 873293) := ⟨Elkies28.K28Z021.datum762.prime⟩
noncomputable def split : SplitData 873293 where
  t0 := Elkies28.K28Z021.datum762.translatedRoot
  t1 := Elkies28.K28Z021.datum763.translatedRoot
  t2 := Elkies28.K28Z021.datum764.translatedRoot
  exponent := Elkies28.K28Z021.datum762.exponent
  root0 := Elkies28.K28Z021.datum762.root
  root1 := Elkies28.K28Z021.datum763.root
  root2 := Elkies28.K28Z021.datum764.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69179, by decide⟩ ⟨69180, by decide⟩ ⟨69181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145178) = [(69179, 2), (69180, 2), (69181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum762 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum763 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum764 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum762 (mem345 Elkies28.K28Z021.datum762 hm0) ⟨69179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum763 (mem345 Elkies28.K28Z021.datum763 hm1) ⟨69180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum764 (mem345 Elkies28.K28Z021.datum764 hm2) ⟨69181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145178

namespace Row145179
local instance : Fact (Nat.Prime 873571) := ⟨Elkies28.K28Z021.datum776.prime⟩
noncomputable def split : SplitData 873571 where
  t0 := Elkies28.K28Z021.datum776.translatedRoot
  t1 := Elkies28.K28Z021.datum777.translatedRoot
  t2 := Elkies28.K28Z021.datum778.translatedRoot
  exponent := Elkies28.K28Z021.datum776.exponent
  root0 := Elkies28.K28Z021.datum776.root
  root1 := Elkies28.K28Z021.datum777.root
  root2 := Elkies28.K28Z021.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69193, by decide⟩ ⟨69194, by decide⟩ ⟨69195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145179) = [(69193, 2), (69194, 2), (69195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum776 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum777 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum778 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum776 (mem345 Elkies28.K28Z021.datum776 hm0) ⟨69193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum777 (mem345 Elkies28.K28Z021.datum777 hm1) ⟨69194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum778 (mem345 Elkies28.K28Z021.datum778 hm2) ⟨69195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145179

namespace Row145180
local instance : Fact (Nat.Prime 873617) := ⟨Elkies28.K28Z021.datum779.prime⟩
noncomputable def split : SplitData 873617 where
  t0 := Elkies28.K28Z021.datum779.translatedRoot
  t1 := Elkies28.K28Z021.datum780.translatedRoot
  t2 := Elkies28.K28Z021.datum781.translatedRoot
  exponent := Elkies28.K28Z021.datum779.exponent
  root0 := Elkies28.K28Z021.datum779.root
  root1 := Elkies28.K28Z021.datum780.root
  root2 := Elkies28.K28Z021.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69196, by decide⟩ ⟨69197, by decide⟩ ⟨69198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145180) = [(69196, 2), (69197, 2), (69198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum779 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum780 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum781 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum779 (mem345 Elkies28.K28Z021.datum779 hm0) ⟨69196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum780 (mem345 Elkies28.K28Z021.datum780 hm1) ⟨69197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum781 (mem345 Elkies28.K28Z021.datum781 hm2) ⟨69198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145180

namespace Row145181
local instance : Fact (Nat.Prime 873781) := ⟨Elkies28.K28Z021.datum792.prime⟩
noncomputable def split : SplitData 873781 where
  t0 := Elkies28.K28Z021.datum792.translatedRoot
  t1 := Elkies28.K28Z021.datum793.translatedRoot
  t2 := Elkies28.K28Z021.datum794.translatedRoot
  exponent := Elkies28.K28Z021.datum792.exponent
  root0 := Elkies28.K28Z021.datum792.root
  root1 := Elkies28.K28Z021.datum793.root
  root2 := Elkies28.K28Z021.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69209, by decide⟩ ⟨69210, by decide⟩ ⟨69211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145181) = [(69209, 2), (69210, 2), (69211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum792 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum793 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum794 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum792 (mem346 Elkies28.K28Z021.datum792 hm0) ⟨69209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum793 (mem346 Elkies28.K28Z021.datum793 hm1) ⟨69210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum794 (mem346 Elkies28.K28Z021.datum794 hm2) ⟨69211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145181

namespace Row145182
local instance : Fact (Nat.Prime 873877) := ⟨Elkies28.K28Z021.datum796.prime⟩
noncomputable def split : SplitData 873877 where
  t0 := Elkies28.K28Z021.datum796.translatedRoot
  t1 := Elkies28.K28Z021.datum797.translatedRoot
  t2 := Elkies28.K28Z021.datum798.translatedRoot
  exponent := Elkies28.K28Z021.datum796.exponent
  root0 := Elkies28.K28Z021.datum796.root
  root1 := Elkies28.K28Z021.datum797.root
  root2 := Elkies28.K28Z021.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69213, by decide⟩ ⟨69214, by decide⟩ ⟨69215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145182) = [(69213, 2), (69214, 2), (69215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum796 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum797 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum798 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum796 (mem346 Elkies28.K28Z021.datum796 hm0) ⟨69213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum797 (mem346 Elkies28.K28Z021.datum797 hm1) ⟨69214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum798 (mem346 Elkies28.K28Z021.datum798 hm2) ⟨69215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145182

namespace Row145183
local instance : Fact (Nat.Prime 873989) := ⟨Elkies28.K28Z021.datum801.prime⟩
noncomputable def split : SplitData 873989 where
  t0 := Elkies28.K28Z021.datum801.translatedRoot
  t1 := Elkies28.K28Z021.datum802.translatedRoot
  t2 := Elkies28.K28Z021.datum803.translatedRoot
  exponent := Elkies28.K28Z021.datum801.exponent
  root0 := Elkies28.K28Z021.datum801.root
  root1 := Elkies28.K28Z021.datum802.root
  root2 := Elkies28.K28Z021.datum803.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69218, by decide⟩ ⟨69219, by decide⟩ ⟨69220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145183) = [(69218, 2), (69219, 2), (69220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum801 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum802 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum803 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum801 (mem346 Elkies28.K28Z021.datum801 hm0) ⟨69218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum802 (mem346 Elkies28.K28Z021.datum802 hm1) ⟨69219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum803 (mem346 Elkies28.K28Z021.datum803 hm2) ⟨69220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145183

namespace Row145184
local instance : Fact (Nat.Prime 874099) := ⟨Elkies28.K28Z021.datum807.prime⟩
noncomputable def split : SplitData 874099 where
  t0 := Elkies28.K28Z021.datum807.translatedRoot
  t1 := Elkies28.K28Z021.datum808.translatedRoot
  t2 := Elkies28.K28Z021.datum809.translatedRoot
  exponent := Elkies28.K28Z021.datum807.exponent
  root0 := Elkies28.K28Z021.datum807.root
  root1 := Elkies28.K28Z021.datum808.root
  root2 := Elkies28.K28Z021.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69224, by decide⟩ ⟨69225, by decide⟩ ⟨69226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145184) = [(69224, 2), (69225, 2), (69226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum807 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum808 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum809 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum807 (mem346 Elkies28.K28Z021.datum807 hm0) ⟨69224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum808 (mem346 Elkies28.K28Z021.datum808 hm1) ⟨69225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum809 (mem346 Elkies28.K28Z021.datum809 hm2) ⟨69226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145184

namespace Row145185
local instance : Fact (Nat.Prime 874109) := ⟨Elkies28.K28Z021.datum811.prime⟩
noncomputable def split : SplitData 874109 where
  t0 := Elkies28.K28Z021.datum811.translatedRoot
  t1 := Elkies28.K28Z021.datum812.translatedRoot
  t2 := Elkies28.K28Z021.datum813.translatedRoot
  exponent := Elkies28.K28Z021.datum811.exponent
  root0 := Elkies28.K28Z021.datum811.root
  root1 := Elkies28.K28Z021.datum812.root
  root2 := Elkies28.K28Z021.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69228, by decide⟩ ⟨69229, by decide⟩ ⟨69230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145185) = [(69228, 2), (69229, 2), (69230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum811 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum812 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum813 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum811 (mem346 Elkies28.K28Z021.datum811 hm0) ⟨69228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum812 (mem346 Elkies28.K28Z021.datum812 hm1) ⟨69229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum813 (mem346 Elkies28.K28Z021.datum813 hm2) ⟨69230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145185

namespace Row145186
local instance : Fact (Nat.Prime 874271) := ⟨Elkies28.K28Z021.datum822.prime⟩
noncomputable def split : SplitData 874271 where
  t0 := Elkies28.K28Z021.datum822.translatedRoot
  t1 := Elkies28.K28Z021.datum823.translatedRoot
  t2 := Elkies28.K28Z021.datum824.translatedRoot
  exponent := Elkies28.K28Z021.datum822.exponent
  root0 := Elkies28.K28Z021.datum822.root
  root1 := Elkies28.K28Z021.datum823.root
  root2 := Elkies28.K28Z021.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69239, by decide⟩ ⟨69240, by decide⟩ ⟨69241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145186) = [(69239, 2), (69240, 2), (69241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum822 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum823 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum824 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum822 (mem346 Elkies28.K28Z021.datum822 hm0) ⟨69239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum823 (mem346 Elkies28.K28Z021.datum823 hm1) ⟨69240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum824 (mem346 Elkies28.K28Z021.datum824 hm2) ⟨69241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145186

namespace Row145187
local instance : Fact (Nat.Prime 874277) := ⟨Elkies28.K28Z021.datum825.prime⟩
noncomputable def split : SplitData 874277 where
  t0 := Elkies28.K28Z021.datum825.translatedRoot
  t1 := Elkies28.K28Z021.datum826.translatedRoot
  t2 := Elkies28.K28Z021.datum827.translatedRoot
  exponent := Elkies28.K28Z021.datum825.exponent
  root0 := Elkies28.K28Z021.datum825.root
  root1 := Elkies28.K28Z021.datum826.root
  root2 := Elkies28.K28Z021.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69242, by decide⟩ ⟨69243, by decide⟩ ⟨69244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145187) = [(69242, 2), (69243, 2), (69244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum825 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum826 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum827 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum825 (mem346 Elkies28.K28Z021.datum825 hm0) ⟨69242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum826 (mem346 Elkies28.K28Z021.datum826 hm1) ⟨69243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum827 (mem346 Elkies28.K28Z021.datum827 hm2) ⟨69244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145187

namespace Row145188
local instance : Fact (Nat.Prime 874301) := ⟨Elkies28.K28Z021.datum828.prime⟩
noncomputable def split : SplitData 874301 where
  t0 := Elkies28.K28Z021.datum828.translatedRoot
  t1 := Elkies28.K28Z021.datum829.translatedRoot
  t2 := Elkies28.K28Z021.datum830.translatedRoot
  exponent := Elkies28.K28Z021.datum828.exponent
  root0 := Elkies28.K28Z021.datum828.root
  root1 := Elkies28.K28Z021.datum829.root
  root2 := Elkies28.K28Z021.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69245, by decide⟩ ⟨69246, by decide⟩ ⟨69247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145188) = [(69245, 2), (69246, 2), (69247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum828 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum829 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum830 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum828 (mem346 Elkies28.K28Z021.datum828 hm0) ⟨69245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum829 (mem346 Elkies28.K28Z021.datum829 hm1) ⟨69246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum830 (mem346 Elkies28.K28Z021.datum830 hm2) ⟨69247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145188

namespace Row145189
local instance : Fact (Nat.Prime 874303) := ⟨Elkies28.K28Z021.datum831.prime⟩
noncomputable def split : SplitData 874303 where
  t0 := Elkies28.K28Z021.datum831.translatedRoot
  t1 := Elkies28.K28Z021.datum832.translatedRoot
  t2 := Elkies28.K28Z021.datum833.translatedRoot
  exponent := Elkies28.K28Z021.datum831.exponent
  root0 := Elkies28.K28Z021.datum831.root
  root1 := Elkies28.K28Z021.datum832.root
  root2 := Elkies28.K28Z021.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69248, by decide⟩ ⟨69249, by decide⟩ ⟨69250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145189) = [(69248, 2), (69249, 2), (69250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum831 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum832 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum833 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum831 (mem346 Elkies28.K28Z021.datum831 hm0) ⟨69248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum832 (mem346 Elkies28.K28Z021.datum832 hm1) ⟨69249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum833 (mem346 Elkies28.K28Z021.datum833 hm2) ⟨69250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145189

namespace Row145190
local instance : Fact (Nat.Prime 874597) := ⟨Elkies28.K28Z021.datum845.prime⟩
noncomputable def split : SplitData 874597 where
  t0 := Elkies28.K28Z021.datum845.translatedRoot
  t1 := Elkies28.K28Z021.datum846.translatedRoot
  t2 := Elkies28.K28Z021.datum847.translatedRoot
  exponent := Elkies28.K28Z021.datum845.exponent
  root0 := Elkies28.K28Z021.datum845.root
  root1 := Elkies28.K28Z021.datum846.root
  root2 := Elkies28.K28Z021.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69262, by decide⟩ ⟨69263, by decide⟩ ⟨69264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145190) = [(69262, 2), (69263, 2), (69264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum845 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum846 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum847 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum845 (mem346 Elkies28.K28Z021.datum845 hm0) ⟨69262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum846 (mem346 Elkies28.K28Z021.datum846 hm1) ⟨69263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum847 (mem346 Elkies28.K28Z021.datum847 hm2) ⟨69264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145190

namespace Row145191
local instance : Fact (Nat.Prime 874739) := ⟨Elkies28.K28Z021.datum854.prime⟩
noncomputable def split : SplitData 874739 where
  t0 := Elkies28.K28Z021.datum854.translatedRoot
  t1 := Elkies28.K28Z021.datum855.translatedRoot
  t2 := Elkies28.K28Z021.datum856.translatedRoot
  exponent := Elkies28.K28Z021.datum854.exponent
  root0 := Elkies28.K28Z021.datum854.root
  root1 := Elkies28.K28Z021.datum855.root
  root2 := Elkies28.K28Z021.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69271, by decide⟩ ⟨69272, by decide⟩ ⟨69273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145191) = [(69271, 2), (69272, 2), (69273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum854 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum855 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum856 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum854 (mem346 Elkies28.K28Z021.datum854 hm0) ⟨69271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum855 (mem346 Elkies28.K28Z021.datum855 hm1) ⟨69272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum856 (mem346 Elkies28.K28Z021.datum856 hm2) ⟨69273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145191

namespace Row145192
local instance : Fact (Nat.Prime 874771) := ⟨Elkies28.K28Z021.datum858.prime⟩
noncomputable def split : SplitData 874771 where
  t0 := Elkies28.K28Z021.datum858.translatedRoot
  t1 := Elkies28.K28Z021.datum859.translatedRoot
  t2 := Elkies28.K28Z021.datum860.translatedRoot
  exponent := Elkies28.K28Z021.datum858.exponent
  root0 := Elkies28.K28Z021.datum858.root
  root1 := Elkies28.K28Z021.datum859.root
  root2 := Elkies28.K28Z021.datum860.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69275, by decide⟩ ⟨69276, by decide⟩ ⟨69277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145192) = [(69275, 2), (69276, 2), (69277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum858 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum859 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum860 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum858 (mem346 Elkies28.K28Z021.datum858 hm0) ⟨69275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum859 (mem346 Elkies28.K28Z021.datum859 hm1) ⟨69276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum860 (mem346 Elkies28.K28Z021.datum860 hm2) ⟨69277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145192

namespace Row145193
local instance : Fact (Nat.Prime 874799) := ⟨Elkies28.K28Z021.datum861.prime⟩
noncomputable def split : SplitData 874799 where
  t0 := Elkies28.K28Z021.datum861.translatedRoot
  t1 := Elkies28.K28Z021.datum862.translatedRoot
  t2 := Elkies28.K28Z021.datum863.translatedRoot
  exponent := Elkies28.K28Z021.datum861.exponent
  root0 := Elkies28.K28Z021.datum861.root
  root1 := Elkies28.K28Z021.datum862.root
  root2 := Elkies28.K28Z021.datum863.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69278, by decide⟩ ⟨69279, by decide⟩ ⟨69280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145193) = [(69278, 2), (69279, 2), (69280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum861 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum862 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum863 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum861 (mem346 Elkies28.K28Z021.datum861 hm0) ⟨69278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum862 (mem346 Elkies28.K28Z021.datum862 hm1) ⟨69279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum863 (mem346 Elkies28.K28Z021.datum863 hm2) ⟨69280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145193

namespace Row145194
local instance : Fact (Nat.Prime 874891) := ⟨Elkies28.K28Z021.datum869.prime⟩
noncomputable def split : SplitData 874891 where
  t0 := Elkies28.K28Z021.datum869.translatedRoot
  t1 := Elkies28.K28Z021.datum870.translatedRoot
  t2 := Elkies28.K28Z021.datum871.translatedRoot
  exponent := Elkies28.K28Z021.datum869.exponent
  root0 := Elkies28.K28Z021.datum869.root
  root1 := Elkies28.K28Z021.datum870.root
  root2 := Elkies28.K28Z021.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69286, by decide⟩ ⟨69287, by decide⟩ ⟨69288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145194) = [(69286, 2), (69287, 2), (69288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum869 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum870 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum871 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum869 (mem346 Elkies28.K28Z021.datum869 hm0) ⟨69286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum870 (mem346 Elkies28.K28Z021.datum870 hm1) ⟨69287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum871 (mem346 Elkies28.K28Z021.datum871 hm2) ⟨69288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145194

namespace Row145195
local instance : Fact (Nat.Prime 874957) := ⟨Elkies28.K28Z021.datum872.prime⟩
noncomputable def split : SplitData 874957 where
  t0 := Elkies28.K28Z021.datum872.translatedRoot
  t1 := Elkies28.K28Z021.datum873.translatedRoot
  t2 := Elkies28.K28Z021.datum874.translatedRoot
  exponent := Elkies28.K28Z021.datum872.exponent
  root0 := Elkies28.K28Z021.datum872.root
  root1 := Elkies28.K28Z021.datum873.root
  root2 := Elkies28.K28Z021.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69289, by decide⟩ ⟨69290, by decide⟩ ⟨69291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145195) = [(69289, 2), (69290, 2), (69291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum872 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum873 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum874 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum872 (mem346 Elkies28.K28Z021.datum872 hm0) ⟨69289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum873 (mem346 Elkies28.K28Z021.datum873 hm1) ⟨69290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum874 (mem346 Elkies28.K28Z021.datum874 hm2) ⟨69291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145195

namespace Row145196
local instance : Fact (Nat.Prime 875107) := ⟨Elkies28.K28Z021.datum876.prime⟩
noncomputable def split : SplitData 875107 where
  t0 := Elkies28.K28Z021.datum876.translatedRoot
  t1 := Elkies28.K28Z021.datum877.translatedRoot
  t2 := Elkies28.K28Z021.datum878.translatedRoot
  exponent := Elkies28.K28Z021.datum876.exponent
  root0 := Elkies28.K28Z021.datum876.root
  root1 := Elkies28.K28Z021.datum877.root
  root2 := Elkies28.K28Z021.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69293, by decide⟩ ⟨69294, by decide⟩ ⟨69295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145196) = [(69293, 2), (69294, 2), (69295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum876 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum877 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum878 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum876 (mem346 Elkies28.K28Z021.datum876 hm0) ⟨69293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum877 (mem346 Elkies28.K28Z021.datum877 hm1) ⟨69294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum878 (mem346 Elkies28.K28Z021.datum878 hm2) ⟨69295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145196

namespace Row145197
local instance : Fact (Nat.Prime 875233) := ⟨Elkies28.K28Z021.datum885.prime⟩
noncomputable def split : SplitData 875233 where
  t0 := Elkies28.K28Z021.datum885.translatedRoot
  t1 := Elkies28.K28Z021.datum886.translatedRoot
  t2 := Elkies28.K28Z021.datum887.translatedRoot
  exponent := Elkies28.K28Z021.datum885.exponent
  root0 := Elkies28.K28Z021.datum885.root
  root1 := Elkies28.K28Z021.datum886.root
  root2 := Elkies28.K28Z021.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69302, by decide⟩ ⟨69303, by decide⟩ ⟨69304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145197) = [(69302, 2), (69303, 2), (69304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum885 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum886 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum887 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum885 (mem346 Elkies28.K28Z021.datum885 hm0) ⟨69302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum886 (mem346 Elkies28.K28Z021.datum886 hm1) ⟨69303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum887 (mem346 Elkies28.K28Z021.datum887 hm2) ⟨69304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145197

namespace Row145198
local instance : Fact (Nat.Prime 875261) := ⟨Elkies28.K28Z021.datum890.prime⟩
noncomputable def split : SplitData 875261 where
  t0 := Elkies28.K28Z021.datum890.translatedRoot
  t1 := Elkies28.K28Z021.datum891.translatedRoot
  t2 := Elkies28.K28Z021.datum892.translatedRoot
  exponent := Elkies28.K28Z021.datum890.exponent
  root0 := Elkies28.K28Z021.datum890.root
  root1 := Elkies28.K28Z021.datum891.root
  root2 := Elkies28.K28Z021.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69307, by decide⟩ ⟨69308, by decide⟩ ⟨69309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145198) = [(69307, 2), (69308, 2), (69309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum890 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum891 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum892 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum890 (mem346 Elkies28.K28Z021.datum890 hm0) ⟨69307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum891 (mem346 Elkies28.K28Z021.datum891 hm1) ⟨69308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum892 (mem346 Elkies28.K28Z021.datum892 hm2) ⟨69309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145198

namespace Row145199
local instance : Fact (Nat.Prime 875363) := ⟨Elkies28.K28Z021.datum897.prime⟩
noncomputable def split : SplitData 875363 where
  t0 := Elkies28.K28Z021.datum897.translatedRoot
  t1 := Elkies28.K28Z021.datum898.translatedRoot
  t2 := Elkies28.K28Z021.datum899.translatedRoot
  exponent := Elkies28.K28Z021.datum897.exponent
  root0 := Elkies28.K28Z021.datum897.root
  root1 := Elkies28.K28Z021.datum898.root
  root2 := Elkies28.K28Z021.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69314, by decide⟩ ⟨69315, by decide⟩ ⟨69316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145199) = [(69314, 2), (69315, 2), (69316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum897 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum898 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum899 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum897 (mem346 Elkies28.K28Z021.datum897 hm0) ⟨69314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum898 (mem346 Elkies28.K28Z021.datum898 hm1) ⟨69315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum899 (mem346 Elkies28.K28Z021.datum899 hm2) ⟨69316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145199

namespace Row145200
local instance : Fact (Nat.Prime 875443) := ⟨Elkies28.K28Z021.datum906.prime⟩
noncomputable def split : SplitData 875443 where
  t0 := Elkies28.K28Z021.datum906.translatedRoot
  t1 := Elkies28.K28Z021.datum907.translatedRoot
  t2 := Elkies28.K28Z021.datum908.translatedRoot
  exponent := Elkies28.K28Z021.datum906.exponent
  root0 := Elkies28.K28Z021.datum906.root
  root1 := Elkies28.K28Z021.datum907.root
  root2 := Elkies28.K28Z021.datum908.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69323, by decide⟩ ⟨69324, by decide⟩ ⟨69325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145200) = [(69323, 2), (69324, 2), (69325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum906 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum907 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum908 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum906 (mem346 Elkies28.K28Z021.datum906 hm0) ⟨69323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum907 (mem346 Elkies28.K28Z021.datum907 hm1) ⟨69324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum908 (mem346 Elkies28.K28Z021.datum908 hm2) ⟨69325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145200

namespace Row145201
local instance : Fact (Nat.Prime 875503) := ⟨Elkies28.K28Z021.datum911.prime⟩
noncomputable def split : SplitData 875503 where
  t0 := Elkies28.K28Z021.datum911.translatedRoot
  t1 := Elkies28.K28Z021.datum912.translatedRoot
  t2 := Elkies28.K28Z021.datum913.translatedRoot
  exponent := Elkies28.K28Z021.datum911.exponent
  root0 := Elkies28.K28Z021.datum911.root
  root1 := Elkies28.K28Z021.datum912.root
  root2 := Elkies28.K28Z021.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69328, by decide⟩ ⟨69329, by decide⟩ ⟨69330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145201) = [(69328, 2), (69329, 2), (69330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum911 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum912 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum913 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum911 (mem346 Elkies28.K28Z021.datum911 hm0) ⟨69328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum912 (mem346 Elkies28.K28Z021.datum912 hm1) ⟨69329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum913 (mem346 Elkies28.K28Z021.datum913 hm2) ⟨69330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145201

namespace Row145202
local instance : Fact (Nat.Prime 875543) := ⟨Elkies28.K28Z021.datum915.prime⟩
noncomputable def split : SplitData 875543 where
  t0 := Elkies28.K28Z021.datum915.translatedRoot
  t1 := Elkies28.K28Z021.datum916.translatedRoot
  t2 := Elkies28.K28Z021.datum917.translatedRoot
  exponent := Elkies28.K28Z021.datum915.exponent
  root0 := Elkies28.K28Z021.datum915.root
  root1 := Elkies28.K28Z021.datum916.root
  root2 := Elkies28.K28Z021.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69332, by decide⟩ ⟨69333, by decide⟩ ⟨69334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145202) = [(69332, 2), (69333, 2), (69334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum915 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum916 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum917 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum915 (mem346 Elkies28.K28Z021.datum915 hm0) ⟨69332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum916 (mem346 Elkies28.K28Z021.datum916 hm1) ⟨69333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum917 (mem346 Elkies28.K28Z021.datum917 hm2) ⟨69334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145202

namespace Row145203
local instance : Fact (Nat.Prime 875621) := ⟨Elkies28.K28Z021.datum920.prime⟩
noncomputable def split : SplitData 875621 where
  t0 := Elkies28.K28Z021.datum920.translatedRoot
  t1 := Elkies28.K28Z021.datum921.translatedRoot
  t2 := Elkies28.K28Z021.datum922.translatedRoot
  exponent := Elkies28.K28Z021.datum920.exponent
  root0 := Elkies28.K28Z021.datum920.root
  root1 := Elkies28.K28Z021.datum921.root
  root2 := Elkies28.K28Z021.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69337, by decide⟩ ⟨69338, by decide⟩ ⟨69339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145203) = [(69337, 2), (69338, 2), (69339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum920 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum921 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum922 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum920 (mem346 Elkies28.K28Z021.datum920 hm0) ⟨69337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum921 (mem346 Elkies28.K28Z021.datum921 hm1) ⟨69338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum922 (mem346 Elkies28.K28Z021.datum922 hm2) ⟨69339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145203

namespace Row145204
local instance : Fact (Nat.Prime 875629) := ⟨Elkies28.K28Z021.datum923.prime⟩
noncomputable def split : SplitData 875629 where
  t0 := Elkies28.K28Z021.datum923.translatedRoot
  t1 := Elkies28.K28Z021.datum924.translatedRoot
  t2 := Elkies28.K28Z021.datum925.translatedRoot
  exponent := Elkies28.K28Z021.datum923.exponent
  root0 := Elkies28.K28Z021.datum923.root
  root1 := Elkies28.K28Z021.datum924.root
  root2 := Elkies28.K28Z021.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69340, by decide⟩ ⟨69341, by decide⟩ ⟨69342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145204) = [(69340, 2), (69341, 2), (69342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum923 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum924 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum925 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum923 (mem346 Elkies28.K28Z021.datum923 hm0) ⟨69340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum924 (mem346 Elkies28.K28Z021.datum924 hm1) ⟨69341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum925 (mem346 Elkies28.K28Z021.datum925 hm2) ⟨69342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145204

namespace Row145205
local instance : Fact (Nat.Prime 875681) := ⟨Elkies28.K28Z021.datum928.prime⟩
noncomputable def split : SplitData 875681 where
  t0 := Elkies28.K28Z021.datum928.translatedRoot
  t1 := Elkies28.K28Z021.datum929.translatedRoot
  t2 := Elkies28.K28Z021.datum930.translatedRoot
  exponent := Elkies28.K28Z021.datum928.exponent
  root0 := Elkies28.K28Z021.datum928.root
  root1 := Elkies28.K28Z021.datum929.root
  root2 := Elkies28.K28Z021.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69345, by decide⟩ ⟨69346, by decide⟩ ⟨69347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145205) = [(69345, 2), (69346, 2), (69347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum928 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum929 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum930 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum928 (mem346 Elkies28.K28Z021.datum928 hm0) ⟨69345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum929 (mem346 Elkies28.K28Z021.datum929 hm1) ⟨69346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum930 (mem346 Elkies28.K28Z021.datum930 hm2) ⟨69347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145205

namespace Row145206
local instance : Fact (Nat.Prime 875851) := ⟨Elkies28.K28Z021.datum940.prime⟩
noncomputable def split : SplitData 875851 where
  t0 := Elkies28.K28Z021.datum940.translatedRoot
  t1 := Elkies28.K28Z021.datum941.translatedRoot
  t2 := Elkies28.K28Z021.datum942.translatedRoot
  exponent := Elkies28.K28Z021.datum940.exponent
  root0 := Elkies28.K28Z021.datum940.root
  root1 := Elkies28.K28Z021.datum941.root
  root2 := Elkies28.K28Z021.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69357, by decide⟩ ⟨69358, by decide⟩ ⟨69359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145206) = [(69357, 2), (69358, 2), (69359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum940 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum941 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum942 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum940 (mem346 Elkies28.K28Z021.datum940 hm0) ⟨69357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum941 (mem346 Elkies28.K28Z021.datum941 hm1) ⟨69358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum942 (mem346 Elkies28.K28Z021.datum942 hm2) ⟨69359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145206

namespace Row145207
local instance : Fact (Nat.Prime 875929) := ⟨Elkies28.K28Z021.datum945.prime⟩
noncomputable def split : SplitData 875929 where
  t0 := Elkies28.K28Z021.datum945.translatedRoot
  t1 := Elkies28.K28Z021.datum946.translatedRoot
  t2 := Elkies28.K28Z021.datum947.translatedRoot
  exponent := Elkies28.K28Z021.datum945.exponent
  root0 := Elkies28.K28Z021.datum945.root
  root1 := Elkies28.K28Z021.datum946.root
  root2 := Elkies28.K28Z021.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69362, by decide⟩ ⟨69363, by decide⟩ ⟨69364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145207) = [(69362, 2), (69363, 2), (69364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum945 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum946 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum947 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum945 (mem346 Elkies28.K28Z021.datum945 hm0) ⟨69362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum946 (mem346 Elkies28.K28Z021.datum946 hm1) ⟨69363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum947 (mem346 Elkies28.K28Z021.datum947 hm2) ⟨69364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145207

namespace Row145208
local instance : Fact (Nat.Prime 875981) := ⟨Elkies28.K28Z021.datum951.prime⟩
noncomputable def split : SplitData 875981 where
  t0 := Elkies28.K28Z021.datum951.translatedRoot
  t1 := Elkies28.K28Z021.datum952.translatedRoot
  t2 := Elkies28.K28Z021.datum953.translatedRoot
  exponent := Elkies28.K28Z021.datum951.exponent
  root0 := Elkies28.K28Z021.datum951.root
  root1 := Elkies28.K28Z021.datum952.root
  root2 := Elkies28.K28Z021.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69368, by decide⟩ ⟨69369, by decide⟩ ⟨69370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145208) = [(69368, 2), (69369, 2), (69370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum951 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum952 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum953 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum951 (mem346 Elkies28.K28Z021.datum951 hm0) ⟨69368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum952 (mem346 Elkies28.K28Z021.datum952 hm1) ⟨69369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum953 (mem346 Elkies28.K28Z021.datum953 hm2) ⟨69370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145208

namespace Row145209
local instance : Fact (Nat.Prime 876077) := ⟨Elkies28.K28Z021.datum957.prime⟩
noncomputable def split : SplitData 876077 where
  t0 := Elkies28.K28Z021.datum957.translatedRoot
  t1 := Elkies28.K28Z021.datum958.translatedRoot
  t2 := Elkies28.K28Z021.datum959.translatedRoot
  exponent := Elkies28.K28Z021.datum957.exponent
  root0 := Elkies28.K28Z021.datum957.root
  root1 := Elkies28.K28Z021.datum958.root
  root2 := Elkies28.K28Z021.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69374, by decide⟩ ⟨69375, by decide⟩ ⟨69376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145209) = [(69374, 2), (69375, 2), (69376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum957 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum958 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum959 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum957 (mem346 Elkies28.K28Z021.datum957 hm0) ⟨69374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum958 (mem346 Elkies28.K28Z021.datum958 hm1) ⟨69375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum959 (mem346 Elkies28.K28Z021.datum959 hm2) ⟨69376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145209

namespace Row145210
local instance : Fact (Nat.Prime 876263) := ⟨Elkies28.K28Z021.datum969.prime⟩
noncomputable def split : SplitData 876263 where
  t0 := Elkies28.K28Z021.datum969.translatedRoot
  t1 := Elkies28.K28Z021.datum970.translatedRoot
  t2 := Elkies28.K28Z021.datum971.translatedRoot
  exponent := Elkies28.K28Z021.datum969.exponent
  root0 := Elkies28.K28Z021.datum969.root
  root1 := Elkies28.K28Z021.datum970.root
  root2 := Elkies28.K28Z021.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69386, by decide⟩ ⟨69387, by decide⟩ ⟨69388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145210) = [(69386, 2), (69387, 2), (69388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum969 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum970 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum971 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum969 (mem346 Elkies28.K28Z021.datum969 hm0) ⟨69386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum970 (mem346 Elkies28.K28Z021.datum970 hm1) ⟨69387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum971 (mem346 Elkies28.K28Z021.datum971 hm2) ⟨69388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145210

namespace Row145211
local instance : Fact (Nat.Prime 876287) := ⟨Elkies28.K28Z021.datum972.prime⟩
noncomputable def split : SplitData 876287 where
  t0 := Elkies28.K28Z021.datum972.translatedRoot
  t1 := Elkies28.K28Z021.datum973.translatedRoot
  t2 := Elkies28.K28Z021.datum974.translatedRoot
  exponent := Elkies28.K28Z021.datum972.exponent
  root0 := Elkies28.K28Z021.datum972.root
  root1 := Elkies28.K28Z021.datum973.root
  root2 := Elkies28.K28Z021.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69389, by decide⟩ ⟨69390, by decide⟩ ⟨69391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145211) = [(69389, 2), (69390, 2), (69391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum972 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum973 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum974 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum972 (mem346 Elkies28.K28Z021.datum972 hm0) ⟨69389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum973 (mem346 Elkies28.K28Z021.datum973 hm1) ⟨69390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum974 (mem346 Elkies28.K28Z021.datum974 hm2) ⟨69391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145211

namespace Row145212
local instance : Fact (Nat.Prime 876311) := ⟨Elkies28.K28Z021.datum977.prime⟩
noncomputable def split : SplitData 876311 where
  t0 := Elkies28.K28Z021.datum977.translatedRoot
  t1 := Elkies28.K28Z021.datum978.translatedRoot
  t2 := Elkies28.K28Z021.datum979.translatedRoot
  exponent := Elkies28.K28Z021.datum977.exponent
  root0 := Elkies28.K28Z021.datum977.root
  root1 := Elkies28.K28Z021.datum978.root
  root2 := Elkies28.K28Z021.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69394, by decide⟩ ⟨69395, by decide⟩ ⟨69396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145212) = [(69394, 2), (69395, 2), (69396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum977 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum978 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum979 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum977 (mem346 Elkies28.K28Z021.datum977 hm0) ⟨69394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum978 (mem346 Elkies28.K28Z021.datum978 hm1) ⟨69395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum979 (mem346 Elkies28.K28Z021.datum979 hm2) ⟨69396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145212

namespace Row145213
local instance : Fact (Nat.Prime 876341) := ⟨Elkies28.K28Z021.datum981.prime⟩
noncomputable def split : SplitData 876341 where
  t0 := Elkies28.K28Z021.datum981.translatedRoot
  t1 := Elkies28.K28Z021.datum982.translatedRoot
  t2 := Elkies28.K28Z021.datum983.translatedRoot
  exponent := Elkies28.K28Z021.datum981.exponent
  root0 := Elkies28.K28Z021.datum981.root
  root1 := Elkies28.K28Z021.datum982.root
  root2 := Elkies28.K28Z021.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69398, by decide⟩ ⟨69399, by decide⟩ ⟨69400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145213) = [(69398, 2), (69399, 2), (69400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum981 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum982 ∈ Elkies28.K28C346.rawData := by simp [Elkies28.K28C346.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum983 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum981 (mem346 Elkies28.K28Z021.datum981 hm0) ⟨69398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum982 (mem346 Elkies28.K28Z021.datum982 hm1) ⟨69399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum983 (mem347 Elkies28.K28Z021.datum983 hm2) ⟨69400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145213

namespace Row145214
local instance : Fact (Nat.Prime 876433) := ⟨Elkies28.K28Z021.datum984.prime⟩
noncomputable def split : SplitData 876433 where
  t0 := Elkies28.K28Z021.datum984.translatedRoot
  t1 := Elkies28.K28Z021.datum985.translatedRoot
  t2 := Elkies28.K28Z021.datum986.translatedRoot
  exponent := Elkies28.K28Z021.datum984.exponent
  root0 := Elkies28.K28Z021.datum984.root
  root1 := Elkies28.K28Z021.datum985.root
  root2 := Elkies28.K28Z021.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69401, by decide⟩ ⟨69402, by decide⟩ ⟨69403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145214) = [(69401, 2), (69402, 2), (69403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum984 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum985 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum986 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum984 (mem347 Elkies28.K28Z021.datum984 hm0) ⟨69401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum985 (mem347 Elkies28.K28Z021.datum985 hm1) ⟨69402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum986 (mem347 Elkies28.K28Z021.datum986 hm2) ⟨69403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145214

namespace Row145215
local instance : Fact (Nat.Prime 876593) := ⟨Elkies28.K28Z021.datum994.prime⟩
noncomputable def split : SplitData 876593 where
  t0 := Elkies28.K28Z021.datum994.translatedRoot
  t1 := Elkies28.K28Z021.datum995.translatedRoot
  t2 := Elkies28.K28Z021.datum996.translatedRoot
  exponent := Elkies28.K28Z021.datum994.exponent
  root0 := Elkies28.K28Z021.datum994.root
  root1 := Elkies28.K28Z021.datum995.root
  root2 := Elkies28.K28Z021.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69411, by decide⟩ ⟨69412, by decide⟩ ⟨69413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145215) = [(69411, 2), (69412, 2), (69413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum994 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum995 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum996 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum994 (mem347 Elkies28.K28Z021.datum994 hm0) ⟨69411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum995 (mem347 Elkies28.K28Z021.datum995 hm1) ⟨69412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum996 (mem347 Elkies28.K28Z021.datum996 hm2) ⟨69413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145215

namespace Row145216
local instance : Fact (Nat.Prime 876731) := ⟨Elkies28.K28Z022.datum004.prime⟩
noncomputable def split : SplitData 876731 where
  t0 := Elkies28.K28Z022.datum004.translatedRoot
  t1 := Elkies28.K28Z022.datum005.translatedRoot
  t2 := Elkies28.K28Z022.datum006.translatedRoot
  exponent := Elkies28.K28Z022.datum004.exponent
  root0 := Elkies28.K28Z022.datum004.root
  root1 := Elkies28.K28Z022.datum005.root
  root2 := Elkies28.K28Z022.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69421, by decide⟩ ⟨69422, by decide⟩ ⟨69423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145216) = [(69421, 2), (69422, 2), (69423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum004 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum005 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum006 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum004 (mem347 Elkies28.K28Z022.datum004 hm0) ⟨69421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum005 (mem347 Elkies28.K28Z022.datum005 hm1) ⟨69422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum006 (mem347 Elkies28.K28Z022.datum006 hm2) ⟨69423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145216

namespace Row145217
local instance : Fact (Nat.Prime 876787) := ⟨Elkies28.K28Z022.datum011.prime⟩
noncomputable def split : SplitData 876787 where
  t0 := Elkies28.K28Z022.datum011.translatedRoot
  t1 := Elkies28.K28Z022.datum012.translatedRoot
  t2 := Elkies28.K28Z022.datum013.translatedRoot
  exponent := Elkies28.K28Z022.datum011.exponent
  root0 := Elkies28.K28Z022.datum011.root
  root1 := Elkies28.K28Z022.datum012.root
  root2 := Elkies28.K28Z022.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69428, by decide⟩ ⟨69429, by decide⟩ ⟨69430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145217) = [(69428, 2), (69429, 2), (69430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum011 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum012 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum013 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum011 (mem347 Elkies28.K28Z022.datum011 hm0) ⟨69428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum012 (mem347 Elkies28.K28Z022.datum012 hm1) ⟨69429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum013 (mem347 Elkies28.K28Z022.datum013 hm2) ⟨69430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145217

namespace Row145218
local instance : Fact (Nat.Prime 876913) := ⟨Elkies28.K28Z022.datum018.prime⟩
noncomputable def split : SplitData 876913 where
  t0 := Elkies28.K28Z022.datum018.translatedRoot
  t1 := Elkies28.K28Z022.datum019.translatedRoot
  t2 := Elkies28.K28Z022.datum020.translatedRoot
  exponent := Elkies28.K28Z022.datum018.exponent
  root0 := Elkies28.K28Z022.datum018.root
  root1 := Elkies28.K28Z022.datum019.root
  root2 := Elkies28.K28Z022.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69435, by decide⟩ ⟨69436, by decide⟩ ⟨69437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145218) = [(69435, 2), (69436, 2), (69437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum018 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum019 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum020 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum018 (mem347 Elkies28.K28Z022.datum018 hm0) ⟨69435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum019 (mem347 Elkies28.K28Z022.datum019 hm1) ⟨69436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum020 (mem347 Elkies28.K28Z022.datum020 hm2) ⟨69437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145218

namespace Row145219
local instance : Fact (Nat.Prime 877109) := ⟨Elkies28.K28Z022.datum027.prime⟩
noncomputable def split : SplitData 877109 where
  t0 := Elkies28.K28Z022.datum027.translatedRoot
  t1 := Elkies28.K28Z022.datum028.translatedRoot
  t2 := Elkies28.K28Z022.datum029.translatedRoot
  exponent := Elkies28.K28Z022.datum027.exponent
  root0 := Elkies28.K28Z022.datum027.root
  root1 := Elkies28.K28Z022.datum028.root
  root2 := Elkies28.K28Z022.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69444, by decide⟩ ⟨69445, by decide⟩ ⟨69446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145219) = [(69444, 2), (69445, 2), (69446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum027 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum028 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum029 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum027 (mem347 Elkies28.K28Z022.datum027 hm0) ⟨69444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum028 (mem347 Elkies28.K28Z022.datum028 hm1) ⟨69445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum029 (mem347 Elkies28.K28Z022.datum029 hm2) ⟨69446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145219

namespace Row145220
local instance : Fact (Nat.Prime 877111) := ⟨Elkies28.K28Z022.datum030.prime⟩
noncomputable def split : SplitData 877111 where
  t0 := Elkies28.K28Z022.datum030.translatedRoot
  t1 := Elkies28.K28Z022.datum031.translatedRoot
  t2 := Elkies28.K28Z022.datum032.translatedRoot
  exponent := Elkies28.K28Z022.datum030.exponent
  root0 := Elkies28.K28Z022.datum030.root
  root1 := Elkies28.K28Z022.datum031.root
  root2 := Elkies28.K28Z022.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69447, by decide⟩ ⟨69448, by decide⟩ ⟨69449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145220) = [(69447, 2), (69448, 2), (69449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum030 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum031 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum032 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum030 (mem347 Elkies28.K28Z022.datum030 hm0) ⟨69447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum031 (mem347 Elkies28.K28Z022.datum031 hm1) ⟨69448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum032 (mem347 Elkies28.K28Z022.datum032 hm2) ⟨69449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145220

namespace Row145221
local instance : Fact (Nat.Prime 877169) := ⟨Elkies28.K28Z022.datum035.prime⟩
noncomputable def split : SplitData 877169 where
  t0 := Elkies28.K28Z022.datum035.translatedRoot
  t1 := Elkies28.K28Z022.datum036.translatedRoot
  t2 := Elkies28.K28Z022.datum037.translatedRoot
  exponent := Elkies28.K28Z022.datum035.exponent
  root0 := Elkies28.K28Z022.datum035.root
  root1 := Elkies28.K28Z022.datum036.root
  root2 := Elkies28.K28Z022.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69452, by decide⟩ ⟨69453, by decide⟩ ⟨69454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145221) = [(69452, 2), (69453, 2), (69454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum035 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum036 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum037 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum035 (mem347 Elkies28.K28Z022.datum035 hm0) ⟨69452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum036 (mem347 Elkies28.K28Z022.datum036 hm1) ⟨69453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum037 (mem347 Elkies28.K28Z022.datum037 hm2) ⟨69454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145221

namespace Row145222
local instance : Fact (Nat.Prime 877181) := ⟨Elkies28.K28Z022.datum038.prime⟩
noncomputable def split : SplitData 877181 where
  t0 := Elkies28.K28Z022.datum038.translatedRoot
  t1 := Elkies28.K28Z022.datum039.translatedRoot
  t2 := Elkies28.K28Z022.datum040.translatedRoot
  exponent := Elkies28.K28Z022.datum038.exponent
  root0 := Elkies28.K28Z022.datum038.root
  root1 := Elkies28.K28Z022.datum039.root
  root2 := Elkies28.K28Z022.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69455, by decide⟩ ⟨69456, by decide⟩ ⟨69457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145222) = [(69455, 2), (69456, 2), (69457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum038 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum039 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum040 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum038 (mem347 Elkies28.K28Z022.datum038 hm0) ⟨69455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum039 (mem347 Elkies28.K28Z022.datum039 hm1) ⟨69456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum040 (mem347 Elkies28.K28Z022.datum040 hm2) ⟨69457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145222

namespace Row145223
local instance : Fact (Nat.Prime 877297) := ⟨Elkies28.K28Z022.datum045.prime⟩
noncomputable def split : SplitData 877297 where
  t0 := Elkies28.K28Z022.datum045.translatedRoot
  t1 := Elkies28.K28Z022.datum046.translatedRoot
  t2 := Elkies28.K28Z022.datum047.translatedRoot
  exponent := Elkies28.K28Z022.datum045.exponent
  root0 := Elkies28.K28Z022.datum045.root
  root1 := Elkies28.K28Z022.datum046.root
  root2 := Elkies28.K28Z022.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69462, by decide⟩ ⟨69463, by decide⟩ ⟨69464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145223) = [(69462, 2), (69463, 2), (69464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum045 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum046 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum047 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum045 (mem347 Elkies28.K28Z022.datum045 hm0) ⟨69462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum046 (mem347 Elkies28.K28Z022.datum046 hm1) ⟨69463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum047 (mem347 Elkies28.K28Z022.datum047 hm2) ⟨69464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145223

namespace Row145224
local instance : Fact (Nat.Prime 877361) := ⟨Elkies28.K28Z022.datum051.prime⟩
noncomputable def split : SplitData 877361 where
  t0 := Elkies28.K28Z022.datum051.translatedRoot
  t1 := Elkies28.K28Z022.datum052.translatedRoot
  t2 := Elkies28.K28Z022.datum053.translatedRoot
  exponent := Elkies28.K28Z022.datum051.exponent
  root0 := Elkies28.K28Z022.datum051.root
  root1 := Elkies28.K28Z022.datum052.root
  root2 := Elkies28.K28Z022.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69468, by decide⟩ ⟨69469, by decide⟩ ⟨69470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145224) = [(69468, 2), (69469, 2), (69470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum051 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum052 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum053 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum051 (mem347 Elkies28.K28Z022.datum051 hm0) ⟨69468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum052 (mem347 Elkies28.K28Z022.datum052 hm1) ⟨69469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum053 (mem347 Elkies28.K28Z022.datum053 hm2) ⟨69470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145224

namespace Row145225
local instance : Fact (Nat.Prime 877397) := ⟨Elkies28.K28Z022.datum056.prime⟩
noncomputable def split : SplitData 877397 where
  t0 := Elkies28.K28Z022.datum056.translatedRoot
  t1 := Elkies28.K28Z022.datum057.translatedRoot
  t2 := Elkies28.K28Z022.datum058.translatedRoot
  exponent := Elkies28.K28Z022.datum056.exponent
  root0 := Elkies28.K28Z022.datum056.root
  root1 := Elkies28.K28Z022.datum057.root
  root2 := Elkies28.K28Z022.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69473, by decide⟩ ⟨69474, by decide⟩ ⟨69475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145225) = [(69473, 2), (69474, 2), (69475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum056 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum057 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum058 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum056 (mem347 Elkies28.K28Z022.datum056 hm0) ⟨69473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum057 (mem347 Elkies28.K28Z022.datum057 hm1) ⟨69474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum058 (mem347 Elkies28.K28Z022.datum058 hm2) ⟨69475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145225

namespace Row145226
local instance : Fact (Nat.Prime 877531) := ⟨Elkies28.K28Z022.datum061.prime⟩
noncomputable def split : SplitData 877531 where
  t0 := Elkies28.K28Z022.datum061.translatedRoot
  t1 := Elkies28.K28Z022.datum062.translatedRoot
  t2 := Elkies28.K28Z022.datum063.translatedRoot
  exponent := Elkies28.K28Z022.datum061.exponent
  root0 := Elkies28.K28Z022.datum061.root
  root1 := Elkies28.K28Z022.datum062.root
  root2 := Elkies28.K28Z022.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69478, by decide⟩ ⟨69479, by decide⟩ ⟨69480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145226) = [(69478, 2), (69479, 2), (69480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum061 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum062 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum063 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum061 (mem347 Elkies28.K28Z022.datum061 hm0) ⟨69478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum062 (mem347 Elkies28.K28Z022.datum062 hm1) ⟨69479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum063 (mem347 Elkies28.K28Z022.datum063 hm2) ⟨69480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145226

namespace Row145227
local instance : Fact (Nat.Prime 877609) := ⟨Elkies28.K28Z022.datum068.prime⟩
noncomputable def split : SplitData 877609 where
  t0 := Elkies28.K28Z022.datum068.translatedRoot
  t1 := Elkies28.K28Z022.datum069.translatedRoot
  t2 := Elkies28.K28Z022.datum070.translatedRoot
  exponent := Elkies28.K28Z022.datum068.exponent
  root0 := Elkies28.K28Z022.datum068.root
  root1 := Elkies28.K28Z022.datum069.root
  root2 := Elkies28.K28Z022.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69485, by decide⟩ ⟨69486, by decide⟩ ⟨69487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145227) = [(69485, 2), (69486, 2), (69487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum068 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum069 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum070 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum068 (mem347 Elkies28.K28Z022.datum068 hm0) ⟨69485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum069 (mem347 Elkies28.K28Z022.datum069 hm1) ⟨69486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum070 (mem347 Elkies28.K28Z022.datum070 hm2) ⟨69487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145227

namespace Row145228
local instance : Fact (Nat.Prime 877817) := ⟨Elkies28.K28Z022.datum074.prime⟩
noncomputable def split : SplitData 877817 where
  t0 := Elkies28.K28Z022.datum074.translatedRoot
  t1 := Elkies28.K28Z022.datum075.translatedRoot
  t2 := Elkies28.K28Z022.datum076.translatedRoot
  exponent := Elkies28.K28Z022.datum074.exponent
  root0 := Elkies28.K28Z022.datum074.root
  root1 := Elkies28.K28Z022.datum075.root
  root2 := Elkies28.K28Z022.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69491, by decide⟩ ⟨69492, by decide⟩ ⟨69493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145228) = [(69491, 2), (69492, 2), (69493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum074 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum075 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum076 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum074 (mem347 Elkies28.K28Z022.datum074 hm0) ⟨69491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum075 (mem347 Elkies28.K28Z022.datum075 hm1) ⟨69492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum076 (mem347 Elkies28.K28Z022.datum076 hm2) ⟨69493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145228

namespace Row145229
local instance : Fact (Nat.Prime 877883) := ⟨Elkies28.K28Z022.datum081.prime⟩
noncomputable def split : SplitData 877883 where
  t0 := Elkies28.K28Z022.datum081.translatedRoot
  t1 := Elkies28.K28Z022.datum082.translatedRoot
  t2 := Elkies28.K28Z022.datum083.translatedRoot
  exponent := Elkies28.K28Z022.datum081.exponent
  root0 := Elkies28.K28Z022.datum081.root
  root1 := Elkies28.K28Z022.datum082.root
  root2 := Elkies28.K28Z022.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69498, by decide⟩ ⟨69499, by decide⟩ ⟨69500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145229) = [(69498, 2), (69499, 2), (69500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum081 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum082 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum083 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum081 (mem347 Elkies28.K28Z022.datum081 hm0) ⟨69498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum082 (mem347 Elkies28.K28Z022.datum082 hm1) ⟨69499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum083 (mem347 Elkies28.K28Z022.datum083 hm2) ⟨69500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145229

namespace Row145230
local instance : Fact (Nat.Prime 877909) := ⟨Elkies28.K28Z022.datum085.prime⟩
noncomputable def split : SplitData 877909 where
  t0 := Elkies28.K28Z022.datum085.translatedRoot
  t1 := Elkies28.K28Z022.datum086.translatedRoot
  t2 := Elkies28.K28Z022.datum087.translatedRoot
  exponent := Elkies28.K28Z022.datum085.exponent
  root0 := Elkies28.K28Z022.datum085.root
  root1 := Elkies28.K28Z022.datum086.root
  root2 := Elkies28.K28Z022.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69502, by decide⟩ ⟨69503, by decide⟩ ⟨69504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145230) = [(69502, 2), (69503, 2), (69504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum085 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum086 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum087 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum085 (mem347 Elkies28.K28Z022.datum085 hm0) ⟨69502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum086 (mem347 Elkies28.K28Z022.datum086 hm1) ⟨69503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum087 (mem347 Elkies28.K28Z022.datum087 hm2) ⟨69504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145230

namespace Row145231
local instance : Fact (Nat.Prime 878099) := ⟨Elkies28.K28Z022.datum096.prime⟩
noncomputable def split : SplitData 878099 where
  t0 := Elkies28.K28Z022.datum096.translatedRoot
  t1 := Elkies28.K28Z022.datum097.translatedRoot
  t2 := Elkies28.K28Z022.datum098.translatedRoot
  exponent := Elkies28.K28Z022.datum096.exponent
  root0 := Elkies28.K28Z022.datum096.root
  root1 := Elkies28.K28Z022.datum097.root
  root2 := Elkies28.K28Z022.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69513, by decide⟩ ⟨69514, by decide⟩ ⟨69515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145231) = [(69513, 2), (69514, 2), (69515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum096 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum097 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum098 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum096 (mem347 Elkies28.K28Z022.datum096 hm0) ⟨69513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum097 (mem347 Elkies28.K28Z022.datum097 hm1) ⟨69514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum098 (mem347 Elkies28.K28Z022.datum098 hm2) ⟨69515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145231

namespace Row145232
local instance : Fact (Nat.Prime 878573) := ⟨Elkies28.K28Z022.datum120.prime⟩
noncomputable def split : SplitData 878573 where
  t0 := Elkies28.K28Z022.datum120.translatedRoot
  t1 := Elkies28.K28Z022.datum121.translatedRoot
  t2 := Elkies28.K28Z022.datum122.translatedRoot
  exponent := Elkies28.K28Z022.datum120.exponent
  root0 := Elkies28.K28Z022.datum120.root
  root1 := Elkies28.K28Z022.datum121.root
  root2 := Elkies28.K28Z022.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69537, by decide⟩ ⟨69538, by decide⟩ ⟨69539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145232) = [(69537, 2), (69538, 2), (69539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum120 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum121 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum122 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum120 (mem347 Elkies28.K28Z022.datum120 hm0) ⟨69537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum121 (mem347 Elkies28.K28Z022.datum121 hm1) ⟨69538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum122 (mem347 Elkies28.K28Z022.datum122 hm2) ⟨69539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145232

namespace Row145233
local instance : Fact (Nat.Prime 878659) := ⟨Elkies28.K28Z022.datum125.prime⟩
noncomputable def split : SplitData 878659 where
  t0 := Elkies28.K28Z022.datum125.translatedRoot
  t1 := Elkies28.K28Z022.datum126.translatedRoot
  t2 := Elkies28.K28Z022.datum127.translatedRoot
  exponent := Elkies28.K28Z022.datum125.exponent
  root0 := Elkies28.K28Z022.datum125.root
  root1 := Elkies28.K28Z022.datum126.root
  root2 := Elkies28.K28Z022.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69542, by decide⟩ ⟨69543, by decide⟩ ⟨69544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145233) = [(69542, 2), (69543, 2), (69544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum125 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum126 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum127 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum125 (mem347 Elkies28.K28Z022.datum125 hm0) ⟨69542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum126 (mem347 Elkies28.K28Z022.datum126 hm1) ⟨69543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum127 (mem347 Elkies28.K28Z022.datum127 hm2) ⟨69544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145233

namespace Row145234
local instance : Fact (Nat.Prime 878663) := ⟨Elkies28.K28Z022.datum128.prime⟩
noncomputable def split : SplitData 878663 where
  t0 := Elkies28.K28Z022.datum128.translatedRoot
  t1 := Elkies28.K28Z022.datum129.translatedRoot
  t2 := Elkies28.K28Z022.datum130.translatedRoot
  exponent := Elkies28.K28Z022.datum128.exponent
  root0 := Elkies28.K28Z022.datum128.root
  root1 := Elkies28.K28Z022.datum129.root
  root2 := Elkies28.K28Z022.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69545, by decide⟩ ⟨69546, by decide⟩ ⟨69547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145234) = [(69545, 2), (69546, 2), (69547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum128 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum129 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum130 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum128 (mem347 Elkies28.K28Z022.datum128 hm0) ⟨69545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum129 (mem347 Elkies28.K28Z022.datum129 hm1) ⟨69546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum130 (mem347 Elkies28.K28Z022.datum130 hm2) ⟨69547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145234

namespace Row145235
local instance : Fact (Nat.Prime 878737) := ⟨Elkies28.K28Z022.datum134.prime⟩
noncomputable def split : SplitData 878737 where
  t0 := Elkies28.K28Z022.datum134.translatedRoot
  t1 := Elkies28.K28Z022.datum135.translatedRoot
  t2 := Elkies28.K28Z022.datum136.translatedRoot
  exponent := Elkies28.K28Z022.datum134.exponent
  root0 := Elkies28.K28Z022.datum134.root
  root1 := Elkies28.K28Z022.datum135.root
  root2 := Elkies28.K28Z022.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69551, by decide⟩ ⟨69552, by decide⟩ ⟨69553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145235) = [(69551, 2), (69552, 2), (69553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum134 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum135 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum136 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum134 (mem347 Elkies28.K28Z022.datum134 hm0) ⟨69551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum135 (mem347 Elkies28.K28Z022.datum135 hm1) ⟨69552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum136 (mem347 Elkies28.K28Z022.datum136 hm2) ⟨69553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145235

namespace Row145236
local instance : Fact (Nat.Prime 878821) := ⟨Elkies28.K28Z022.datum141.prime⟩
noncomputable def split : SplitData 878821 where
  t0 := Elkies28.K28Z022.datum141.translatedRoot
  t1 := Elkies28.K28Z022.datum142.translatedRoot
  t2 := Elkies28.K28Z022.datum143.translatedRoot
  exponent := Elkies28.K28Z022.datum141.exponent
  root0 := Elkies28.K28Z022.datum141.root
  root1 := Elkies28.K28Z022.datum142.root
  root2 := Elkies28.K28Z022.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69558, by decide⟩ ⟨69559, by decide⟩ ⟨69560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145236) = [(69558, 2), (69559, 2), (69560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum141 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum142 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum143 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum141 (mem347 Elkies28.K28Z022.datum141 hm0) ⟨69558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum142 (mem347 Elkies28.K28Z022.datum142 hm1) ⟨69559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum143 (mem347 Elkies28.K28Z022.datum143 hm2) ⟨69560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145236

namespace Row145237
local instance : Fact (Nat.Prime 878837) := ⟨Elkies28.K28Z022.datum145.prime⟩
noncomputable def split : SplitData 878837 where
  t0 := Elkies28.K28Z022.datum145.translatedRoot
  t1 := Elkies28.K28Z022.datum146.translatedRoot
  t2 := Elkies28.K28Z022.datum147.translatedRoot
  exponent := Elkies28.K28Z022.datum145.exponent
  root0 := Elkies28.K28Z022.datum145.root
  root1 := Elkies28.K28Z022.datum146.root
  root2 := Elkies28.K28Z022.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69562, by decide⟩ ⟨69563, by decide⟩ ⟨69564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145237) = [(69562, 2), (69563, 2), (69564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum145 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum146 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum147 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum145 (mem347 Elkies28.K28Z022.datum145 hm0) ⟨69562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum146 (mem347 Elkies28.K28Z022.datum146 hm1) ⟨69563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum147 (mem347 Elkies28.K28Z022.datum147 hm2) ⟨69564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145237

namespace Row145238
local instance : Fact (Nat.Prime 878869) := ⟨Elkies28.K28Z022.datum150.prime⟩
noncomputable def split : SplitData 878869 where
  t0 := Elkies28.K28Z022.datum150.translatedRoot
  t1 := Elkies28.K28Z022.datum151.translatedRoot
  t2 := Elkies28.K28Z022.datum152.translatedRoot
  exponent := Elkies28.K28Z022.datum150.exponent
  root0 := Elkies28.K28Z022.datum150.root
  root1 := Elkies28.K28Z022.datum151.root
  root2 := Elkies28.K28Z022.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69567, by decide⟩ ⟨69568, by decide⟩ ⟨69569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145238) = [(69567, 2), (69568, 2), (69569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum150 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum151 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum152 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum150 (mem347 Elkies28.K28Z022.datum150 hm0) ⟨69567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum151 (mem347 Elkies28.K28Z022.datum151 hm1) ⟨69568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum152 (mem347 Elkies28.K28Z022.datum152 hm2) ⟨69569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145238

namespace Row145239
local instance : Fact (Nat.Prime 878873) := ⟨Elkies28.K28Z022.datum153.prime⟩
noncomputable def split : SplitData 878873 where
  t0 := Elkies28.K28Z022.datum153.translatedRoot
  t1 := Elkies28.K28Z022.datum154.translatedRoot
  t2 := Elkies28.K28Z022.datum155.translatedRoot
  exponent := Elkies28.K28Z022.datum153.exponent
  root0 := Elkies28.K28Z022.datum153.root
  root1 := Elkies28.K28Z022.datum154.root
  root2 := Elkies28.K28Z022.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69570, by decide⟩ ⟨69571, by decide⟩ ⟨69572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145239) = [(69570, 2), (69571, 2), (69572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum153 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum154 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum155 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum153 (mem347 Elkies28.K28Z022.datum153 hm0) ⟨69570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum154 (mem347 Elkies28.K28Z022.datum154 hm1) ⟨69571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum155 (mem347 Elkies28.K28Z022.datum155 hm2) ⟨69572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145239

namespace Row145240
local instance : Fact (Nat.Prime 878929) := ⟨Elkies28.K28Z022.datum157.prime⟩
noncomputable def split : SplitData 878929 where
  t0 := Elkies28.K28Z022.datum157.translatedRoot
  t1 := Elkies28.K28Z022.datum158.translatedRoot
  t2 := Elkies28.K28Z022.datum159.translatedRoot
  exponent := Elkies28.K28Z022.datum157.exponent
  root0 := Elkies28.K28Z022.datum157.root
  root1 := Elkies28.K28Z022.datum158.root
  root2 := Elkies28.K28Z022.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69574, by decide⟩ ⟨69575, by decide⟩ ⟨69576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145240) = [(69574, 2), (69575, 2), (69576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum157 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum158 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum159 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum157 (mem347 Elkies28.K28Z022.datum157 hm0) ⟨69574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum158 (mem347 Elkies28.K28Z022.datum158 hm1) ⟨69575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum159 (mem347 Elkies28.K28Z022.datum159 hm2) ⟨69576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145240

namespace Row145241
local instance : Fact (Nat.Prime 878987) := ⟨Elkies28.K28Z022.datum162.prime⟩
noncomputable def split : SplitData 878987 where
  t0 := Elkies28.K28Z022.datum162.translatedRoot
  t1 := Elkies28.K28Z022.datum163.translatedRoot
  t2 := Elkies28.K28Z022.datum164.translatedRoot
  exponent := Elkies28.K28Z022.datum162.exponent
  root0 := Elkies28.K28Z022.datum162.root
  root1 := Elkies28.K28Z022.datum163.root
  root2 := Elkies28.K28Z022.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69579, by decide⟩ ⟨69580, by decide⟩ ⟨69581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145241) = [(69579, 2), (69580, 2), (69581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum162 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum163 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum164 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum162 (mem347 Elkies28.K28Z022.datum162 hm0) ⟨69579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum163 (mem347 Elkies28.K28Z022.datum163 hm1) ⟨69580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum164 (mem347 Elkies28.K28Z022.datum164 hm2) ⟨69581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145241

namespace Row145242
local instance : Fact (Nat.Prime 879031) := ⟨Elkies28.K28Z022.datum166.prime⟩
noncomputable def split : SplitData 879031 where
  t0 := Elkies28.K28Z022.datum166.translatedRoot
  t1 := Elkies28.K28Z022.datum167.translatedRoot
  t2 := Elkies28.K28Z022.datum168.translatedRoot
  exponent := Elkies28.K28Z022.datum166.exponent
  root0 := Elkies28.K28Z022.datum166.root
  root1 := Elkies28.K28Z022.datum167.root
  root2 := Elkies28.K28Z022.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69583, by decide⟩ ⟨69584, by decide⟩ ⟨69585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145242) = [(69583, 2), (69584, 2), (69585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum166 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum167 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum168 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum166 (mem347 Elkies28.K28Z022.datum166 hm0) ⟨69583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum167 (mem347 Elkies28.K28Z022.datum167 hm1) ⟨69584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum168 (mem347 Elkies28.K28Z022.datum168 hm2) ⟨69585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145242

namespace Row145243
local instance : Fact (Nat.Prime 879143) := ⟨Elkies28.K28Z022.datum175.prime⟩
noncomputable def split : SplitData 879143 where
  t0 := Elkies28.K28Z022.datum175.translatedRoot
  t1 := Elkies28.K28Z022.datum176.translatedRoot
  t2 := Elkies28.K28Z022.datum177.translatedRoot
  exponent := Elkies28.K28Z022.datum175.exponent
  root0 := Elkies28.K28Z022.datum175.root
  root1 := Elkies28.K28Z022.datum176.root
  root2 := Elkies28.K28Z022.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69592, by decide⟩ ⟨69593, by decide⟩ ⟨69594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145243) = [(69592, 2), (69593, 2), (69594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum175 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum176 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum177 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum175 (mem347 Elkies28.K28Z022.datum175 hm0) ⟨69592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum176 (mem347 Elkies28.K28Z022.datum176 hm1) ⟨69593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum177 (mem347 Elkies28.K28Z022.datum177 hm2) ⟨69594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145243

namespace Row145244
local instance : Fact (Nat.Prime 879169) := ⟨Elkies28.K28Z022.datum178.prime⟩
noncomputable def split : SplitData 879169 where
  t0 := Elkies28.K28Z022.datum178.translatedRoot
  t1 := Elkies28.K28Z022.datum179.translatedRoot
  t2 := Elkies28.K28Z022.datum180.translatedRoot
  exponent := Elkies28.K28Z022.datum178.exponent
  root0 := Elkies28.K28Z022.datum178.root
  root1 := Elkies28.K28Z022.datum179.root
  root2 := Elkies28.K28Z022.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69595, by decide⟩ ⟨69596, by decide⟩ ⟨69597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145244) = [(69595, 2), (69596, 2), (69597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum178 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum179 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum180 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum178 (mem347 Elkies28.K28Z022.datum178 hm0) ⟨69595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum179 (mem347 Elkies28.K28Z022.datum179 hm1) ⟨69596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum180 (mem347 Elkies28.K28Z022.datum180 hm2) ⟨69597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145244

namespace Row145245
local instance : Fact (Nat.Prime 879199) := ⟨Elkies28.K28Z022.datum182.prime⟩
noncomputable def split : SplitData 879199 where
  t0 := Elkies28.K28Z022.datum182.translatedRoot
  t1 := Elkies28.K28Z022.datum183.translatedRoot
  t2 := Elkies28.K28Z022.datum184.translatedRoot
  exponent := Elkies28.K28Z022.datum182.exponent
  root0 := Elkies28.K28Z022.datum182.root
  root1 := Elkies28.K28Z022.datum183.root
  root2 := Elkies28.K28Z022.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69599, by decide⟩ ⟨69600, by decide⟩ ⟨69601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145245) = [(69599, 2), (69600, 2), (69601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum182 ∈ Elkies28.K28C347.rawData := by simp [Elkies28.K28C347.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum183 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum184 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum182 (mem347 Elkies28.K28Z022.datum182 hm0) ⟨69599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum183 (mem348 Elkies28.K28Z022.datum183 hm1) ⟨69600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum184 (mem348 Elkies28.K28Z022.datum184 hm2) ⟨69601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145245

namespace Row145246
local instance : Fact (Nat.Prime 879239) := ⟨Elkies28.K28Z022.datum185.prime⟩
noncomputable def split : SplitData 879239 where
  t0 := Elkies28.K28Z022.datum185.translatedRoot
  t1 := Elkies28.K28Z022.datum186.translatedRoot
  t2 := Elkies28.K28Z022.datum187.translatedRoot
  exponent := Elkies28.K28Z022.datum185.exponent
  root0 := Elkies28.K28Z022.datum185.root
  root1 := Elkies28.K28Z022.datum186.root
  root2 := Elkies28.K28Z022.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69602, by decide⟩ ⟨69603, by decide⟩ ⟨69604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145246) = [(69602, 2), (69603, 2), (69604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum185 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum186 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum187 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum185 (mem348 Elkies28.K28Z022.datum185 hm0) ⟨69602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum186 (mem348 Elkies28.K28Z022.datum186 hm1) ⟨69603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum187 (mem348 Elkies28.K28Z022.datum187 hm2) ⟨69604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145246

namespace Row145247
local instance : Fact (Nat.Prime 879247) := ⟨Elkies28.K28Z022.datum188.prime⟩
noncomputable def split : SplitData 879247 where
  t0 := Elkies28.K28Z022.datum188.translatedRoot
  t1 := Elkies28.K28Z022.datum189.translatedRoot
  t2 := Elkies28.K28Z022.datum190.translatedRoot
  exponent := Elkies28.K28Z022.datum188.exponent
  root0 := Elkies28.K28Z022.datum188.root
  root1 := Elkies28.K28Z022.datum189.root
  root2 := Elkies28.K28Z022.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69605, by decide⟩ ⟨69606, by decide⟩ ⟨69607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145247) = [(69605, 2), (69606, 2), (69607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum188 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum189 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum190 ∈ Elkies28.K28C348.rawData := by simp [Elkies28.K28C348.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum188 (mem348 Elkies28.K28Z022.datum188 hm0) ⟨69605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum189 (mem348 Elkies28.K28Z022.datum189 hm1) ⟨69606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum190 (mem348 Elkies28.K28Z022.datum190 hm2) ⟨69607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145247

def part000 : List (Fin 149155) := [rowFin 145148, rowFin 145149, rowFin 145150, rowFin 145151, rowFin 145152, rowFin 145153, rowFin 145154, rowFin 145155, rowFin 145156, rowFin 145157]

def part001 : List (Fin 149155) := [rowFin 145158, rowFin 145159, rowFin 145160, rowFin 145161, rowFin 145162, rowFin 145163, rowFin 145164, rowFin 145165, rowFin 145166, rowFin 145167]

def part002 : List (Fin 149155) := [rowFin 145168, rowFin 145169, rowFin 145170, rowFin 145171, rowFin 145172, rowFin 145173, rowFin 145174, rowFin 145175, rowFin 145176, rowFin 145177]

def part003 : List (Fin 149155) := [rowFin 145178, rowFin 145179, rowFin 145180, rowFin 145181, rowFin 145182, rowFin 145183, rowFin 145184, rowFin 145185, rowFin 145186, rowFin 145187]

def part004 : List (Fin 149155) := [rowFin 145188, rowFin 145189, rowFin 145190, rowFin 145191, rowFin 145192, rowFin 145193, rowFin 145194, rowFin 145195, rowFin 145196, rowFin 145197]

def part005 : List (Fin 149155) := [rowFin 145198, rowFin 145199, rowFin 145200, rowFin 145201, rowFin 145202, rowFin 145203, rowFin 145204, rowFin 145205, rowFin 145206, rowFin 145207]

def part006 : List (Fin 149155) := [rowFin 145208, rowFin 145209, rowFin 145210, rowFin 145211, rowFin 145212, rowFin 145213, rowFin 145214, rowFin 145215, rowFin 145216, rowFin 145217]

def part007 : List (Fin 149155) := [rowFin 145218, rowFin 145219, rowFin 145220, rowFin 145221, rowFin 145222, rowFin 145223, rowFin 145224, rowFin 145225, rowFin 145226, rowFin 145227]

def part008 : List (Fin 149155) := [rowFin 145228, rowFin 145229, rowFin 145230, rowFin 145231, rowFin 145232, rowFin 145233, rowFin 145234, rowFin 145235, rowFin 145236, rowFin 145237]

def part009 : List (Fin 149155) := [rowFin 145238, rowFin 145239, rowFin 145240, rowFin 145241, rowFin 145242, rowFin 145243, rowFin 145244, rowFin 145245, rowFin 145246, rowFin 145247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145148.done (And.intro Row145149.done (And.intro Row145150.done (And.intro Row145151.done (And.intro Row145152.done (And.intro Row145153.done (And.intro Row145154.done (And.intro Row145155.done (And.intro Row145156.done (Row145157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145158.done (And.intro Row145159.done (And.intro Row145160.done (And.intro Row145161.done (And.intro Row145162.done (And.intro Row145163.done (And.intro Row145164.done (And.intro Row145165.done (And.intro Row145166.done (Row145167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145168.done (And.intro Row145169.done (And.intro Row145170.done (And.intro Row145171.done (And.intro Row145172.done (And.intro Row145173.done (And.intro Row145174.done (And.intro Row145175.done (And.intro Row145176.done (Row145177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145178.done (And.intro Row145179.done (And.intro Row145180.done (And.intro Row145181.done (And.intro Row145182.done (And.intro Row145183.done (And.intro Row145184.done (And.intro Row145185.done (And.intro Row145186.done (Row145187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145188.done (And.intro Row145189.done (And.intro Row145190.done (And.intro Row145191.done (And.intro Row145192.done (And.intro Row145193.done (And.intro Row145194.done (And.intro Row145195.done (And.intro Row145196.done (Row145197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145198.done (And.intro Row145199.done (And.intro Row145200.done (And.intro Row145201.done (And.intro Row145202.done (And.intro Row145203.done (And.intro Row145204.done (And.intro Row145205.done (And.intro Row145206.done (Row145207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145208.done (And.intro Row145209.done (And.intro Row145210.done (And.intro Row145211.done (And.intro Row145212.done (And.intro Row145213.done (And.intro Row145214.done (And.intro Row145215.done (And.intro Row145216.done (Row145217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145218.done (And.intro Row145219.done (And.intro Row145220.done (And.intro Row145221.done (And.intro Row145222.done (And.intro Row145223.done (And.intro Row145224.done (And.intro Row145225.done (And.intro Row145226.done (Row145227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145228.done (And.intro Row145229.done (And.intro Row145230.done (And.intro Row145231.done (And.intro Row145232.done (And.intro Row145233.done (And.intro Row145234.done (And.intro Row145235.done (And.intro Row145236.done (Row145237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145238.done (And.intro Row145239.done (And.intro Row145240.done (And.intro Row145241.done (And.intro Row145242.done (And.intro Row145243.done (And.intro Row145244.done (And.intro Row145245.done (And.intro Row145246.done (Row145247.done)))))))))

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
end Elkies28.ScalarShards.G116
