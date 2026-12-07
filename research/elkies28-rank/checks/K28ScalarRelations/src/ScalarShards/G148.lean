import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z040
import roots.K28Z041

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G148
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem440 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C440.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))

private lemma mem441 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C441.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem442 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C442.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem443 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C443.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

namespace Row148348
local instance : Fact (Nat.Prime 1133651) := ⟨Elkies28.K28Z040.datum630.prime⟩
noncomputable def split : SplitData 1133651 where
  t0 := Elkies28.K28Z040.datum630.translatedRoot
  t1 := Elkies28.K28Z040.datum631.translatedRoot
  t2 := Elkies28.K28Z040.datum632.translatedRoot
  exponent := Elkies28.K28Z040.datum630.exponent
  root0 := Elkies28.K28Z040.datum630.root
  root1 := Elkies28.K28Z040.datum631.root
  root2 := Elkies28.K28Z040.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88047, by decide⟩ ⟨88048, by decide⟩ ⟨88049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148348) = [(88047, 2), (88048, 2), (88049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum630 (mem440 Elkies28.K28Z040.datum630 hm0) ⟨88047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum631 (mem440 Elkies28.K28Z040.datum631 hm1) ⟨88048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum632 (mem440 Elkies28.K28Z040.datum632 hm2) ⟨88049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148348

namespace Row148349
local instance : Fact (Nat.Prime 1133677) := ⟨Elkies28.K28Z040.datum634.prime⟩
noncomputable def split : SplitData 1133677 where
  t0 := Elkies28.K28Z040.datum634.translatedRoot
  t1 := Elkies28.K28Z040.datum635.translatedRoot
  t2 := Elkies28.K28Z040.datum636.translatedRoot
  exponent := Elkies28.K28Z040.datum634.exponent
  root0 := Elkies28.K28Z040.datum634.root
  root1 := Elkies28.K28Z040.datum635.root
  root2 := Elkies28.K28Z040.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88051, by decide⟩ ⟨88052, by decide⟩ ⟨88053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148349) = [(88051, 2), (88052, 2), (88053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum634 (mem440 Elkies28.K28Z040.datum634 hm0) ⟨88051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum635 (mem440 Elkies28.K28Z040.datum635 hm1) ⟨88052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum636 (mem440 Elkies28.K28Z040.datum636 hm2) ⟨88053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148349

namespace Row148350
local instance : Fact (Nat.Prime 1133681) := ⟨Elkies28.K28Z040.datum637.prime⟩
noncomputable def split : SplitData 1133681 where
  t0 := Elkies28.K28Z040.datum637.translatedRoot
  t1 := Elkies28.K28Z040.datum638.translatedRoot
  t2 := Elkies28.K28Z040.datum639.translatedRoot
  exponent := Elkies28.K28Z040.datum637.exponent
  root0 := Elkies28.K28Z040.datum637.root
  root1 := Elkies28.K28Z040.datum638.root
  root2 := Elkies28.K28Z040.datum639.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88054, by decide⟩ ⟨88055, by decide⟩ ⟨88056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148350) = [(88054, 2), (88055, 2), (88056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum637 (mem440 Elkies28.K28Z040.datum637 hm0) ⟨88054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum638 (mem440 Elkies28.K28Z040.datum638 hm1) ⟨88055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum639 (mem440 Elkies28.K28Z040.datum639 hm2) ⟨88056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148350

namespace Row148351
local instance : Fact (Nat.Prime 1133731) := ⟨Elkies28.K28Z040.datum642.prime⟩
noncomputable def split : SplitData 1133731 where
  t0 := Elkies28.K28Z040.datum642.translatedRoot
  t1 := Elkies28.K28Z040.datum643.translatedRoot
  t2 := Elkies28.K28Z040.datum644.translatedRoot
  exponent := Elkies28.K28Z040.datum642.exponent
  root0 := Elkies28.K28Z040.datum642.root
  root1 := Elkies28.K28Z040.datum643.root
  root2 := Elkies28.K28Z040.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88059, by decide⟩ ⟨88060, by decide⟩ ⟨88061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148351) = [(88059, 2), (88060, 2), (88061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum642 (mem440 Elkies28.K28Z040.datum642 hm0) ⟨88059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum643 (mem440 Elkies28.K28Z040.datum643 hm1) ⟨88060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum644 (mem440 Elkies28.K28Z040.datum644 hm2) ⟨88061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148351

namespace Row148352
local instance : Fact (Nat.Prime 1133809) := ⟨Elkies28.K28Z040.datum646.prime⟩
noncomputable def split : SplitData 1133809 where
  t0 := Elkies28.K28Z040.datum646.translatedRoot
  t1 := Elkies28.K28Z040.datum647.translatedRoot
  t2 := Elkies28.K28Z040.datum648.translatedRoot
  exponent := Elkies28.K28Z040.datum646.exponent
  root0 := Elkies28.K28Z040.datum646.root
  root1 := Elkies28.K28Z040.datum647.root
  root2 := Elkies28.K28Z040.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88063, by decide⟩ ⟨88064, by decide⟩ ⟨88065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148352) = [(88063, 2), (88064, 2), (88065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum646 (mem440 Elkies28.K28Z040.datum646 hm0) ⟨88063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum647 (mem440 Elkies28.K28Z040.datum647 hm1) ⟨88064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum648 (mem440 Elkies28.K28Z040.datum648 hm2) ⟨88065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148352

namespace Row148353
local instance : Fact (Nat.Prime 1133903) := ⟨Elkies28.K28Z040.datum655.prime⟩
noncomputable def split : SplitData 1133903 where
  t0 := Elkies28.K28Z040.datum655.translatedRoot
  t1 := Elkies28.K28Z040.datum656.translatedRoot
  t2 := Elkies28.K28Z040.datum657.translatedRoot
  exponent := Elkies28.K28Z040.datum655.exponent
  root0 := Elkies28.K28Z040.datum655.root
  root1 := Elkies28.K28Z040.datum656.root
  root2 := Elkies28.K28Z040.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88072, by decide⟩ ⟨88073, by decide⟩ ⟨88074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148353) = [(88072, 2), (88073, 2), (88074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum655 (mem440 Elkies28.K28Z040.datum655 hm0) ⟨88072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum656 (mem440 Elkies28.K28Z040.datum656 hm1) ⟨88073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum657 (mem440 Elkies28.K28Z040.datum657 hm2) ⟨88074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148353

namespace Row148354
local instance : Fact (Nat.Prime 1134389) := ⟨Elkies28.K28Z040.datum680.prime⟩
noncomputable def split : SplitData 1134389 where
  t0 := Elkies28.K28Z040.datum680.translatedRoot
  t1 := Elkies28.K28Z040.datum681.translatedRoot
  t2 := Elkies28.K28Z040.datum682.translatedRoot
  exponent := Elkies28.K28Z040.datum680.exponent
  root0 := Elkies28.K28Z040.datum680.root
  root1 := Elkies28.K28Z040.datum681.root
  root2 := Elkies28.K28Z040.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88097, by decide⟩ ⟨88098, by decide⟩ ⟨88099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148354) = [(88097, 2), (88098, 2), (88099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum680 (mem440 Elkies28.K28Z040.datum680 hm0) ⟨88097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum681 (mem440 Elkies28.K28Z040.datum681 hm1) ⟨88098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum682 (mem440 Elkies28.K28Z040.datum682 hm2) ⟨88099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148354

namespace Row148355
local instance : Fact (Nat.Prime 1134449) := ⟨Elkies28.K28Z040.datum686.prime⟩
noncomputable def split : SplitData 1134449 where
  t0 := Elkies28.K28Z040.datum686.translatedRoot
  t1 := Elkies28.K28Z040.datum687.translatedRoot
  t2 := Elkies28.K28Z040.datum688.translatedRoot
  exponent := Elkies28.K28Z040.datum686.exponent
  root0 := Elkies28.K28Z040.datum686.root
  root1 := Elkies28.K28Z040.datum687.root
  root2 := Elkies28.K28Z040.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88103, by decide⟩ ⟨88104, by decide⟩ ⟨88105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148355) = [(88103, 2), (88104, 2), (88105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum686 (mem440 Elkies28.K28Z040.datum686 hm0) ⟨88103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum687 (mem440 Elkies28.K28Z040.datum687 hm1) ⟨88104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum688 (mem440 Elkies28.K28Z040.datum688 hm2) ⟨88105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148355

namespace Row148356
local instance : Fact (Nat.Prime 1134481) := ⟨Elkies28.K28Z040.datum691.prime⟩
noncomputable def split : SplitData 1134481 where
  t0 := Elkies28.K28Z040.datum691.translatedRoot
  t1 := Elkies28.K28Z040.datum692.translatedRoot
  t2 := Elkies28.K28Z040.datum693.translatedRoot
  exponent := Elkies28.K28Z040.datum691.exponent
  root0 := Elkies28.K28Z040.datum691.root
  root1 := Elkies28.K28Z040.datum692.root
  root2 := Elkies28.K28Z040.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88108, by decide⟩ ⟨88109, by decide⟩ ⟨88110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148356) = [(88108, 2), (88109, 2), (88110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum691 (mem440 Elkies28.K28Z040.datum691 hm0) ⟨88108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum692 (mem440 Elkies28.K28Z040.datum692 hm1) ⟨88109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum693 (mem440 Elkies28.K28Z040.datum693 hm2) ⟨88110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148356

namespace Row148357
local instance : Fact (Nat.Prime 1134611) := ⟨Elkies28.K28Z040.datum699.prime⟩
noncomputable def split : SplitData 1134611 where
  t0 := Elkies28.K28Z040.datum699.translatedRoot
  t1 := Elkies28.K28Z040.datum700.translatedRoot
  t2 := Elkies28.K28Z040.datum701.translatedRoot
  exponent := Elkies28.K28Z040.datum699.exponent
  root0 := Elkies28.K28Z040.datum699.root
  root1 := Elkies28.K28Z040.datum700.root
  root2 := Elkies28.K28Z040.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88116, by decide⟩ ⟨88117, by decide⟩ ⟨88118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148357) = [(88116, 2), (88117, 2), (88118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum699 (mem440 Elkies28.K28Z040.datum699 hm0) ⟨88116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum700 (mem440 Elkies28.K28Z040.datum700 hm1) ⟨88117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum701 (mem440 Elkies28.K28Z040.datum701 hm2) ⟨88118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148357

namespace Row148358
local instance : Fact (Nat.Prime 1134697) := ⟨Elkies28.K28Z040.datum704.prime⟩
noncomputable def split : SplitData 1134697 where
  t0 := Elkies28.K28Z040.datum704.translatedRoot
  t1 := Elkies28.K28Z040.datum705.translatedRoot
  t2 := Elkies28.K28Z040.datum706.translatedRoot
  exponent := Elkies28.K28Z040.datum704.exponent
  root0 := Elkies28.K28Z040.datum704.root
  root1 := Elkies28.K28Z040.datum705.root
  root2 := Elkies28.K28Z040.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88121, by decide⟩ ⟨88122, by decide⟩ ⟨88123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148358) = [(88121, 2), (88122, 2), (88123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum704 (mem440 Elkies28.K28Z040.datum704 hm0) ⟨88121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum705 (mem440 Elkies28.K28Z040.datum705 hm1) ⟨88122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum706 (mem440 Elkies28.K28Z040.datum706 hm2) ⟨88123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148358

namespace Row148359
local instance : Fact (Nat.Prime 1134841) := ⟨Elkies28.K28Z040.datum712.prime⟩
noncomputable def split : SplitData 1134841 where
  t0 := Elkies28.K28Z040.datum712.translatedRoot
  t1 := Elkies28.K28Z040.datum713.translatedRoot
  t2 := Elkies28.K28Z040.datum714.translatedRoot
  exponent := Elkies28.K28Z040.datum712.exponent
  root0 := Elkies28.K28Z040.datum712.root
  root1 := Elkies28.K28Z040.datum713.root
  root2 := Elkies28.K28Z040.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88129, by decide⟩ ⟨88130, by decide⟩ ⟨88131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148359) = [(88129, 2), (88130, 2), (88131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum712 (mem440 Elkies28.K28Z040.datum712 hm0) ⟨88129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum713 (mem440 Elkies28.K28Z040.datum713 hm1) ⟨88130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum714 (mem440 Elkies28.K28Z040.datum714 hm2) ⟨88131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148359

namespace Row148360
local instance : Fact (Nat.Prime 1134863) := ⟨Elkies28.K28Z040.datum715.prime⟩
noncomputable def split : SplitData 1134863 where
  t0 := Elkies28.K28Z040.datum715.translatedRoot
  t1 := Elkies28.K28Z040.datum716.translatedRoot
  t2 := Elkies28.K28Z040.datum717.translatedRoot
  exponent := Elkies28.K28Z040.datum715.exponent
  root0 := Elkies28.K28Z040.datum715.root
  root1 := Elkies28.K28Z040.datum716.root
  root2 := Elkies28.K28Z040.datum717.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88132, by decide⟩ ⟨88133, by decide⟩ ⟨88134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148360) = [(88132, 2), (88133, 2), (88134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum715 (mem440 Elkies28.K28Z040.datum715 hm0) ⟨88132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum716 (mem440 Elkies28.K28Z040.datum716 hm1) ⟨88133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum717 (mem440 Elkies28.K28Z040.datum717 hm2) ⟨88134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148360

namespace Row148361
local instance : Fact (Nat.Prime 1135091) := ⟨Elkies28.K28Z040.datum729.prime⟩
noncomputable def split : SplitData 1135091 where
  t0 := Elkies28.K28Z040.datum729.translatedRoot
  t1 := Elkies28.K28Z040.datum730.translatedRoot
  t2 := Elkies28.K28Z040.datum731.translatedRoot
  exponent := Elkies28.K28Z040.datum729.exponent
  root0 := Elkies28.K28Z040.datum729.root
  root1 := Elkies28.K28Z040.datum730.root
  root2 := Elkies28.K28Z040.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88146, by decide⟩ ⟨88147, by decide⟩ ⟨88148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148361) = [(88146, 2), (88147, 2), (88148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum729 (mem440 Elkies28.K28Z040.datum729 hm0) ⟨88146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum730 (mem440 Elkies28.K28Z040.datum730 hm1) ⟨88147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum731 (mem440 Elkies28.K28Z040.datum731 hm2) ⟨88148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148361

namespace Row148362
local instance : Fact (Nat.Prime 1135093) := ⟨Elkies28.K28Z040.datum732.prime⟩
noncomputable def split : SplitData 1135093 where
  t0 := Elkies28.K28Z040.datum732.translatedRoot
  t1 := Elkies28.K28Z040.datum733.translatedRoot
  t2 := Elkies28.K28Z040.datum734.translatedRoot
  exponent := Elkies28.K28Z040.datum732.exponent
  root0 := Elkies28.K28Z040.datum732.root
  root1 := Elkies28.K28Z040.datum733.root
  root2 := Elkies28.K28Z040.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88149, by decide⟩ ⟨88150, by decide⟩ ⟨88151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148362) = [(88149, 2), (88150, 2), (88151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum732 (mem440 Elkies28.K28Z040.datum732 hm0) ⟨88149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum733 (mem440 Elkies28.K28Z040.datum733 hm1) ⟨88150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum734 (mem440 Elkies28.K28Z040.datum734 hm2) ⟨88151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148362

namespace Row148363
local instance : Fact (Nat.Prime 1135237) := ⟨Elkies28.K28Z040.datum741.prime⟩
noncomputable def split : SplitData 1135237 where
  t0 := Elkies28.K28Z040.datum741.translatedRoot
  t1 := Elkies28.K28Z040.datum742.translatedRoot
  t2 := Elkies28.K28Z040.datum743.translatedRoot
  exponent := Elkies28.K28Z040.datum741.exponent
  root0 := Elkies28.K28Z040.datum741.root
  root1 := Elkies28.K28Z040.datum742.root
  root2 := Elkies28.K28Z040.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88158, by decide⟩ ⟨88159, by decide⟩ ⟨88160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148363) = [(88158, 2), (88159, 2), (88160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum741 (mem440 Elkies28.K28Z040.datum741 hm0) ⟨88158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum742 (mem440 Elkies28.K28Z040.datum742 hm1) ⟨88159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum743 (mem440 Elkies28.K28Z040.datum743 hm2) ⟨88160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148363

namespace Row148364
local instance : Fact (Nat.Prime 1135283) := ⟨Elkies28.K28Z040.datum746.prime⟩
noncomputable def split : SplitData 1135283 where
  t0 := Elkies28.K28Z040.datum746.translatedRoot
  t1 := Elkies28.K28Z040.datum747.translatedRoot
  t2 := Elkies28.K28Z040.datum748.translatedRoot
  exponent := Elkies28.K28Z040.datum746.exponent
  root0 := Elkies28.K28Z040.datum746.root
  root1 := Elkies28.K28Z040.datum747.root
  root2 := Elkies28.K28Z040.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88163, by decide⟩ ⟨88164, by decide⟩ ⟨88165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148364) = [(88163, 2), (88164, 2), (88165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum746 (mem440 Elkies28.K28Z040.datum746 hm0) ⟨88163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum747 (mem440 Elkies28.K28Z040.datum747 hm1) ⟨88164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum748 (mem440 Elkies28.K28Z040.datum748 hm2) ⟨88165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148364

namespace Row148365
local instance : Fact (Nat.Prime 1135367) := ⟨Elkies28.K28Z040.datum752.prime⟩
noncomputable def split : SplitData 1135367 where
  t0 := Elkies28.K28Z040.datum752.translatedRoot
  t1 := Elkies28.K28Z040.datum753.translatedRoot
  t2 := Elkies28.K28Z040.datum754.translatedRoot
  exponent := Elkies28.K28Z040.datum752.exponent
  root0 := Elkies28.K28Z040.datum752.root
  root1 := Elkies28.K28Z040.datum753.root
  root2 := Elkies28.K28Z040.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88169, by decide⟩ ⟨88170, by decide⟩ ⟨88171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148365) = [(88169, 2), (88170, 2), (88171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum752 (mem440 Elkies28.K28Z040.datum752 hm0) ⟨88169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum753 (mem440 Elkies28.K28Z040.datum753 hm1) ⟨88170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum754 (mem440 Elkies28.K28Z040.datum754 hm2) ⟨88171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148365

namespace Row148366
local instance : Fact (Nat.Prime 1135531) := ⟨Elkies28.K28Z040.datum759.prime⟩
noncomputable def split : SplitData 1135531 where
  t0 := Elkies28.K28Z040.datum759.translatedRoot
  t1 := Elkies28.K28Z040.datum760.translatedRoot
  t2 := Elkies28.K28Z040.datum761.translatedRoot
  exponent := Elkies28.K28Z040.datum759.exponent
  root0 := Elkies28.K28Z040.datum759.root
  root1 := Elkies28.K28Z040.datum760.root
  root2 := Elkies28.K28Z040.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88176, by decide⟩ ⟨88177, by decide⟩ ⟨88178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148366) = [(88176, 2), (88177, 2), (88178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum759 (mem440 Elkies28.K28Z040.datum759 hm0) ⟨88176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum760 (mem440 Elkies28.K28Z040.datum760 hm1) ⟨88177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum761 (mem440 Elkies28.K28Z040.datum761 hm2) ⟨88178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148366

namespace Row148367
local instance : Fact (Nat.Prime 1135619) := ⟨Elkies28.K28Z040.datum763.prime⟩
noncomputable def split : SplitData 1135619 where
  t0 := Elkies28.K28Z040.datum763.translatedRoot
  t1 := Elkies28.K28Z040.datum764.translatedRoot
  t2 := Elkies28.K28Z040.datum765.translatedRoot
  exponent := Elkies28.K28Z040.datum763.exponent
  root0 := Elkies28.K28Z040.datum763.root
  root1 := Elkies28.K28Z040.datum764.root
  root2 := Elkies28.K28Z040.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88180, by decide⟩ ⟨88181, by decide⟩ ⟨88182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148367) = [(88180, 2), (88181, 2), (88182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum763 (mem440 Elkies28.K28Z040.datum763 hm0) ⟨88180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum764 (mem440 Elkies28.K28Z040.datum764 hm1) ⟨88181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum765 (mem440 Elkies28.K28Z040.datum765 hm2) ⟨88182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148367

namespace Row148368
local instance : Fact (Nat.Prime 1135633) := ⟨Elkies28.K28Z040.datum766.prime⟩
noncomputable def split : SplitData 1135633 where
  t0 := Elkies28.K28Z040.datum766.translatedRoot
  t1 := Elkies28.K28Z040.datum767.translatedRoot
  t2 := Elkies28.K28Z040.datum768.translatedRoot
  exponent := Elkies28.K28Z040.datum766.exponent
  root0 := Elkies28.K28Z040.datum766.root
  root1 := Elkies28.K28Z040.datum767.root
  root2 := Elkies28.K28Z040.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88183, by decide⟩ ⟨88184, by decide⟩ ⟨88185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148368) = [(88183, 2), (88184, 2), (88185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum766 (mem440 Elkies28.K28Z040.datum766 hm0) ⟨88183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum767 (mem440 Elkies28.K28Z040.datum767 hm1) ⟨88184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum768 (mem440 Elkies28.K28Z040.datum768 hm2) ⟨88185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148368

namespace Row148369
local instance : Fact (Nat.Prime 1135657) := ⟨Elkies28.K28Z040.datum770.prime⟩
noncomputable def split : SplitData 1135657 where
  t0 := Elkies28.K28Z040.datum770.translatedRoot
  t1 := Elkies28.K28Z040.datum771.translatedRoot
  t2 := Elkies28.K28Z040.datum772.translatedRoot
  exponent := Elkies28.K28Z040.datum770.exponent
  root0 := Elkies28.K28Z040.datum770.root
  root1 := Elkies28.K28Z040.datum771.root
  root2 := Elkies28.K28Z040.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88187, by decide⟩ ⟨88188, by decide⟩ ⟨88189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148369) = [(88187, 2), (88188, 2), (88189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum770 (mem440 Elkies28.K28Z040.datum770 hm0) ⟨88187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum771 (mem440 Elkies28.K28Z040.datum771 hm1) ⟨88188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum772 (mem440 Elkies28.K28Z040.datum772 hm2) ⟨88189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148369

namespace Row148370
local instance : Fact (Nat.Prime 1135721) := ⟨Elkies28.K28Z040.datum776.prime⟩
noncomputable def split : SplitData 1135721 where
  t0 := Elkies28.K28Z040.datum776.translatedRoot
  t1 := Elkies28.K28Z040.datum777.translatedRoot
  t2 := Elkies28.K28Z040.datum778.translatedRoot
  exponent := Elkies28.K28Z040.datum776.exponent
  root0 := Elkies28.K28Z040.datum776.root
  root1 := Elkies28.K28Z040.datum777.root
  root2 := Elkies28.K28Z040.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88193, by decide⟩ ⟨88194, by decide⟩ ⟨88195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148370) = [(88193, 2), (88194, 2), (88195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum776 (mem440 Elkies28.K28Z040.datum776 hm0) ⟨88193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum777 (mem440 Elkies28.K28Z040.datum777 hm1) ⟨88194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum778 (mem440 Elkies28.K28Z040.datum778 hm2) ⟨88195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148370

namespace Row148371
local instance : Fact (Nat.Prime 1135733) := ⟨Elkies28.K28Z040.datum779.prime⟩
noncomputable def split : SplitData 1135733 where
  t0 := Elkies28.K28Z040.datum779.translatedRoot
  t1 := Elkies28.K28Z040.datum780.translatedRoot
  t2 := Elkies28.K28Z040.datum781.translatedRoot
  exponent := Elkies28.K28Z040.datum779.exponent
  root0 := Elkies28.K28Z040.datum779.root
  root1 := Elkies28.K28Z040.datum780.root
  root2 := Elkies28.K28Z040.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88196, by decide⟩ ⟨88197, by decide⟩ ⟨88198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148371) = [(88196, 2), (88197, 2), (88198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ Elkies28.K28C440.rawData := by simp [Elkies28.K28C440.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum779 (mem440 Elkies28.K28Z040.datum779 hm0) ⟨88196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum780 (mem440 Elkies28.K28Z040.datum780 hm1) ⟨88197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum781 (mem440 Elkies28.K28Z040.datum781 hm2) ⟨88198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148371

namespace Row148372
local instance : Fact (Nat.Prime 1135861) := ⟨Elkies28.K28Z040.datum785.prime⟩
noncomputable def split : SplitData 1135861 where
  t0 := Elkies28.K28Z040.datum785.translatedRoot
  t1 := Elkies28.K28Z040.datum786.translatedRoot
  t2 := Elkies28.K28Z040.datum787.translatedRoot
  exponent := Elkies28.K28Z040.datum785.exponent
  root0 := Elkies28.K28Z040.datum785.root
  root1 := Elkies28.K28Z040.datum786.root
  root2 := Elkies28.K28Z040.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88202, by decide⟩ ⟨88203, by decide⟩ ⟨88204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148372) = [(88202, 2), (88203, 2), (88204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum785 (mem441 Elkies28.K28Z040.datum785 hm0) ⟨88202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum786 (mem441 Elkies28.K28Z040.datum786 hm1) ⟨88203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum787 (mem441 Elkies28.K28Z040.datum787 hm2) ⟨88204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148372

namespace Row148373
local instance : Fact (Nat.Prime 1135879) := ⟨Elkies28.K28Z040.datum789.prime⟩
noncomputable def split : SplitData 1135879 where
  t0 := Elkies28.K28Z040.datum789.translatedRoot
  t1 := Elkies28.K28Z040.datum790.translatedRoot
  t2 := Elkies28.K28Z040.datum791.translatedRoot
  exponent := Elkies28.K28Z040.datum789.exponent
  root0 := Elkies28.K28Z040.datum789.root
  root1 := Elkies28.K28Z040.datum790.root
  root2 := Elkies28.K28Z040.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88206, by decide⟩ ⟨88207, by decide⟩ ⟨88208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148373) = [(88206, 2), (88207, 2), (88208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum789 (mem441 Elkies28.K28Z040.datum789 hm0) ⟨88206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum790 (mem441 Elkies28.K28Z040.datum790 hm1) ⟨88207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum791 (mem441 Elkies28.K28Z040.datum791 hm2) ⟨88208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148373

namespace Row148374
local instance : Fact (Nat.Prime 1135891) := ⟨Elkies28.K28Z040.datum792.prime⟩
noncomputable def split : SplitData 1135891 where
  t0 := Elkies28.K28Z040.datum792.translatedRoot
  t1 := Elkies28.K28Z040.datum793.translatedRoot
  t2 := Elkies28.K28Z040.datum794.translatedRoot
  exponent := Elkies28.K28Z040.datum792.exponent
  root0 := Elkies28.K28Z040.datum792.root
  root1 := Elkies28.K28Z040.datum793.root
  root2 := Elkies28.K28Z040.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88209, by decide⟩ ⟨88210, by decide⟩ ⟨88211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148374) = [(88209, 2), (88210, 2), (88211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum792 (mem441 Elkies28.K28Z040.datum792 hm0) ⟨88209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum793 (mem441 Elkies28.K28Z040.datum793 hm1) ⟨88210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum794 (mem441 Elkies28.K28Z040.datum794 hm2) ⟨88211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148374

namespace Row148375
local instance : Fact (Nat.Prime 1135951) := ⟨Elkies28.K28Z040.datum798.prime⟩
noncomputable def split : SplitData 1135951 where
  t0 := Elkies28.K28Z040.datum798.translatedRoot
  t1 := Elkies28.K28Z040.datum799.translatedRoot
  t2 := Elkies28.K28Z040.datum800.translatedRoot
  exponent := Elkies28.K28Z040.datum798.exponent
  root0 := Elkies28.K28Z040.datum798.root
  root1 := Elkies28.K28Z040.datum799.root
  root2 := Elkies28.K28Z040.datum800.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88215, by decide⟩ ⟨88216, by decide⟩ ⟨88217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148375) = [(88215, 2), (88216, 2), (88217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum798 (mem441 Elkies28.K28Z040.datum798 hm0) ⟨88215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum799 (mem441 Elkies28.K28Z040.datum799 hm1) ⟨88216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum800 (mem441 Elkies28.K28Z040.datum800 hm2) ⟨88217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148375

namespace Row148376
local instance : Fact (Nat.Prime 1135997) := ⟨Elkies28.K28Z040.datum803.prime⟩
noncomputable def split : SplitData 1135997 where
  t0 := Elkies28.K28Z040.datum803.translatedRoot
  t1 := Elkies28.K28Z040.datum804.translatedRoot
  t2 := Elkies28.K28Z040.datum805.translatedRoot
  exponent := Elkies28.K28Z040.datum803.exponent
  root0 := Elkies28.K28Z040.datum803.root
  root1 := Elkies28.K28Z040.datum804.root
  root2 := Elkies28.K28Z040.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88220, by decide⟩ ⟨88221, by decide⟩ ⟨88222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148376) = [(88220, 2), (88221, 2), (88222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum803 (mem441 Elkies28.K28Z040.datum803 hm0) ⟨88220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum804 (mem441 Elkies28.K28Z040.datum804 hm1) ⟨88221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum805 (mem441 Elkies28.K28Z040.datum805 hm2) ⟨88222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148376

namespace Row148377
local instance : Fact (Nat.Prime 1136081) := ⟨Elkies28.K28Z040.datum808.prime⟩
noncomputable def split : SplitData 1136081 where
  t0 := Elkies28.K28Z040.datum808.translatedRoot
  t1 := Elkies28.K28Z040.datum809.translatedRoot
  t2 := Elkies28.K28Z040.datum810.translatedRoot
  exponent := Elkies28.K28Z040.datum808.exponent
  root0 := Elkies28.K28Z040.datum808.root
  root1 := Elkies28.K28Z040.datum809.root
  root2 := Elkies28.K28Z040.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88225, by decide⟩ ⟨88226, by decide⟩ ⟨88227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148377) = [(88225, 2), (88226, 2), (88227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum808 (mem441 Elkies28.K28Z040.datum808 hm0) ⟨88225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum809 (mem441 Elkies28.K28Z040.datum809 hm1) ⟨88226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum810 (mem441 Elkies28.K28Z040.datum810 hm2) ⟨88227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148377

namespace Row148378
local instance : Fact (Nat.Prime 1136153) := ⟨Elkies28.K28Z040.datum814.prime⟩
noncomputable def split : SplitData 1136153 where
  t0 := Elkies28.K28Z040.datum814.translatedRoot
  t1 := Elkies28.K28Z040.datum815.translatedRoot
  t2 := Elkies28.K28Z040.datum816.translatedRoot
  exponent := Elkies28.K28Z040.datum814.exponent
  root0 := Elkies28.K28Z040.datum814.root
  root1 := Elkies28.K28Z040.datum815.root
  root2 := Elkies28.K28Z040.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88231, by decide⟩ ⟨88232, by decide⟩ ⟨88233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148378) = [(88231, 2), (88232, 2), (88233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum814 (mem441 Elkies28.K28Z040.datum814 hm0) ⟨88231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum815 (mem441 Elkies28.K28Z040.datum815 hm1) ⟨88232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum816 (mem441 Elkies28.K28Z040.datum816 hm2) ⟨88233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148378

namespace Row148379
local instance : Fact (Nat.Prime 1136287) := ⟨Elkies28.K28Z040.datum823.prime⟩
noncomputable def split : SplitData 1136287 where
  t0 := Elkies28.K28Z040.datum823.translatedRoot
  t1 := Elkies28.K28Z040.datum824.translatedRoot
  t2 := Elkies28.K28Z040.datum825.translatedRoot
  exponent := Elkies28.K28Z040.datum823.exponent
  root0 := Elkies28.K28Z040.datum823.root
  root1 := Elkies28.K28Z040.datum824.root
  root2 := Elkies28.K28Z040.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88240, by decide⟩ ⟨88241, by decide⟩ ⟨88242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148379) = [(88240, 2), (88241, 2), (88242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum823 (mem441 Elkies28.K28Z040.datum823 hm0) ⟨88240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum824 (mem441 Elkies28.K28Z040.datum824 hm1) ⟨88241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum825 (mem441 Elkies28.K28Z040.datum825 hm2) ⟨88242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148379

namespace Row148380
local instance : Fact (Nat.Prime 1136327) := ⟨Elkies28.K28Z040.datum827.prime⟩
noncomputable def split : SplitData 1136327 where
  t0 := Elkies28.K28Z040.datum827.translatedRoot
  t1 := Elkies28.K28Z040.datum828.translatedRoot
  t2 := Elkies28.K28Z040.datum829.translatedRoot
  exponent := Elkies28.K28Z040.datum827.exponent
  root0 := Elkies28.K28Z040.datum827.root
  root1 := Elkies28.K28Z040.datum828.root
  root2 := Elkies28.K28Z040.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88244, by decide⟩ ⟨88245, by decide⟩ ⟨88246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148380) = [(88244, 2), (88245, 2), (88246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum827 (mem441 Elkies28.K28Z040.datum827 hm0) ⟨88244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum828 (mem441 Elkies28.K28Z040.datum828 hm1) ⟨88245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum829 (mem441 Elkies28.K28Z040.datum829 hm2) ⟨88246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148380

namespace Row148381
local instance : Fact (Nat.Prime 1136383) := ⟨Elkies28.K28Z040.datum832.prime⟩
noncomputable def split : SplitData 1136383 where
  t0 := Elkies28.K28Z040.datum832.translatedRoot
  t1 := Elkies28.K28Z040.datum833.translatedRoot
  t2 := Elkies28.K28Z040.datum834.translatedRoot
  exponent := Elkies28.K28Z040.datum832.exponent
  root0 := Elkies28.K28Z040.datum832.root
  root1 := Elkies28.K28Z040.datum833.root
  root2 := Elkies28.K28Z040.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88249, by decide⟩ ⟨88250, by decide⟩ ⟨88251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148381) = [(88249, 2), (88250, 2), (88251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum832 (mem441 Elkies28.K28Z040.datum832 hm0) ⟨88249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum833 (mem441 Elkies28.K28Z040.datum833 hm1) ⟨88250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum834 (mem441 Elkies28.K28Z040.datum834 hm2) ⟨88251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148381

namespace Row148382
local instance : Fact (Nat.Prime 1136557) := ⟨Elkies28.K28Z040.datum842.prime⟩
noncomputable def split : SplitData 1136557 where
  t0 := Elkies28.K28Z040.datum842.translatedRoot
  t1 := Elkies28.K28Z040.datum843.translatedRoot
  t2 := Elkies28.K28Z040.datum844.translatedRoot
  exponent := Elkies28.K28Z040.datum842.exponent
  root0 := Elkies28.K28Z040.datum842.root
  root1 := Elkies28.K28Z040.datum843.root
  root2 := Elkies28.K28Z040.datum844.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88259, by decide⟩ ⟨88260, by decide⟩ ⟨88261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148382) = [(88259, 2), (88260, 2), (88261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum842 (mem441 Elkies28.K28Z040.datum842 hm0) ⟨88259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum843 (mem441 Elkies28.K28Z040.datum843 hm1) ⟨88260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum844 (mem441 Elkies28.K28Z040.datum844 hm2) ⟨88261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148382

namespace Row148383
local instance : Fact (Nat.Prime 1136617) := ⟨Elkies28.K28Z040.datum848.prime⟩
noncomputable def split : SplitData 1136617 where
  t0 := Elkies28.K28Z040.datum848.translatedRoot
  t1 := Elkies28.K28Z040.datum849.translatedRoot
  t2 := Elkies28.K28Z040.datum850.translatedRoot
  exponent := Elkies28.K28Z040.datum848.exponent
  root0 := Elkies28.K28Z040.datum848.root
  root1 := Elkies28.K28Z040.datum849.root
  root2 := Elkies28.K28Z040.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88265, by decide⟩ ⟨88266, by decide⟩ ⟨88267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148383) = [(88265, 2), (88266, 2), (88267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum848 (mem441 Elkies28.K28Z040.datum848 hm0) ⟨88265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum849 (mem441 Elkies28.K28Z040.datum849 hm1) ⟨88266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum850 (mem441 Elkies28.K28Z040.datum850 hm2) ⟨88267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148383

namespace Row148384
local instance : Fact (Nat.Prime 1136627) := ⟨Elkies28.K28Z040.datum851.prime⟩
noncomputable def split : SplitData 1136627 where
  t0 := Elkies28.K28Z040.datum851.translatedRoot
  t1 := Elkies28.K28Z040.datum852.translatedRoot
  t2 := Elkies28.K28Z040.datum853.translatedRoot
  exponent := Elkies28.K28Z040.datum851.exponent
  root0 := Elkies28.K28Z040.datum851.root
  root1 := Elkies28.K28Z040.datum852.root
  root2 := Elkies28.K28Z040.datum853.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88268, by decide⟩ ⟨88269, by decide⟩ ⟨88270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148384) = [(88268, 2), (88269, 2), (88270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum851 (mem441 Elkies28.K28Z040.datum851 hm0) ⟨88268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum852 (mem441 Elkies28.K28Z040.datum852 hm1) ⟨88269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum853 (mem441 Elkies28.K28Z040.datum853 hm2) ⟨88270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148384

namespace Row148385
local instance : Fact (Nat.Prime 1136951) := ⟨Elkies28.K28Z040.datum867.prime⟩
noncomputable def split : SplitData 1136951 where
  t0 := Elkies28.K28Z040.datum867.translatedRoot
  t1 := Elkies28.K28Z040.datum868.translatedRoot
  t2 := Elkies28.K28Z040.datum869.translatedRoot
  exponent := Elkies28.K28Z040.datum867.exponent
  root0 := Elkies28.K28Z040.datum867.root
  root1 := Elkies28.K28Z040.datum868.root
  root2 := Elkies28.K28Z040.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88284, by decide⟩ ⟨88285, by decide⟩ ⟨88286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148385) = [(88284, 2), (88285, 2), (88286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum867 (mem441 Elkies28.K28Z040.datum867 hm0) ⟨88284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum868 (mem441 Elkies28.K28Z040.datum868 hm1) ⟨88285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum869 (mem441 Elkies28.K28Z040.datum869 hm2) ⟨88286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148385

namespace Row148386
local instance : Fact (Nat.Prime 1136983) := ⟨Elkies28.K28Z040.datum872.prime⟩
noncomputable def split : SplitData 1136983 where
  t0 := Elkies28.K28Z040.datum872.translatedRoot
  t1 := Elkies28.K28Z040.datum873.translatedRoot
  t2 := Elkies28.K28Z040.datum874.translatedRoot
  exponent := Elkies28.K28Z040.datum872.exponent
  root0 := Elkies28.K28Z040.datum872.root
  root1 := Elkies28.K28Z040.datum873.root
  root2 := Elkies28.K28Z040.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88289, by decide⟩ ⟨88290, by decide⟩ ⟨88291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148386) = [(88289, 2), (88290, 2), (88291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum872 (mem441 Elkies28.K28Z040.datum872 hm0) ⟨88289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum873 (mem441 Elkies28.K28Z040.datum873 hm1) ⟨88290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum874 (mem441 Elkies28.K28Z040.datum874 hm2) ⟨88291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148386

namespace Row148387
local instance : Fact (Nat.Prime 1137109) := ⟨Elkies28.K28Z040.datum876.prime⟩
noncomputable def split : SplitData 1137109 where
  t0 := Elkies28.K28Z040.datum876.translatedRoot
  t1 := Elkies28.K28Z040.datum877.translatedRoot
  t2 := Elkies28.K28Z040.datum878.translatedRoot
  exponent := Elkies28.K28Z040.datum876.exponent
  root0 := Elkies28.K28Z040.datum876.root
  root1 := Elkies28.K28Z040.datum877.root
  root2 := Elkies28.K28Z040.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88293, by decide⟩ ⟨88294, by decide⟩ ⟨88295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148387) = [(88293, 2), (88294, 2), (88295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum876 (mem441 Elkies28.K28Z040.datum876 hm0) ⟨88293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum877 (mem441 Elkies28.K28Z040.datum877 hm1) ⟨88294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum878 (mem441 Elkies28.K28Z040.datum878 hm2) ⟨88295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148387

namespace Row148388
local instance : Fact (Nat.Prime 1137527) := ⟨Elkies28.K28Z040.datum894.prime⟩
noncomputable def split : SplitData 1137527 where
  t0 := Elkies28.K28Z040.datum894.translatedRoot
  t1 := Elkies28.K28Z040.datum895.translatedRoot
  t2 := Elkies28.K28Z040.datum896.translatedRoot
  exponent := Elkies28.K28Z040.datum894.exponent
  root0 := Elkies28.K28Z040.datum894.root
  root1 := Elkies28.K28Z040.datum895.root
  root2 := Elkies28.K28Z040.datum896.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88311, by decide⟩ ⟨88312, by decide⟩ ⟨88313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148388) = [(88311, 2), (88312, 2), (88313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum894 (mem441 Elkies28.K28Z040.datum894 hm0) ⟨88311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum895 (mem441 Elkies28.K28Z040.datum895 hm1) ⟨88312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum896 (mem441 Elkies28.K28Z040.datum896 hm2) ⟨88313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148388

namespace Row148389
local instance : Fact (Nat.Prime 1137613) := ⟨Elkies28.K28Z040.datum898.prime⟩
noncomputable def split : SplitData 1137613 where
  t0 := Elkies28.K28Z040.datum898.translatedRoot
  t1 := Elkies28.K28Z040.datum899.translatedRoot
  t2 := Elkies28.K28Z040.datum900.translatedRoot
  exponent := Elkies28.K28Z040.datum898.exponent
  root0 := Elkies28.K28Z040.datum898.root
  root1 := Elkies28.K28Z040.datum899.root
  root2 := Elkies28.K28Z040.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88315, by decide⟩ ⟨88316, by decide⟩ ⟨88317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148389) = [(88315, 2), (88316, 2), (88317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum898 (mem441 Elkies28.K28Z040.datum898 hm0) ⟨88315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum899 (mem441 Elkies28.K28Z040.datum899 hm1) ⟨88316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum900 (mem441 Elkies28.K28Z040.datum900 hm2) ⟨88317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148389

namespace Row148390
local instance : Fact (Nat.Prime 1137707) := ⟨Elkies28.K28Z040.datum904.prime⟩
noncomputable def split : SplitData 1137707 where
  t0 := Elkies28.K28Z040.datum904.translatedRoot
  t1 := Elkies28.K28Z040.datum905.translatedRoot
  t2 := Elkies28.K28Z040.datum906.translatedRoot
  exponent := Elkies28.K28Z040.datum904.exponent
  root0 := Elkies28.K28Z040.datum904.root
  root1 := Elkies28.K28Z040.datum905.root
  root2 := Elkies28.K28Z040.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88321, by decide⟩ ⟨88322, by decide⟩ ⟨88323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148390) = [(88321, 2), (88322, 2), (88323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum904 (mem441 Elkies28.K28Z040.datum904 hm0) ⟨88321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum905 (mem441 Elkies28.K28Z040.datum905 hm1) ⟨88322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum906 (mem441 Elkies28.K28Z040.datum906 hm2) ⟨88323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148390

namespace Row148391
local instance : Fact (Nat.Prime 1137733) := ⟨Elkies28.K28Z040.datum907.prime⟩
noncomputable def split : SplitData 1137733 where
  t0 := Elkies28.K28Z040.datum907.translatedRoot
  t1 := Elkies28.K28Z040.datum908.translatedRoot
  t2 := Elkies28.K28Z040.datum909.translatedRoot
  exponent := Elkies28.K28Z040.datum907.exponent
  root0 := Elkies28.K28Z040.datum907.root
  root1 := Elkies28.K28Z040.datum908.root
  root2 := Elkies28.K28Z040.datum909.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88324, by decide⟩ ⟨88325, by decide⟩ ⟨88326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148391) = [(88324, 2), (88325, 2), (88326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum907 (mem441 Elkies28.K28Z040.datum907 hm0) ⟨88324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum908 (mem441 Elkies28.K28Z040.datum908 hm1) ⟨88325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum909 (mem441 Elkies28.K28Z040.datum909 hm2) ⟨88326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148391

namespace Row148392
local instance : Fact (Nat.Prime 1137743) := ⟨Elkies28.K28Z040.datum910.prime⟩
noncomputable def split : SplitData 1137743 where
  t0 := Elkies28.K28Z040.datum910.translatedRoot
  t1 := Elkies28.K28Z040.datum911.translatedRoot
  t2 := Elkies28.K28Z040.datum912.translatedRoot
  exponent := Elkies28.K28Z040.datum910.exponent
  root0 := Elkies28.K28Z040.datum910.root
  root1 := Elkies28.K28Z040.datum911.root
  root2 := Elkies28.K28Z040.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88327, by decide⟩ ⟨88328, by decide⟩ ⟨88329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148392) = [(88327, 2), (88328, 2), (88329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum910 (mem441 Elkies28.K28Z040.datum910 hm0) ⟨88327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum911 (mem441 Elkies28.K28Z040.datum911 hm1) ⟨88328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum912 (mem441 Elkies28.K28Z040.datum912 hm2) ⟨88329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148392

namespace Row148393
local instance : Fact (Nat.Prime 1137859) := ⟨Elkies28.K28Z040.datum919.prime⟩
noncomputable def split : SplitData 1137859 where
  t0 := Elkies28.K28Z040.datum919.translatedRoot
  t1 := Elkies28.K28Z040.datum920.translatedRoot
  t2 := Elkies28.K28Z040.datum921.translatedRoot
  exponent := Elkies28.K28Z040.datum919.exponent
  root0 := Elkies28.K28Z040.datum919.root
  root1 := Elkies28.K28Z040.datum920.root
  root2 := Elkies28.K28Z040.datum921.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88336, by decide⟩ ⟨88337, by decide⟩ ⟨88338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148393) = [(88336, 2), (88337, 2), (88338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum919 (mem441 Elkies28.K28Z040.datum919 hm0) ⟨88336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum920 (mem441 Elkies28.K28Z040.datum920 hm1) ⟨88337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum921 (mem441 Elkies28.K28Z040.datum921 hm2) ⟨88338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148393

namespace Row148394
local instance : Fact (Nat.Prime 1137881) := ⟨Elkies28.K28Z040.datum924.prime⟩
noncomputable def split : SplitData 1137881 where
  t0 := Elkies28.K28Z040.datum924.translatedRoot
  t1 := Elkies28.K28Z040.datum925.translatedRoot
  t2 := Elkies28.K28Z040.datum926.translatedRoot
  exponent := Elkies28.K28Z040.datum924.exponent
  root0 := Elkies28.K28Z040.datum924.root
  root1 := Elkies28.K28Z040.datum925.root
  root2 := Elkies28.K28Z040.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88341, by decide⟩ ⟨88342, by decide⟩ ⟨88343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148394) = [(88341, 2), (88342, 2), (88343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum924 (mem441 Elkies28.K28Z040.datum924 hm0) ⟨88341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum925 (mem441 Elkies28.K28Z040.datum925 hm1) ⟨88342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum926 (mem441 Elkies28.K28Z040.datum926 hm2) ⟨88343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148394

namespace Row148395
local instance : Fact (Nat.Prime 1137937) := ⟨Elkies28.K28Z040.datum929.prime⟩
noncomputable def split : SplitData 1137937 where
  t0 := Elkies28.K28Z040.datum929.translatedRoot
  t1 := Elkies28.K28Z040.datum930.translatedRoot
  t2 := Elkies28.K28Z040.datum931.translatedRoot
  exponent := Elkies28.K28Z040.datum929.exponent
  root0 := Elkies28.K28Z040.datum929.root
  root1 := Elkies28.K28Z040.datum930.root
  root2 := Elkies28.K28Z040.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88346, by decide⟩ ⟨88347, by decide⟩ ⟨88348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148395) = [(88346, 2), (88347, 2), (88348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum929 (mem441 Elkies28.K28Z040.datum929 hm0) ⟨88346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum930 (mem441 Elkies28.K28Z040.datum930 hm1) ⟨88347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum931 (mem441 Elkies28.K28Z040.datum931 hm2) ⟨88348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148395

namespace Row148396
local instance : Fact (Nat.Prime 1137959) := ⟨Elkies28.K28Z040.datum933.prime⟩
noncomputable def split : SplitData 1137959 where
  t0 := Elkies28.K28Z040.datum933.translatedRoot
  t1 := Elkies28.K28Z040.datum934.translatedRoot
  t2 := Elkies28.K28Z040.datum935.translatedRoot
  exponent := Elkies28.K28Z040.datum933.exponent
  root0 := Elkies28.K28Z040.datum933.root
  root1 := Elkies28.K28Z040.datum934.root
  root2 := Elkies28.K28Z040.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88350, by decide⟩ ⟨88351, by decide⟩ ⟨88352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148396) = [(88350, 2), (88351, 2), (88352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum933 (mem441 Elkies28.K28Z040.datum933 hm0) ⟨88350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum934 (mem441 Elkies28.K28Z040.datum934 hm1) ⟨88351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum935 (mem441 Elkies28.K28Z040.datum935 hm2) ⟨88352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148396

namespace Row148397
local instance : Fact (Nat.Prime 1137977) := ⟨Elkies28.K28Z040.datum936.prime⟩
noncomputable def split : SplitData 1137977 where
  t0 := Elkies28.K28Z040.datum936.translatedRoot
  t1 := Elkies28.K28Z040.datum937.translatedRoot
  t2 := Elkies28.K28Z040.datum938.translatedRoot
  exponent := Elkies28.K28Z040.datum936.exponent
  root0 := Elkies28.K28Z040.datum936.root
  root1 := Elkies28.K28Z040.datum937.root
  root2 := Elkies28.K28Z040.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88353, by decide⟩ ⟨88354, by decide⟩ ⟨88355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148397) = [(88353, 2), (88354, 2), (88355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum936 (mem441 Elkies28.K28Z040.datum936 hm0) ⟨88353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum937 (mem441 Elkies28.K28Z040.datum937 hm1) ⟨88354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum938 (mem441 Elkies28.K28Z040.datum938 hm2) ⟨88355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148397

namespace Row148398
local instance : Fact (Nat.Prime 1137991) := ⟨Elkies28.K28Z040.datum939.prime⟩
noncomputable def split : SplitData 1137991 where
  t0 := Elkies28.K28Z040.datum939.translatedRoot
  t1 := Elkies28.K28Z040.datum940.translatedRoot
  t2 := Elkies28.K28Z040.datum941.translatedRoot
  exponent := Elkies28.K28Z040.datum939.exponent
  root0 := Elkies28.K28Z040.datum939.root
  root1 := Elkies28.K28Z040.datum940.root
  root2 := Elkies28.K28Z040.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88356, by decide⟩ ⟨88357, by decide⟩ ⟨88358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148398) = [(88356, 2), (88357, 2), (88358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum939 (mem441 Elkies28.K28Z040.datum939 hm0) ⟨88356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum940 (mem441 Elkies28.K28Z040.datum940 hm1) ⟨88357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum941 (mem441 Elkies28.K28Z040.datum941 hm2) ⟨88358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148398

namespace Row148399
local instance : Fact (Nat.Prime 1138061) := ⟨Elkies28.K28Z040.datum942.prime⟩
noncomputable def split : SplitData 1138061 where
  t0 := Elkies28.K28Z040.datum942.translatedRoot
  t1 := Elkies28.K28Z040.datum943.translatedRoot
  t2 := Elkies28.K28Z040.datum944.translatedRoot
  exponent := Elkies28.K28Z040.datum942.exponent
  root0 := Elkies28.K28Z040.datum942.root
  root1 := Elkies28.K28Z040.datum943.root
  root2 := Elkies28.K28Z040.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88359, by decide⟩ ⟨88360, by decide⟩ ⟨88361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148399) = [(88359, 2), (88360, 2), (88361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum942 (mem441 Elkies28.K28Z040.datum942 hm0) ⟨88359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum943 (mem441 Elkies28.K28Z040.datum943 hm1) ⟨88360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum944 (mem441 Elkies28.K28Z040.datum944 hm2) ⟨88361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148399

namespace Row148400
local instance : Fact (Nat.Prime 1138097) := ⟨Elkies28.K28Z040.datum945.prime⟩
noncomputable def split : SplitData 1138097 where
  t0 := Elkies28.K28Z040.datum945.translatedRoot
  t1 := Elkies28.K28Z040.datum946.translatedRoot
  t2 := Elkies28.K28Z040.datum947.translatedRoot
  exponent := Elkies28.K28Z040.datum945.exponent
  root0 := Elkies28.K28Z040.datum945.root
  root1 := Elkies28.K28Z040.datum946.root
  root2 := Elkies28.K28Z040.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88362, by decide⟩ ⟨88363, by decide⟩ ⟨88364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148400) = [(88362, 2), (88363, 2), (88364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum945 (mem441 Elkies28.K28Z040.datum945 hm0) ⟨88362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum946 (mem441 Elkies28.K28Z040.datum946 hm1) ⟨88363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum947 (mem441 Elkies28.K28Z040.datum947 hm2) ⟨88364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148400

namespace Row148401
local instance : Fact (Nat.Prime 1138639) := ⟨Elkies28.K28Z040.datum962.prime⟩
noncomputable def split : SplitData 1138639 where
  t0 := Elkies28.K28Z040.datum962.translatedRoot
  t1 := Elkies28.K28Z040.datum963.translatedRoot
  t2 := Elkies28.K28Z040.datum964.translatedRoot
  exponent := Elkies28.K28Z040.datum962.exponent
  root0 := Elkies28.K28Z040.datum962.root
  root1 := Elkies28.K28Z040.datum963.root
  root2 := Elkies28.K28Z040.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88379, by decide⟩ ⟨88380, by decide⟩ ⟨88381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148401) = [(88379, 2), (88380, 2), (88381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum962 (mem441 Elkies28.K28Z040.datum962 hm0) ⟨88379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum963 (mem441 Elkies28.K28Z040.datum963 hm1) ⟨88380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum964 (mem441 Elkies28.K28Z040.datum964 hm2) ⟨88381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148401

namespace Row148402
local instance : Fact (Nat.Prime 1138681) := ⟨Elkies28.K28Z040.datum969.prime⟩
noncomputable def split : SplitData 1138681 where
  t0 := Elkies28.K28Z040.datum969.translatedRoot
  t1 := Elkies28.K28Z040.datum970.translatedRoot
  t2 := Elkies28.K28Z040.datum971.translatedRoot
  exponent := Elkies28.K28Z040.datum969.exponent
  root0 := Elkies28.K28Z040.datum969.root
  root1 := Elkies28.K28Z040.datum970.root
  root2 := Elkies28.K28Z040.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88386, by decide⟩ ⟨88387, by decide⟩ ⟨88388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148402) = [(88386, 2), (88387, 2), (88388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum969 (mem441 Elkies28.K28Z040.datum969 hm0) ⟨88386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum970 (mem441 Elkies28.K28Z040.datum970 hm1) ⟨88387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum971 (mem441 Elkies28.K28Z040.datum971 hm2) ⟨88388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148402

namespace Row148403
local instance : Fact (Nat.Prime 1138751) := ⟨Elkies28.K28Z040.datum976.prime⟩
noncomputable def split : SplitData 1138751 where
  t0 := Elkies28.K28Z040.datum976.translatedRoot
  t1 := Elkies28.K28Z040.datum977.translatedRoot
  t2 := Elkies28.K28Z040.datum978.translatedRoot
  exponent := Elkies28.K28Z040.datum976.exponent
  root0 := Elkies28.K28Z040.datum976.root
  root1 := Elkies28.K28Z040.datum977.root
  root2 := Elkies28.K28Z040.datum978.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88393, by decide⟩ ⟨88394, by decide⟩ ⟨88395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148403) = [(88393, 2), (88394, 2), (88395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum976 (mem441 Elkies28.K28Z040.datum976 hm0) ⟨88393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum977 (mem441 Elkies28.K28Z040.datum977 hm1) ⟨88394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum978 (mem441 Elkies28.K28Z040.datum978 hm2) ⟨88395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148403

namespace Row148404
local instance : Fact (Nat.Prime 1138777) := ⟨Elkies28.K28Z040.datum981.prime⟩
noncomputable def split : SplitData 1138777 where
  t0 := Elkies28.K28Z040.datum981.translatedRoot
  t1 := Elkies28.K28Z040.datum982.translatedRoot
  t2 := Elkies28.K28Z040.datum983.translatedRoot
  exponent := Elkies28.K28Z040.datum981.exponent
  root0 := Elkies28.K28Z040.datum981.root
  root1 := Elkies28.K28Z040.datum982.root
  root2 := Elkies28.K28Z040.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88398, by decide⟩ ⟨88399, by decide⟩ ⟨88400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148404) = [(88398, 2), (88399, 2), (88400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ Elkies28.K28C441.rawData := by simp [Elkies28.K28C441.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum981 (mem441 Elkies28.K28Z040.datum981 hm0) ⟨88398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum982 (mem441 Elkies28.K28Z040.datum982 hm1) ⟨88399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum983 (mem442 Elkies28.K28Z040.datum983 hm2) ⟨88400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148404

namespace Row148405
local instance : Fact (Nat.Prime 1139353) := ⟨Elkies28.K28Z041.datum010.prime⟩
noncomputable def split : SplitData 1139353 where
  t0 := Elkies28.K28Z041.datum010.translatedRoot
  t1 := Elkies28.K28Z041.datum011.translatedRoot
  t2 := Elkies28.K28Z041.datum012.translatedRoot
  exponent := Elkies28.K28Z041.datum010.exponent
  root0 := Elkies28.K28Z041.datum010.root
  root1 := Elkies28.K28Z041.datum011.root
  root2 := Elkies28.K28Z041.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88427, by decide⟩ ⟨88428, by decide⟩ ⟨88429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148405) = [(88427, 2), (88428, 2), (88429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum010 (mem442 Elkies28.K28Z041.datum010 hm0) ⟨88427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum011 (mem442 Elkies28.K28Z041.datum011 hm1) ⟨88428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum012 (mem442 Elkies28.K28Z041.datum012 hm2) ⟨88429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148405

namespace Row148406
local instance : Fact (Nat.Prime 1139483) := ⟨Elkies28.K28Z041.datum016.prime⟩
noncomputable def split : SplitData 1139483 where
  t0 := Elkies28.K28Z041.datum016.translatedRoot
  t1 := Elkies28.K28Z041.datum017.translatedRoot
  t2 := Elkies28.K28Z041.datum018.translatedRoot
  exponent := Elkies28.K28Z041.datum016.exponent
  root0 := Elkies28.K28Z041.datum016.root
  root1 := Elkies28.K28Z041.datum017.root
  root2 := Elkies28.K28Z041.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88433, by decide⟩ ⟨88434, by decide⟩ ⟨88435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148406) = [(88433, 2), (88434, 2), (88435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum016 (mem442 Elkies28.K28Z041.datum016 hm0) ⟨88433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum017 (mem442 Elkies28.K28Z041.datum017 hm1) ⟨88434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum018 (mem442 Elkies28.K28Z041.datum018 hm2) ⟨88435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148406

namespace Row148407
local instance : Fact (Nat.Prime 1139519) := ⟨Elkies28.K28Z041.datum021.prime⟩
noncomputable def split : SplitData 1139519 where
  t0 := Elkies28.K28Z041.datum021.translatedRoot
  t1 := Elkies28.K28Z041.datum022.translatedRoot
  t2 := Elkies28.K28Z041.datum023.translatedRoot
  exponent := Elkies28.K28Z041.datum021.exponent
  root0 := Elkies28.K28Z041.datum021.root
  root1 := Elkies28.K28Z041.datum022.root
  root2 := Elkies28.K28Z041.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88438, by decide⟩ ⟨88439, by decide⟩ ⟨88440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148407) = [(88438, 2), (88439, 2), (88440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum021 (mem442 Elkies28.K28Z041.datum021 hm0) ⟨88438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum022 (mem442 Elkies28.K28Z041.datum022 hm1) ⟨88439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum023 (mem442 Elkies28.K28Z041.datum023 hm2) ⟨88440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148407

namespace Row148408
local instance : Fact (Nat.Prime 1139549) := ⟨Elkies28.K28Z041.datum027.prime⟩
noncomputable def split : SplitData 1139549 where
  t0 := Elkies28.K28Z041.datum027.translatedRoot
  t1 := Elkies28.K28Z041.datum028.translatedRoot
  t2 := Elkies28.K28Z041.datum029.translatedRoot
  exponent := Elkies28.K28Z041.datum027.exponent
  root0 := Elkies28.K28Z041.datum027.root
  root1 := Elkies28.K28Z041.datum028.root
  root2 := Elkies28.K28Z041.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88444, by decide⟩ ⟨88445, by decide⟩ ⟨88446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148408) = [(88444, 2), (88445, 2), (88446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum027 (mem442 Elkies28.K28Z041.datum027 hm0) ⟨88444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum028 (mem442 Elkies28.K28Z041.datum028 hm1) ⟨88445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum029 (mem442 Elkies28.K28Z041.datum029 hm2) ⟨88446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148408

namespace Row148409
local instance : Fact (Nat.Prime 1139681) := ⟨Elkies28.K28Z041.datum031.prime⟩
noncomputable def split : SplitData 1139681 where
  t0 := Elkies28.K28Z041.datum031.translatedRoot
  t1 := Elkies28.K28Z041.datum032.translatedRoot
  t2 := Elkies28.K28Z041.datum033.translatedRoot
  exponent := Elkies28.K28Z041.datum031.exponent
  root0 := Elkies28.K28Z041.datum031.root
  root1 := Elkies28.K28Z041.datum032.root
  root2 := Elkies28.K28Z041.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88448, by decide⟩ ⟨88449, by decide⟩ ⟨88450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148409) = [(88448, 2), (88449, 2), (88450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum031 (mem442 Elkies28.K28Z041.datum031 hm0) ⟨88448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum032 (mem442 Elkies28.K28Z041.datum032 hm1) ⟨88449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum033 (mem442 Elkies28.K28Z041.datum033 hm2) ⟨88450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148409

namespace Row148410
local instance : Fact (Nat.Prime 1139771) := ⟨Elkies28.K28Z041.datum038.prime⟩
noncomputable def split : SplitData 1139771 where
  t0 := Elkies28.K28Z041.datum038.translatedRoot
  t1 := Elkies28.K28Z041.datum039.translatedRoot
  t2 := Elkies28.K28Z041.datum040.translatedRoot
  exponent := Elkies28.K28Z041.datum038.exponent
  root0 := Elkies28.K28Z041.datum038.root
  root1 := Elkies28.K28Z041.datum039.root
  root2 := Elkies28.K28Z041.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88455, by decide⟩ ⟨88456, by decide⟩ ⟨88457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148410) = [(88455, 2), (88456, 2), (88457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum038 (mem442 Elkies28.K28Z041.datum038 hm0) ⟨88455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum039 (mem442 Elkies28.K28Z041.datum039 hm1) ⟨88456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum040 (mem442 Elkies28.K28Z041.datum040 hm2) ⟨88457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148410

namespace Row148411
local instance : Fact (Nat.Prime 1139869) := ⟨Elkies28.K28Z041.datum047.prime⟩
noncomputable def split : SplitData 1139869 where
  t0 := Elkies28.K28Z041.datum047.translatedRoot
  t1 := Elkies28.K28Z041.datum048.translatedRoot
  t2 := Elkies28.K28Z041.datum049.translatedRoot
  exponent := Elkies28.K28Z041.datum047.exponent
  root0 := Elkies28.K28Z041.datum047.root
  root1 := Elkies28.K28Z041.datum048.root
  root2 := Elkies28.K28Z041.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88464, by decide⟩ ⟨88465, by decide⟩ ⟨88466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148411) = [(88464, 2), (88465, 2), (88466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum047 (mem442 Elkies28.K28Z041.datum047 hm0) ⟨88464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum048 (mem442 Elkies28.K28Z041.datum048 hm1) ⟨88465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum049 (mem442 Elkies28.K28Z041.datum049 hm2) ⟨88466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148411

namespace Row148412
local instance : Fact (Nat.Prime 1139911) := ⟨Elkies28.K28Z041.datum051.prime⟩
noncomputable def split : SplitData 1139911 where
  t0 := Elkies28.K28Z041.datum051.translatedRoot
  t1 := Elkies28.K28Z041.datum052.translatedRoot
  t2 := Elkies28.K28Z041.datum053.translatedRoot
  exponent := Elkies28.K28Z041.datum051.exponent
  root0 := Elkies28.K28Z041.datum051.root
  root1 := Elkies28.K28Z041.datum052.root
  root2 := Elkies28.K28Z041.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88468, by decide⟩ ⟨88469, by decide⟩ ⟨88470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148412) = [(88468, 2), (88469, 2), (88470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum051 (mem442 Elkies28.K28Z041.datum051 hm0) ⟨88468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum052 (mem442 Elkies28.K28Z041.datum052 hm1) ⟨88469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum053 (mem442 Elkies28.K28Z041.datum053 hm2) ⟨88470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148412

namespace Row148413
local instance : Fact (Nat.Prime 1139921) := ⟨Elkies28.K28Z041.datum055.prime⟩
noncomputable def split : SplitData 1139921 where
  t0 := Elkies28.K28Z041.datum055.translatedRoot
  t1 := Elkies28.K28Z041.datum056.translatedRoot
  t2 := Elkies28.K28Z041.datum057.translatedRoot
  exponent := Elkies28.K28Z041.datum055.exponent
  root0 := Elkies28.K28Z041.datum055.root
  root1 := Elkies28.K28Z041.datum056.root
  root2 := Elkies28.K28Z041.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88472, by decide⟩ ⟨88473, by decide⟩ ⟨88474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148413) = [(88472, 2), (88473, 2), (88474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum055 (mem442 Elkies28.K28Z041.datum055 hm0) ⟨88472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum056 (mem442 Elkies28.K28Z041.datum056 hm1) ⟨88473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum057 (mem442 Elkies28.K28Z041.datum057 hm2) ⟨88474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148413

namespace Row148414
local instance : Fact (Nat.Prime 1140157) := ⟨Elkies28.K28Z041.datum064.prime⟩
noncomputable def split : SplitData 1140157 where
  t0 := Elkies28.K28Z041.datum064.translatedRoot
  t1 := Elkies28.K28Z041.datum065.translatedRoot
  t2 := Elkies28.K28Z041.datum066.translatedRoot
  exponent := Elkies28.K28Z041.datum064.exponent
  root0 := Elkies28.K28Z041.datum064.root
  root1 := Elkies28.K28Z041.datum065.root
  root2 := Elkies28.K28Z041.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88481, by decide⟩ ⟨88482, by decide⟩ ⟨88483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148414) = [(88481, 2), (88482, 2), (88483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum064 (mem442 Elkies28.K28Z041.datum064 hm0) ⟨88481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum065 (mem442 Elkies28.K28Z041.datum065 hm1) ⟨88482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum066 (mem442 Elkies28.K28Z041.datum066 hm2) ⟨88483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148414

namespace Row148415
local instance : Fact (Nat.Prime 1140233) := ⟨Elkies28.K28Z041.datum067.prime⟩
noncomputable def split : SplitData 1140233 where
  t0 := Elkies28.K28Z041.datum067.translatedRoot
  t1 := Elkies28.K28Z041.datum068.translatedRoot
  t2 := Elkies28.K28Z041.datum069.translatedRoot
  exponent := Elkies28.K28Z041.datum067.exponent
  root0 := Elkies28.K28Z041.datum067.root
  root1 := Elkies28.K28Z041.datum068.root
  root2 := Elkies28.K28Z041.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88484, by decide⟩ ⟨88485, by decide⟩ ⟨88486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148415) = [(88484, 2), (88485, 2), (88486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum067 (mem442 Elkies28.K28Z041.datum067 hm0) ⟨88484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum068 (mem442 Elkies28.K28Z041.datum068 hm1) ⟨88485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum069 (mem442 Elkies28.K28Z041.datum069 hm2) ⟨88486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148415

namespace Row148416
local instance : Fact (Nat.Prime 1140353) := ⟨Elkies28.K28Z041.datum074.prime⟩
noncomputable def split : SplitData 1140353 where
  t0 := Elkies28.K28Z041.datum074.translatedRoot
  t1 := Elkies28.K28Z041.datum075.translatedRoot
  t2 := Elkies28.K28Z041.datum076.translatedRoot
  exponent := Elkies28.K28Z041.datum074.exponent
  root0 := Elkies28.K28Z041.datum074.root
  root1 := Elkies28.K28Z041.datum075.root
  root2 := Elkies28.K28Z041.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88491, by decide⟩ ⟨88492, by decide⟩ ⟨88493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148416) = [(88491, 2), (88492, 2), (88493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum074 (mem442 Elkies28.K28Z041.datum074 hm0) ⟨88491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum075 (mem442 Elkies28.K28Z041.datum075 hm1) ⟨88492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum076 (mem442 Elkies28.K28Z041.datum076 hm2) ⟨88493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148416

namespace Row148417
local instance : Fact (Nat.Prime 1140431) := ⟨Elkies28.K28Z041.datum079.prime⟩
noncomputable def split : SplitData 1140431 where
  t0 := Elkies28.K28Z041.datum079.translatedRoot
  t1 := Elkies28.K28Z041.datum080.translatedRoot
  t2 := Elkies28.K28Z041.datum081.translatedRoot
  exponent := Elkies28.K28Z041.datum079.exponent
  root0 := Elkies28.K28Z041.datum079.root
  root1 := Elkies28.K28Z041.datum080.root
  root2 := Elkies28.K28Z041.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88496, by decide⟩ ⟨88497, by decide⟩ ⟨88498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148417) = [(88496, 2), (88497, 2), (88498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum079 (mem442 Elkies28.K28Z041.datum079 hm0) ⟨88496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum080 (mem442 Elkies28.K28Z041.datum080 hm1) ⟨88497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum081 (mem442 Elkies28.K28Z041.datum081 hm2) ⟨88498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148417

namespace Row148418
local instance : Fact (Nat.Prime 1140619) := ⟨Elkies28.K28Z041.datum092.prime⟩
noncomputable def split : SplitData 1140619 where
  t0 := Elkies28.K28Z041.datum092.translatedRoot
  t1 := Elkies28.K28Z041.datum093.translatedRoot
  t2 := Elkies28.K28Z041.datum094.translatedRoot
  exponent := Elkies28.K28Z041.datum092.exponent
  root0 := Elkies28.K28Z041.datum092.root
  root1 := Elkies28.K28Z041.datum093.root
  root2 := Elkies28.K28Z041.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88509, by decide⟩ ⟨88510, by decide⟩ ⟨88511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148418) = [(88509, 2), (88510, 2), (88511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum092 (mem442 Elkies28.K28Z041.datum092 hm0) ⟨88509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum093 (mem442 Elkies28.K28Z041.datum093 hm1) ⟨88510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum094 (mem442 Elkies28.K28Z041.datum094 hm2) ⟨88511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148418

namespace Row148419
local instance : Fact (Nat.Prime 1140677) := ⟨Elkies28.K28Z041.datum096.prime⟩
noncomputable def split : SplitData 1140677 where
  t0 := Elkies28.K28Z041.datum096.translatedRoot
  t1 := Elkies28.K28Z041.datum097.translatedRoot
  t2 := Elkies28.K28Z041.datum098.translatedRoot
  exponent := Elkies28.K28Z041.datum096.exponent
  root0 := Elkies28.K28Z041.datum096.root
  root1 := Elkies28.K28Z041.datum097.root
  root2 := Elkies28.K28Z041.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88513, by decide⟩ ⟨88514, by decide⟩ ⟨88515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148419) = [(88513, 2), (88514, 2), (88515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum096 (mem442 Elkies28.K28Z041.datum096 hm0) ⟨88513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum097 (mem442 Elkies28.K28Z041.datum097 hm1) ⟨88514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum098 (mem442 Elkies28.K28Z041.datum098 hm2) ⟨88515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148419

namespace Row148420
local instance : Fact (Nat.Prime 1140697) := ⟨Elkies28.K28Z041.datum100.prime⟩
noncomputable def split : SplitData 1140697 where
  t0 := Elkies28.K28Z041.datum100.translatedRoot
  t1 := Elkies28.K28Z041.datum101.translatedRoot
  t2 := Elkies28.K28Z041.datum102.translatedRoot
  exponent := Elkies28.K28Z041.datum100.exponent
  root0 := Elkies28.K28Z041.datum100.root
  root1 := Elkies28.K28Z041.datum101.root
  root2 := Elkies28.K28Z041.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88517, by decide⟩ ⟨88518, by decide⟩ ⟨88519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148420) = [(88517, 2), (88518, 2), (88519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum100 (mem442 Elkies28.K28Z041.datum100 hm0) ⟨88517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum101 (mem442 Elkies28.K28Z041.datum101 hm1) ⟨88518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum102 (mem442 Elkies28.K28Z041.datum102 hm2) ⟨88519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148420

namespace Row148421
local instance : Fact (Nat.Prime 1140847) := ⟨Elkies28.K28Z041.datum107.prime⟩
noncomputable def split : SplitData 1140847 where
  t0 := Elkies28.K28Z041.datum107.translatedRoot
  t1 := Elkies28.K28Z041.datum108.translatedRoot
  t2 := Elkies28.K28Z041.datum109.translatedRoot
  exponent := Elkies28.K28Z041.datum107.exponent
  root0 := Elkies28.K28Z041.datum107.root
  root1 := Elkies28.K28Z041.datum108.root
  root2 := Elkies28.K28Z041.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88524, by decide⟩ ⟨88525, by decide⟩ ⟨88526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148421) = [(88524, 2), (88525, 2), (88526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum107 (mem442 Elkies28.K28Z041.datum107 hm0) ⟨88524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum108 (mem442 Elkies28.K28Z041.datum108 hm1) ⟨88525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum109 (mem442 Elkies28.K28Z041.datum109 hm2) ⟨88526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148421

namespace Row148422
local instance : Fact (Nat.Prime 1140859) := ⟨Elkies28.K28Z041.datum111.prime⟩
noncomputable def split : SplitData 1140859 where
  t0 := Elkies28.K28Z041.datum111.translatedRoot
  t1 := Elkies28.K28Z041.datum112.translatedRoot
  t2 := Elkies28.K28Z041.datum113.translatedRoot
  exponent := Elkies28.K28Z041.datum111.exponent
  root0 := Elkies28.K28Z041.datum111.root
  root1 := Elkies28.K28Z041.datum112.root
  root2 := Elkies28.K28Z041.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88528, by decide⟩ ⟨88529, by decide⟩ ⟨88530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148422) = [(88528, 2), (88529, 2), (88530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum111 (mem442 Elkies28.K28Z041.datum111 hm0) ⟨88528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum112 (mem442 Elkies28.K28Z041.datum112 hm1) ⟨88529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum113 (mem442 Elkies28.K28Z041.datum113 hm2) ⟨88530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148422

namespace Row148423
local instance : Fact (Nat.Prime 1140959) := ⟨Elkies28.K28Z041.datum119.prime⟩
noncomputable def split : SplitData 1140959 where
  t0 := Elkies28.K28Z041.datum119.translatedRoot
  t1 := Elkies28.K28Z041.datum120.translatedRoot
  t2 := Elkies28.K28Z041.datum121.translatedRoot
  exponent := Elkies28.K28Z041.datum119.exponent
  root0 := Elkies28.K28Z041.datum119.root
  root1 := Elkies28.K28Z041.datum120.root
  root2 := Elkies28.K28Z041.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88536, by decide⟩ ⟨88537, by decide⟩ ⟨88538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148423) = [(88536, 2), (88537, 2), (88538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum119 (mem442 Elkies28.K28Z041.datum119 hm0) ⟨88536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum120 (mem442 Elkies28.K28Z041.datum120 hm1) ⟨88537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum121 (mem442 Elkies28.K28Z041.datum121 hm2) ⟨88538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148423

namespace Row148424
local instance : Fact (Nat.Prime 1141013) := ⟨Elkies28.K28Z041.datum124.prime⟩
noncomputable def split : SplitData 1141013 where
  t0 := Elkies28.K28Z041.datum124.translatedRoot
  t1 := Elkies28.K28Z041.datum125.translatedRoot
  t2 := Elkies28.K28Z041.datum126.translatedRoot
  exponent := Elkies28.K28Z041.datum124.exponent
  root0 := Elkies28.K28Z041.datum124.root
  root1 := Elkies28.K28Z041.datum125.root
  root2 := Elkies28.K28Z041.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88541, by decide⟩ ⟨88542, by decide⟩ ⟨88543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148424) = [(88541, 2), (88542, 2), (88543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum124 (mem442 Elkies28.K28Z041.datum124 hm0) ⟨88541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum125 (mem442 Elkies28.K28Z041.datum125 hm1) ⟨88542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum126 (mem442 Elkies28.K28Z041.datum126 hm2) ⟨88543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148424

namespace Row148425
local instance : Fact (Nat.Prime 1141303) := ⟨Elkies28.K28Z041.datum139.prime⟩
noncomputable def split : SplitData 1141303 where
  t0 := Elkies28.K28Z041.datum139.translatedRoot
  t1 := Elkies28.K28Z041.datum140.translatedRoot
  t2 := Elkies28.K28Z041.datum141.translatedRoot
  exponent := Elkies28.K28Z041.datum139.exponent
  root0 := Elkies28.K28Z041.datum139.root
  root1 := Elkies28.K28Z041.datum140.root
  root2 := Elkies28.K28Z041.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88556, by decide⟩ ⟨88557, by decide⟩ ⟨88558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148425) = [(88556, 2), (88557, 2), (88558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum139 (mem442 Elkies28.K28Z041.datum139 hm0) ⟨88556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum140 (mem442 Elkies28.K28Z041.datum140 hm1) ⟨88557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum141 (mem442 Elkies28.K28Z041.datum141 hm2) ⟨88558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148425

namespace Row148426
local instance : Fact (Nat.Prime 1141423) := ⟨Elkies28.K28Z041.datum147.prime⟩
noncomputable def split : SplitData 1141423 where
  t0 := Elkies28.K28Z041.datum147.translatedRoot
  t1 := Elkies28.K28Z041.datum148.translatedRoot
  t2 := Elkies28.K28Z041.datum149.translatedRoot
  exponent := Elkies28.K28Z041.datum147.exponent
  root0 := Elkies28.K28Z041.datum147.root
  root1 := Elkies28.K28Z041.datum148.root
  root2 := Elkies28.K28Z041.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88564, by decide⟩ ⟨88565, by decide⟩ ⟨88566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148426) = [(88564, 2), (88565, 2), (88566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum147 (mem442 Elkies28.K28Z041.datum147 hm0) ⟨88564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum148 (mem442 Elkies28.K28Z041.datum148 hm1) ⟨88565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum149 (mem442 Elkies28.K28Z041.datum149 hm2) ⟨88566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148426

namespace Row148427
local instance : Fact (Nat.Prime 1141477) := ⟨Elkies28.K28Z041.datum152.prime⟩
noncomputable def split : SplitData 1141477 where
  t0 := Elkies28.K28Z041.datum152.translatedRoot
  t1 := Elkies28.K28Z041.datum153.translatedRoot
  t2 := Elkies28.K28Z041.datum154.translatedRoot
  exponent := Elkies28.K28Z041.datum152.exponent
  root0 := Elkies28.K28Z041.datum152.root
  root1 := Elkies28.K28Z041.datum153.root
  root2 := Elkies28.K28Z041.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88569, by decide⟩ ⟨88570, by decide⟩ ⟨88571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148427) = [(88569, 2), (88570, 2), (88571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum152 (mem442 Elkies28.K28Z041.datum152 hm0) ⟨88569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum153 (mem442 Elkies28.K28Z041.datum153 hm1) ⟨88570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum154 (mem442 Elkies28.K28Z041.datum154 hm2) ⟨88571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148427

namespace Row148428
local instance : Fact (Nat.Prime 1141571) := ⟨Elkies28.K28Z041.datum157.prime⟩
noncomputable def split : SplitData 1141571 where
  t0 := Elkies28.K28Z041.datum157.translatedRoot
  t1 := Elkies28.K28Z041.datum158.translatedRoot
  t2 := Elkies28.K28Z041.datum159.translatedRoot
  exponent := Elkies28.K28Z041.datum157.exponent
  root0 := Elkies28.K28Z041.datum157.root
  root1 := Elkies28.K28Z041.datum158.root
  root2 := Elkies28.K28Z041.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88574, by decide⟩ ⟨88575, by decide⟩ ⟨88576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148428) = [(88574, 2), (88575, 2), (88576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum157 (mem442 Elkies28.K28Z041.datum157 hm0) ⟨88574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum158 (mem442 Elkies28.K28Z041.datum158 hm1) ⟨88575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum159 (mem442 Elkies28.K28Z041.datum159 hm2) ⟨88576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148428

namespace Row148429
local instance : Fact (Nat.Prime 1141597) := ⟨Elkies28.K28Z041.datum160.prime⟩
noncomputable def split : SplitData 1141597 where
  t0 := Elkies28.K28Z041.datum160.translatedRoot
  t1 := Elkies28.K28Z041.datum161.translatedRoot
  t2 := Elkies28.K28Z041.datum162.translatedRoot
  exponent := Elkies28.K28Z041.datum160.exponent
  root0 := Elkies28.K28Z041.datum160.root
  root1 := Elkies28.K28Z041.datum161.root
  root2 := Elkies28.K28Z041.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88577, by decide⟩ ⟨88578, by decide⟩ ⟨88579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148429) = [(88577, 2), (88578, 2), (88579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum160 (mem442 Elkies28.K28Z041.datum160 hm0) ⟨88577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum161 (mem442 Elkies28.K28Z041.datum161 hm1) ⟨88578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum162 (mem442 Elkies28.K28Z041.datum162 hm2) ⟨88579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148429

namespace Row148430
local instance : Fact (Nat.Prime 1141633) := ⟨Elkies28.K28Z041.datum164.prime⟩
noncomputable def split : SplitData 1141633 where
  t0 := Elkies28.K28Z041.datum164.translatedRoot
  t1 := Elkies28.K28Z041.datum165.translatedRoot
  t2 := Elkies28.K28Z041.datum166.translatedRoot
  exponent := Elkies28.K28Z041.datum164.exponent
  root0 := Elkies28.K28Z041.datum164.root
  root1 := Elkies28.K28Z041.datum165.root
  root2 := Elkies28.K28Z041.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88581, by decide⟩ ⟨88582, by decide⟩ ⟨88583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148430) = [(88581, 2), (88582, 2), (88583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum164 (mem442 Elkies28.K28Z041.datum164 hm0) ⟨88581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum165 (mem442 Elkies28.K28Z041.datum165 hm1) ⟨88582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum166 (mem442 Elkies28.K28Z041.datum166 hm2) ⟨88583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148430

namespace Row148431
local instance : Fact (Nat.Prime 1141667) := ⟨Elkies28.K28Z041.datum169.prime⟩
noncomputable def split : SplitData 1141667 where
  t0 := Elkies28.K28Z041.datum169.translatedRoot
  t1 := Elkies28.K28Z041.datum170.translatedRoot
  t2 := Elkies28.K28Z041.datum171.translatedRoot
  exponent := Elkies28.K28Z041.datum169.exponent
  root0 := Elkies28.K28Z041.datum169.root
  root1 := Elkies28.K28Z041.datum170.root
  root2 := Elkies28.K28Z041.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88586, by decide⟩ ⟨88587, by decide⟩ ⟨88588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148431) = [(88586, 2), (88587, 2), (88588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum169 (mem442 Elkies28.K28Z041.datum169 hm0) ⟨88586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum170 (mem442 Elkies28.K28Z041.datum170 hm1) ⟨88587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum171 (mem442 Elkies28.K28Z041.datum171 hm2) ⟨88588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148431

namespace Row148432
local instance : Fact (Nat.Prime 1141717) := ⟨Elkies28.K28Z041.datum172.prime⟩
noncomputable def split : SplitData 1141717 where
  t0 := Elkies28.K28Z041.datum172.translatedRoot
  t1 := Elkies28.K28Z041.datum173.translatedRoot
  t2 := Elkies28.K28Z041.datum174.translatedRoot
  exponent := Elkies28.K28Z041.datum172.exponent
  root0 := Elkies28.K28Z041.datum172.root
  root1 := Elkies28.K28Z041.datum173.root
  root2 := Elkies28.K28Z041.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88589, by decide⟩ ⟨88590, by decide⟩ ⟨88591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148432) = [(88589, 2), (88590, 2), (88591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum172 (mem442 Elkies28.K28Z041.datum172 hm0) ⟨88589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum173 (mem442 Elkies28.K28Z041.datum173 hm1) ⟨88590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum174 (mem442 Elkies28.K28Z041.datum174 hm2) ⟨88591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148432

namespace Row148433
local instance : Fact (Nat.Prime 1141813) := ⟨Elkies28.K28Z041.datum175.prime⟩
noncomputable def split : SplitData 1141813 where
  t0 := Elkies28.K28Z041.datum175.translatedRoot
  t1 := Elkies28.K28Z041.datum176.translatedRoot
  t2 := Elkies28.K28Z041.datum177.translatedRoot
  exponent := Elkies28.K28Z041.datum175.exponent
  root0 := Elkies28.K28Z041.datum175.root
  root1 := Elkies28.K28Z041.datum176.root
  root2 := Elkies28.K28Z041.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88592, by decide⟩ ⟨88593, by decide⟩ ⟨88594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148433) = [(88592, 2), (88593, 2), (88594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ Elkies28.K28C442.rawData := by simp [Elkies28.K28C442.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum175 (mem442 Elkies28.K28Z041.datum175 hm0) ⟨88592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum176 (mem442 Elkies28.K28Z041.datum176 hm1) ⟨88593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum177 (mem442 Elkies28.K28Z041.datum177 hm2) ⟨88594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148433

namespace Row148434
local instance : Fact (Nat.Prime 1142017) := ⟨Elkies28.K28Z041.datum187.prime⟩
noncomputable def split : SplitData 1142017 where
  t0 := Elkies28.K28Z041.datum187.translatedRoot
  t1 := Elkies28.K28Z041.datum188.translatedRoot
  t2 := Elkies28.K28Z041.datum189.translatedRoot
  exponent := Elkies28.K28Z041.datum187.exponent
  root0 := Elkies28.K28Z041.datum187.root
  root1 := Elkies28.K28Z041.datum188.root
  root2 := Elkies28.K28Z041.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88604, by decide⟩ ⟨88605, by decide⟩ ⟨88606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148434) = [(88604, 2), (88605, 2), (88606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum187 (mem443 Elkies28.K28Z041.datum187 hm0) ⟨88604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum188 (mem443 Elkies28.K28Z041.datum188 hm1) ⟨88605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum189 (mem443 Elkies28.K28Z041.datum189 hm2) ⟨88606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148434

namespace Row148435
local instance : Fact (Nat.Prime 1142287) := ⟨Elkies28.K28Z041.datum199.prime⟩
noncomputable def split : SplitData 1142287 where
  t0 := Elkies28.K28Z041.datum199.translatedRoot
  t1 := Elkies28.K28Z041.datum200.translatedRoot
  t2 := Elkies28.K28Z041.datum201.translatedRoot
  exponent := Elkies28.K28Z041.datum199.exponent
  root0 := Elkies28.K28Z041.datum199.root
  root1 := Elkies28.K28Z041.datum200.root
  root2 := Elkies28.K28Z041.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88616, by decide⟩ ⟨88617, by decide⟩ ⟨88618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148435) = [(88616, 2), (88617, 2), (88618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum199 (mem443 Elkies28.K28Z041.datum199 hm0) ⟨88616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum200 (mem443 Elkies28.K28Z041.datum200 hm1) ⟨88617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum201 (mem443 Elkies28.K28Z041.datum201 hm2) ⟨88618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148435

namespace Row148436
local instance : Fact (Nat.Prime 1142321) := ⟨Elkies28.K28Z041.datum203.prime⟩
noncomputable def split : SplitData 1142321 where
  t0 := Elkies28.K28Z041.datum203.translatedRoot
  t1 := Elkies28.K28Z041.datum204.translatedRoot
  t2 := Elkies28.K28Z041.datum205.translatedRoot
  exponent := Elkies28.K28Z041.datum203.exponent
  root0 := Elkies28.K28Z041.datum203.root
  root1 := Elkies28.K28Z041.datum204.root
  root2 := Elkies28.K28Z041.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88620, by decide⟩ ⟨88621, by decide⟩ ⟨88622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148436) = [(88620, 2), (88621, 2), (88622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum203 (mem443 Elkies28.K28Z041.datum203 hm0) ⟨88620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum204 (mem443 Elkies28.K28Z041.datum204 hm1) ⟨88621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum205 (mem443 Elkies28.K28Z041.datum205 hm2) ⟨88622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148436

namespace Row148437
local instance : Fact (Nat.Prime 1142389) := ⟨Elkies28.K28Z041.datum210.prime⟩
noncomputable def split : SplitData 1142389 where
  t0 := Elkies28.K28Z041.datum210.translatedRoot
  t1 := Elkies28.K28Z041.datum211.translatedRoot
  t2 := Elkies28.K28Z041.datum212.translatedRoot
  exponent := Elkies28.K28Z041.datum210.exponent
  root0 := Elkies28.K28Z041.datum210.root
  root1 := Elkies28.K28Z041.datum211.root
  root2 := Elkies28.K28Z041.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88627, by decide⟩ ⟨88628, by decide⟩ ⟨88629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148437) = [(88627, 2), (88628, 2), (88629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum210 (mem443 Elkies28.K28Z041.datum210 hm0) ⟨88627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum211 (mem443 Elkies28.K28Z041.datum211 hm1) ⟨88628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum212 (mem443 Elkies28.K28Z041.datum212 hm2) ⟨88629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148437

namespace Row148438
local instance : Fact (Nat.Prime 1142509) := ⟨Elkies28.K28Z041.datum217.prime⟩
noncomputable def split : SplitData 1142509 where
  t0 := Elkies28.K28Z041.datum217.translatedRoot
  t1 := Elkies28.K28Z041.datum218.translatedRoot
  t2 := Elkies28.K28Z041.datum219.translatedRoot
  exponent := Elkies28.K28Z041.datum217.exponent
  root0 := Elkies28.K28Z041.datum217.root
  root1 := Elkies28.K28Z041.datum218.root
  root2 := Elkies28.K28Z041.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88634, by decide⟩ ⟨88635, by decide⟩ ⟨88636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148438) = [(88634, 2), (88635, 2), (88636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum217 (mem443 Elkies28.K28Z041.datum217 hm0) ⟨88634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum218 (mem443 Elkies28.K28Z041.datum218 hm1) ⟨88635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum219 (mem443 Elkies28.K28Z041.datum219 hm2) ⟨88636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148438

namespace Row148439
local instance : Fact (Nat.Prime 1142809) := ⟨Elkies28.K28Z041.datum228.prime⟩
noncomputable def split : SplitData 1142809 where
  t0 := Elkies28.K28Z041.datum228.translatedRoot
  t1 := Elkies28.K28Z041.datum229.translatedRoot
  t2 := Elkies28.K28Z041.datum230.translatedRoot
  exponent := Elkies28.K28Z041.datum228.exponent
  root0 := Elkies28.K28Z041.datum228.root
  root1 := Elkies28.K28Z041.datum229.root
  root2 := Elkies28.K28Z041.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88645, by decide⟩ ⟨88646, by decide⟩ ⟨88647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148439) = [(88645, 2), (88646, 2), (88647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum228 (mem443 Elkies28.K28Z041.datum228 hm0) ⟨88645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum229 (mem443 Elkies28.K28Z041.datum229 hm1) ⟨88646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum230 (mem443 Elkies28.K28Z041.datum230 hm2) ⟨88647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148439

namespace Row148440
local instance : Fact (Nat.Prime 1143019) := ⟨Elkies28.K28Z041.datum242.prime⟩
noncomputable def split : SplitData 1143019 where
  t0 := Elkies28.K28Z041.datum242.translatedRoot
  t1 := Elkies28.K28Z041.datum243.translatedRoot
  t2 := Elkies28.K28Z041.datum244.translatedRoot
  exponent := Elkies28.K28Z041.datum242.exponent
  root0 := Elkies28.K28Z041.datum242.root
  root1 := Elkies28.K28Z041.datum243.root
  root2 := Elkies28.K28Z041.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88659, by decide⟩ ⟨88660, by decide⟩ ⟨88661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148440) = [(88659, 2), (88660, 2), (88661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum242 (mem443 Elkies28.K28Z041.datum242 hm0) ⟨88659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum243 (mem443 Elkies28.K28Z041.datum243 hm1) ⟨88660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum244 (mem443 Elkies28.K28Z041.datum244 hm2) ⟨88661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148440

namespace Row148441
local instance : Fact (Nat.Prime 1143049) := ⟨Elkies28.K28Z041.datum246.prime⟩
noncomputable def split : SplitData 1143049 where
  t0 := Elkies28.K28Z041.datum246.translatedRoot
  t1 := Elkies28.K28Z041.datum247.translatedRoot
  t2 := Elkies28.K28Z041.datum248.translatedRoot
  exponent := Elkies28.K28Z041.datum246.exponent
  root0 := Elkies28.K28Z041.datum246.root
  root1 := Elkies28.K28Z041.datum247.root
  root2 := Elkies28.K28Z041.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88663, by decide⟩ ⟨88664, by decide⟩ ⟨88665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148441) = [(88663, 2), (88664, 2), (88665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum246 (mem443 Elkies28.K28Z041.datum246 hm0) ⟨88663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum247 (mem443 Elkies28.K28Z041.datum247 hm1) ⟨88664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum248 (mem443 Elkies28.K28Z041.datum248 hm2) ⟨88665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148441

namespace Row148442
local instance : Fact (Nat.Prime 1143053) := ⟨Elkies28.K28Z041.datum249.prime⟩
noncomputable def split : SplitData 1143053 where
  t0 := Elkies28.K28Z041.datum249.translatedRoot
  t1 := Elkies28.K28Z041.datum250.translatedRoot
  t2 := Elkies28.K28Z041.datum251.translatedRoot
  exponent := Elkies28.K28Z041.datum249.exponent
  root0 := Elkies28.K28Z041.datum249.root
  root1 := Elkies28.K28Z041.datum250.root
  root2 := Elkies28.K28Z041.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88666, by decide⟩ ⟨88667, by decide⟩ ⟨88668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148442) = [(88666, 2), (88667, 2), (88668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum249 (mem443 Elkies28.K28Z041.datum249 hm0) ⟨88666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum250 (mem443 Elkies28.K28Z041.datum250 hm1) ⟨88667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum251 (mem443 Elkies28.K28Z041.datum251 hm2) ⟨88668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148442

namespace Row148443
local instance : Fact (Nat.Prime 1143071) := ⟨Elkies28.K28Z041.datum254.prime⟩
noncomputable def split : SplitData 1143071 where
  t0 := Elkies28.K28Z041.datum254.translatedRoot
  t1 := Elkies28.K28Z041.datum255.translatedRoot
  t2 := Elkies28.K28Z041.datum256.translatedRoot
  exponent := Elkies28.K28Z041.datum254.exponent
  root0 := Elkies28.K28Z041.datum254.root
  root1 := Elkies28.K28Z041.datum255.root
  root2 := Elkies28.K28Z041.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88671, by decide⟩ ⟨88672, by decide⟩ ⟨88673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148443) = [(88671, 2), (88672, 2), (88673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum254 (mem443 Elkies28.K28Z041.datum254 hm0) ⟨88671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum255 (mem443 Elkies28.K28Z041.datum255 hm1) ⟨88672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum256 (mem443 Elkies28.K28Z041.datum256 hm2) ⟨88673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148443

namespace Row148444
local instance : Fact (Nat.Prime 1143113) := ⟨Elkies28.K28Z041.datum258.prime⟩
noncomputable def split : SplitData 1143113 where
  t0 := Elkies28.K28Z041.datum258.translatedRoot
  t1 := Elkies28.K28Z041.datum259.translatedRoot
  t2 := Elkies28.K28Z041.datum260.translatedRoot
  exponent := Elkies28.K28Z041.datum258.exponent
  root0 := Elkies28.K28Z041.datum258.root
  root1 := Elkies28.K28Z041.datum259.root
  root2 := Elkies28.K28Z041.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88675, by decide⟩ ⟨88676, by decide⟩ ⟨88677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148444) = [(88675, 2), (88676, 2), (88677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum258 (mem443 Elkies28.K28Z041.datum258 hm0) ⟨88675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum259 (mem443 Elkies28.K28Z041.datum259 hm1) ⟨88676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum260 (mem443 Elkies28.K28Z041.datum260 hm2) ⟨88677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148444

namespace Row148445
local instance : Fact (Nat.Prime 1143269) := ⟨Elkies28.K28Z041.datum266.prime⟩
noncomputable def split : SplitData 1143269 where
  t0 := Elkies28.K28Z041.datum266.translatedRoot
  t1 := Elkies28.K28Z041.datum267.translatedRoot
  t2 := Elkies28.K28Z041.datum268.translatedRoot
  exponent := Elkies28.K28Z041.datum266.exponent
  root0 := Elkies28.K28Z041.datum266.root
  root1 := Elkies28.K28Z041.datum267.root
  root2 := Elkies28.K28Z041.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88683, by decide⟩ ⟨88684, by decide⟩ ⟨88685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148445) = [(88683, 2), (88684, 2), (88685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum266 (mem443 Elkies28.K28Z041.datum266 hm0) ⟨88683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum267 (mem443 Elkies28.K28Z041.datum267 hm1) ⟨88684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum268 (mem443 Elkies28.K28Z041.datum268 hm2) ⟨88685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148445

namespace Row148446
local instance : Fact (Nat.Prime 1143283) := ⟨Elkies28.K28Z041.datum269.prime⟩
noncomputable def split : SplitData 1143283 where
  t0 := Elkies28.K28Z041.datum269.translatedRoot
  t1 := Elkies28.K28Z041.datum270.translatedRoot
  t2 := Elkies28.K28Z041.datum271.translatedRoot
  exponent := Elkies28.K28Z041.datum269.exponent
  root0 := Elkies28.K28Z041.datum269.root
  root1 := Elkies28.K28Z041.datum270.root
  root2 := Elkies28.K28Z041.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88686, by decide⟩ ⟨88687, by decide⟩ ⟨88688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148446) = [(88686, 2), (88687, 2), (88688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum269 (mem443 Elkies28.K28Z041.datum269 hm0) ⟨88686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum270 (mem443 Elkies28.K28Z041.datum270 hm1) ⟨88687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum271 (mem443 Elkies28.K28Z041.datum271 hm2) ⟨88688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148446

namespace Row148447
local instance : Fact (Nat.Prime 1143341) := ⟨Elkies28.K28Z041.datum272.prime⟩
noncomputable def split : SplitData 1143341 where
  t0 := Elkies28.K28Z041.datum272.translatedRoot
  t1 := Elkies28.K28Z041.datum273.translatedRoot
  t2 := Elkies28.K28Z041.datum274.translatedRoot
  exponent := Elkies28.K28Z041.datum272.exponent
  root0 := Elkies28.K28Z041.datum272.root
  root1 := Elkies28.K28Z041.datum273.root
  root2 := Elkies28.K28Z041.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88689, by decide⟩ ⟨88690, by decide⟩ ⟨88691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148447) = [(88689, 2), (88690, 2), (88691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum272 (mem443 Elkies28.K28Z041.datum272 hm0) ⟨88689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum273 (mem443 Elkies28.K28Z041.datum273 hm1) ⟨88690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum274 (mem443 Elkies28.K28Z041.datum274 hm2) ⟨88691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148447

def part000 : List (Fin 149155) := [rowFin 148348, rowFin 148349, rowFin 148350, rowFin 148351, rowFin 148352, rowFin 148353, rowFin 148354, rowFin 148355, rowFin 148356, rowFin 148357]

def part001 : List (Fin 149155) := [rowFin 148358, rowFin 148359, rowFin 148360, rowFin 148361, rowFin 148362, rowFin 148363, rowFin 148364, rowFin 148365, rowFin 148366, rowFin 148367]

def part002 : List (Fin 149155) := [rowFin 148368, rowFin 148369, rowFin 148370, rowFin 148371, rowFin 148372, rowFin 148373, rowFin 148374, rowFin 148375, rowFin 148376, rowFin 148377]

def part003 : List (Fin 149155) := [rowFin 148378, rowFin 148379, rowFin 148380, rowFin 148381, rowFin 148382, rowFin 148383, rowFin 148384, rowFin 148385, rowFin 148386, rowFin 148387]

def part004 : List (Fin 149155) := [rowFin 148388, rowFin 148389, rowFin 148390, rowFin 148391, rowFin 148392, rowFin 148393, rowFin 148394, rowFin 148395, rowFin 148396, rowFin 148397]

def part005 : List (Fin 149155) := [rowFin 148398, rowFin 148399, rowFin 148400, rowFin 148401, rowFin 148402, rowFin 148403, rowFin 148404, rowFin 148405, rowFin 148406, rowFin 148407]

def part006 : List (Fin 149155) := [rowFin 148408, rowFin 148409, rowFin 148410, rowFin 148411, rowFin 148412, rowFin 148413, rowFin 148414, rowFin 148415, rowFin 148416, rowFin 148417]

def part007 : List (Fin 149155) := [rowFin 148418, rowFin 148419, rowFin 148420, rowFin 148421, rowFin 148422, rowFin 148423, rowFin 148424, rowFin 148425, rowFin 148426, rowFin 148427]

def part008 : List (Fin 149155) := [rowFin 148428, rowFin 148429, rowFin 148430, rowFin 148431, rowFin 148432, rowFin 148433, rowFin 148434, rowFin 148435, rowFin 148436, rowFin 148437]

def part009 : List (Fin 149155) := [rowFin 148438, rowFin 148439, rowFin 148440, rowFin 148441, rowFin 148442, rowFin 148443, rowFin 148444, rowFin 148445, rowFin 148446, rowFin 148447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148348.done (And.intro Row148349.done (And.intro Row148350.done (And.intro Row148351.done (And.intro Row148352.done (And.intro Row148353.done (And.intro Row148354.done (And.intro Row148355.done (And.intro Row148356.done (Row148357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148358.done (And.intro Row148359.done (And.intro Row148360.done (And.intro Row148361.done (And.intro Row148362.done (And.intro Row148363.done (And.intro Row148364.done (And.intro Row148365.done (And.intro Row148366.done (Row148367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148368.done (And.intro Row148369.done (And.intro Row148370.done (And.intro Row148371.done (And.intro Row148372.done (And.intro Row148373.done (And.intro Row148374.done (And.intro Row148375.done (And.intro Row148376.done (Row148377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148378.done (And.intro Row148379.done (And.intro Row148380.done (And.intro Row148381.done (And.intro Row148382.done (And.intro Row148383.done (And.intro Row148384.done (And.intro Row148385.done (And.intro Row148386.done (Row148387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148388.done (And.intro Row148389.done (And.intro Row148390.done (And.intro Row148391.done (And.intro Row148392.done (And.intro Row148393.done (And.intro Row148394.done (And.intro Row148395.done (And.intro Row148396.done (Row148397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148398.done (And.intro Row148399.done (And.intro Row148400.done (And.intro Row148401.done (And.intro Row148402.done (And.intro Row148403.done (And.intro Row148404.done (And.intro Row148405.done (And.intro Row148406.done (Row148407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148408.done (And.intro Row148409.done (And.intro Row148410.done (And.intro Row148411.done (And.intro Row148412.done (And.intro Row148413.done (And.intro Row148414.done (And.intro Row148415.done (And.intro Row148416.done (Row148417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148418.done (And.intro Row148419.done (And.intro Row148420.done (And.intro Row148421.done (And.intro Row148422.done (And.intro Row148423.done (And.intro Row148424.done (And.intro Row148425.done (And.intro Row148426.done (Row148427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148428.done (And.intro Row148429.done (And.intro Row148430.done (And.intro Row148431.done (And.intro Row148432.done (And.intro Row148433.done (And.intro Row148434.done (And.intro Row148435.done (And.intro Row148436.done (Row148437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148438.done (And.intro Row148439.done (And.intro Row148440.done (And.intro Row148441.done (And.intro Row148442.done (And.intro Row148443.done (And.intro Row148444.done (And.intro Row148445.done (And.intro Row148446.done (Row148447.done)))))))))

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
end Elkies28.ScalarShards.G148
