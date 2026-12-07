import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z004
import roots.K28Z005

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G088
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem260 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C260.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem261 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C261.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem262 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C262.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem263 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C263.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row142348
local instance : Fact (Nat.Prime 643217) := ⟨Elkies28.K28Z004.datum743.prime⟩
noncomputable def split : SplitData 643217 where
  t0 := Elkies28.K28Z004.datum743.translatedRoot
  t1 := Elkies28.K28Z004.datum744.translatedRoot
  t2 := Elkies28.K28Z004.datum745.translatedRoot
  exponent := Elkies28.K28Z004.datum743.exponent
  root0 := Elkies28.K28Z004.datum743.root
  root1 := Elkies28.K28Z004.datum744.root
  root2 := Elkies28.K28Z004.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52160, by decide⟩ ⟨52161, by decide⟩ ⟨52162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142348) = [(52160, 2), (52161, 2), (52162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum743 (mem260 Elkies28.K28Z004.datum743 hm0) ⟨52160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum744 (mem260 Elkies28.K28Z004.datum744 hm1) ⟨52161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum745 (mem260 Elkies28.K28Z004.datum745 hm2) ⟨52162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142348

namespace Row142349
local instance : Fact (Nat.Prime 643243) := ⟨Elkies28.K28Z004.datum747.prime⟩
noncomputable def split : SplitData 643243 where
  t0 := Elkies28.K28Z004.datum747.translatedRoot
  t1 := Elkies28.K28Z004.datum748.translatedRoot
  t2 := Elkies28.K28Z004.datum749.translatedRoot
  exponent := Elkies28.K28Z004.datum747.exponent
  root0 := Elkies28.K28Z004.datum747.root
  root1 := Elkies28.K28Z004.datum748.root
  root2 := Elkies28.K28Z004.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52164, by decide⟩ ⟨52165, by decide⟩ ⟨52166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142349) = [(52164, 2), (52165, 2), (52166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum747 (mem260 Elkies28.K28Z004.datum747 hm0) ⟨52164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum748 (mem260 Elkies28.K28Z004.datum748 hm1) ⟨52165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum749 (mem260 Elkies28.K28Z004.datum749 hm2) ⟨52166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142349

namespace Row142350
local instance : Fact (Nat.Prime 643453) := ⟨Elkies28.K28Z004.datum754.prime⟩
noncomputable def split : SplitData 643453 where
  t0 := Elkies28.K28Z004.datum754.translatedRoot
  t1 := Elkies28.K28Z004.datum755.translatedRoot
  t2 := Elkies28.K28Z004.datum756.translatedRoot
  exponent := Elkies28.K28Z004.datum754.exponent
  root0 := Elkies28.K28Z004.datum754.root
  root1 := Elkies28.K28Z004.datum755.root
  root2 := Elkies28.K28Z004.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52171, by decide⟩ ⟨52172, by decide⟩ ⟨52173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142350) = [(52171, 2), (52172, 2), (52173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum754 (mem260 Elkies28.K28Z004.datum754 hm0) ⟨52171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum755 (mem260 Elkies28.K28Z004.datum755 hm1) ⟨52172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum756 (mem260 Elkies28.K28Z004.datum756 hm2) ⟨52173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142350

namespace Row142351
local instance : Fact (Nat.Prime 643507) := ⟨Elkies28.K28Z004.datum758.prime⟩
noncomputable def split : SplitData 643507 where
  t0 := Elkies28.K28Z004.datum758.translatedRoot
  t1 := Elkies28.K28Z004.datum759.translatedRoot
  t2 := Elkies28.K28Z004.datum760.translatedRoot
  exponent := Elkies28.K28Z004.datum758.exponent
  root0 := Elkies28.K28Z004.datum758.root
  root1 := Elkies28.K28Z004.datum759.root
  root2 := Elkies28.K28Z004.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52175, by decide⟩ ⟨52176, by decide⟩ ⟨52177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142351) = [(52175, 2), (52176, 2), (52177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum758 (mem260 Elkies28.K28Z004.datum758 hm0) ⟨52175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum759 (mem260 Elkies28.K28Z004.datum759 hm1) ⟨52176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum760 (mem260 Elkies28.K28Z004.datum760 hm2) ⟨52177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142351

namespace Row142352
local instance : Fact (Nat.Prime 643523) := ⟨Elkies28.K28Z004.datum761.prime⟩
noncomputable def split : SplitData 643523 where
  t0 := Elkies28.K28Z004.datum761.translatedRoot
  t1 := Elkies28.K28Z004.datum762.translatedRoot
  t2 := Elkies28.K28Z004.datum763.translatedRoot
  exponent := Elkies28.K28Z004.datum761.exponent
  root0 := Elkies28.K28Z004.datum761.root
  root1 := Elkies28.K28Z004.datum762.root
  root2 := Elkies28.K28Z004.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52178, by decide⟩ ⟨52179, by decide⟩ ⟨52180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142352) = [(52178, 2), (52179, 2), (52180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum761 (mem260 Elkies28.K28Z004.datum761 hm0) ⟨52178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum762 (mem260 Elkies28.K28Z004.datum762 hm1) ⟨52179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum763 (mem260 Elkies28.K28Z004.datum763 hm2) ⟨52180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142352

namespace Row142353
local instance : Fact (Nat.Prime 643583) := ⟨Elkies28.K28Z004.datum766.prime⟩
noncomputable def split : SplitData 643583 where
  t0 := Elkies28.K28Z004.datum766.translatedRoot
  t1 := Elkies28.K28Z004.datum767.translatedRoot
  t2 := Elkies28.K28Z004.datum768.translatedRoot
  exponent := Elkies28.K28Z004.datum766.exponent
  root0 := Elkies28.K28Z004.datum766.root
  root1 := Elkies28.K28Z004.datum767.root
  root2 := Elkies28.K28Z004.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52183, by decide⟩ ⟨52184, by decide⟩ ⟨52185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142353) = [(52183, 2), (52184, 2), (52185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum766 (mem260 Elkies28.K28Z004.datum766 hm0) ⟨52183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum767 (mem260 Elkies28.K28Z004.datum767 hm1) ⟨52184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum768 (mem260 Elkies28.K28Z004.datum768 hm2) ⟨52185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142353

namespace Row142354
local instance : Fact (Nat.Prime 643633) := ⟨Elkies28.K28Z004.datum771.prime⟩
noncomputable def split : SplitData 643633 where
  t0 := Elkies28.K28Z004.datum771.translatedRoot
  t1 := Elkies28.K28Z004.datum772.translatedRoot
  t2 := Elkies28.K28Z004.datum773.translatedRoot
  exponent := Elkies28.K28Z004.datum771.exponent
  root0 := Elkies28.K28Z004.datum771.root
  root1 := Elkies28.K28Z004.datum772.root
  root2 := Elkies28.K28Z004.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52188, by decide⟩ ⟨52189, by decide⟩ ⟨52190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142354) = [(52188, 2), (52189, 2), (52190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum771 (mem260 Elkies28.K28Z004.datum771 hm0) ⟨52188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum772 (mem260 Elkies28.K28Z004.datum772 hm1) ⟨52189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum773 (mem260 Elkies28.K28Z004.datum773 hm2) ⟨52190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142354

namespace Row142355
local instance : Fact (Nat.Prime 643723) := ⟨Elkies28.K28Z004.datum780.prime⟩
noncomputable def split : SplitData 643723 where
  t0 := Elkies28.K28Z004.datum780.translatedRoot
  t1 := Elkies28.K28Z004.datum781.translatedRoot
  t2 := Elkies28.K28Z004.datum782.translatedRoot
  exponent := Elkies28.K28Z004.datum780.exponent
  root0 := Elkies28.K28Z004.datum780.root
  root1 := Elkies28.K28Z004.datum781.root
  root2 := Elkies28.K28Z004.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52197, by decide⟩ ⟨52198, by decide⟩ ⟨52199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142355) = [(52197, 2), (52198, 2), (52199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ Elkies28.K28C260.rawData := by simp [Elkies28.K28C260.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum780 (mem260 Elkies28.K28Z004.datum780 hm0) ⟨52197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum781 (mem260 Elkies28.K28Z004.datum781 hm1) ⟨52198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum782 (mem260 Elkies28.K28Z004.datum782 hm2) ⟨52199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142355

namespace Row142356
local instance : Fact (Nat.Prime 643781) := ⟨Elkies28.K28Z004.datum785.prime⟩
noncomputable def split : SplitData 643781 where
  t0 := Elkies28.K28Z004.datum785.translatedRoot
  t1 := Elkies28.K28Z004.datum786.translatedRoot
  t2 := Elkies28.K28Z004.datum787.translatedRoot
  exponent := Elkies28.K28Z004.datum785.exponent
  root0 := Elkies28.K28Z004.datum785.root
  root1 := Elkies28.K28Z004.datum786.root
  root2 := Elkies28.K28Z004.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52202, by decide⟩ ⟨52203, by decide⟩ ⟨52204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142356) = [(52202, 2), (52203, 2), (52204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum785 (mem261 Elkies28.K28Z004.datum785 hm0) ⟨52202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum786 (mem261 Elkies28.K28Z004.datum786 hm1) ⟨52203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum787 (mem261 Elkies28.K28Z004.datum787 hm2) ⟨52204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142356

namespace Row142357
local instance : Fact (Nat.Prime 643879) := ⟨Elkies28.K28Z004.datum790.prime⟩
noncomputable def split : SplitData 643879 where
  t0 := Elkies28.K28Z004.datum790.translatedRoot
  t1 := Elkies28.K28Z004.datum791.translatedRoot
  t2 := Elkies28.K28Z004.datum792.translatedRoot
  exponent := Elkies28.K28Z004.datum790.exponent
  root0 := Elkies28.K28Z004.datum790.root
  root1 := Elkies28.K28Z004.datum791.root
  root2 := Elkies28.K28Z004.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52207, by decide⟩ ⟨52208, by decide⟩ ⟨52209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142357) = [(52207, 2), (52208, 2), (52209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum790 (mem261 Elkies28.K28Z004.datum790 hm0) ⟨52207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum791 (mem261 Elkies28.K28Z004.datum791 hm1) ⟨52208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum792 (mem261 Elkies28.K28Z004.datum792 hm2) ⟨52209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142357

namespace Row142358
local instance : Fact (Nat.Prime 643957) := ⟨Elkies28.K28Z004.datum796.prime⟩
noncomputable def split : SplitData 643957 where
  t0 := Elkies28.K28Z004.datum796.translatedRoot
  t1 := Elkies28.K28Z004.datum797.translatedRoot
  t2 := Elkies28.K28Z004.datum798.translatedRoot
  exponent := Elkies28.K28Z004.datum796.exponent
  root0 := Elkies28.K28Z004.datum796.root
  root1 := Elkies28.K28Z004.datum797.root
  root2 := Elkies28.K28Z004.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52213, by decide⟩ ⟨52214, by decide⟩ ⟨52215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142358) = [(52213, 2), (52214, 2), (52215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum796 (mem261 Elkies28.K28Z004.datum796 hm0) ⟨52213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum797 (mem261 Elkies28.K28Z004.datum797 hm1) ⟨52214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum798 (mem261 Elkies28.K28Z004.datum798 hm2) ⟨52215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142358

namespace Row142359
local instance : Fact (Nat.Prime 644057) := ⟨Elkies28.K28Z004.datum804.prime⟩
noncomputable def split : SplitData 644057 where
  t0 := Elkies28.K28Z004.datum804.translatedRoot
  t1 := Elkies28.K28Z004.datum805.translatedRoot
  t2 := Elkies28.K28Z004.datum806.translatedRoot
  exponent := Elkies28.K28Z004.datum804.exponent
  root0 := Elkies28.K28Z004.datum804.root
  root1 := Elkies28.K28Z004.datum805.root
  root2 := Elkies28.K28Z004.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52221, by decide⟩ ⟨52222, by decide⟩ ⟨52223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142359) = [(52221, 2), (52222, 2), (52223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum804 (mem261 Elkies28.K28Z004.datum804 hm0) ⟨52221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum805 (mem261 Elkies28.K28Z004.datum805 hm1) ⟨52222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum806 (mem261 Elkies28.K28Z004.datum806 hm2) ⟨52223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142359

namespace Row142360
local instance : Fact (Nat.Prime 644117) := ⟨Elkies28.K28Z004.datum809.prime⟩
noncomputable def split : SplitData 644117 where
  t0 := Elkies28.K28Z004.datum809.translatedRoot
  t1 := Elkies28.K28Z004.datum810.translatedRoot
  t2 := Elkies28.K28Z004.datum811.translatedRoot
  exponent := Elkies28.K28Z004.datum809.exponent
  root0 := Elkies28.K28Z004.datum809.root
  root1 := Elkies28.K28Z004.datum810.root
  root2 := Elkies28.K28Z004.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52226, by decide⟩ ⟨52227, by decide⟩ ⟨52228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142360) = [(52226, 2), (52227, 2), (52228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum809 (mem261 Elkies28.K28Z004.datum809 hm0) ⟨52226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum810 (mem261 Elkies28.K28Z004.datum810 hm1) ⟨52227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum811 (mem261 Elkies28.K28Z004.datum811 hm2) ⟨52228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142360

namespace Row142361
local instance : Fact (Nat.Prime 644129) := ⟨Elkies28.K28Z004.datum812.prime⟩
noncomputable def split : SplitData 644129 where
  t0 := Elkies28.K28Z004.datum812.translatedRoot
  t1 := Elkies28.K28Z004.datum813.translatedRoot
  t2 := Elkies28.K28Z004.datum814.translatedRoot
  exponent := Elkies28.K28Z004.datum812.exponent
  root0 := Elkies28.K28Z004.datum812.root
  root1 := Elkies28.K28Z004.datum813.root
  root2 := Elkies28.K28Z004.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52229, by decide⟩ ⟨52230, by decide⟩ ⟨52231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142361) = [(52229, 2), (52230, 2), (52231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum812 (mem261 Elkies28.K28Z004.datum812 hm0) ⟨52229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum813 (mem261 Elkies28.K28Z004.datum813 hm1) ⟨52230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum814 (mem261 Elkies28.K28Z004.datum814 hm2) ⟨52231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142361

namespace Row142362
local instance : Fact (Nat.Prime 644131) := ⟨Elkies28.K28Z004.datum815.prime⟩
noncomputable def split : SplitData 644131 where
  t0 := Elkies28.K28Z004.datum815.translatedRoot
  t1 := Elkies28.K28Z004.datum816.translatedRoot
  t2 := Elkies28.K28Z004.datum817.translatedRoot
  exponent := Elkies28.K28Z004.datum815.exponent
  root0 := Elkies28.K28Z004.datum815.root
  root1 := Elkies28.K28Z004.datum816.root
  root2 := Elkies28.K28Z004.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52232, by decide⟩ ⟨52233, by decide⟩ ⟨52234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142362) = [(52232, 2), (52233, 2), (52234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum815 (mem261 Elkies28.K28Z004.datum815 hm0) ⟨52232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum816 (mem261 Elkies28.K28Z004.datum816 hm1) ⟨52233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum817 (mem261 Elkies28.K28Z004.datum817 hm2) ⟨52234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142362

namespace Row142363
local instance : Fact (Nat.Prime 644297) := ⟨Elkies28.K28Z004.datum828.prime⟩
noncomputable def split : SplitData 644297 where
  t0 := Elkies28.K28Z004.datum828.translatedRoot
  t1 := Elkies28.K28Z004.datum829.translatedRoot
  t2 := Elkies28.K28Z004.datum830.translatedRoot
  exponent := Elkies28.K28Z004.datum828.exponent
  root0 := Elkies28.K28Z004.datum828.root
  root1 := Elkies28.K28Z004.datum829.root
  root2 := Elkies28.K28Z004.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52245, by decide⟩ ⟨52246, by decide⟩ ⟨52247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142363) = [(52245, 2), (52246, 2), (52247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum828 (mem261 Elkies28.K28Z004.datum828 hm0) ⟨52245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum829 (mem261 Elkies28.K28Z004.datum829 hm1) ⟨52246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum830 (mem261 Elkies28.K28Z004.datum830 hm2) ⟨52247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142363

namespace Row142364
local instance : Fact (Nat.Prime 644353) := ⟨Elkies28.K28Z004.datum833.prime⟩
noncomputable def split : SplitData 644353 where
  t0 := Elkies28.K28Z004.datum833.translatedRoot
  t1 := Elkies28.K28Z004.datum834.translatedRoot
  t2 := Elkies28.K28Z004.datum835.translatedRoot
  exponent := Elkies28.K28Z004.datum833.exponent
  root0 := Elkies28.K28Z004.datum833.root
  root1 := Elkies28.K28Z004.datum834.root
  root2 := Elkies28.K28Z004.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52250, by decide⟩ ⟨52251, by decide⟩ ⟨52252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142364) = [(52250, 2), (52251, 2), (52252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum833 (mem261 Elkies28.K28Z004.datum833 hm0) ⟨52250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum834 (mem261 Elkies28.K28Z004.datum834 hm1) ⟨52251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum835 (mem261 Elkies28.K28Z004.datum835 hm2) ⟨52252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142364

namespace Row142365
local instance : Fact (Nat.Prime 644411) := ⟨Elkies28.K28Z004.datum840.prime⟩
noncomputable def split : SplitData 644411 where
  t0 := Elkies28.K28Z004.datum840.translatedRoot
  t1 := Elkies28.K28Z004.datum841.translatedRoot
  t2 := Elkies28.K28Z004.datum842.translatedRoot
  exponent := Elkies28.K28Z004.datum840.exponent
  root0 := Elkies28.K28Z004.datum840.root
  root1 := Elkies28.K28Z004.datum841.root
  root2 := Elkies28.K28Z004.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52257, by decide⟩ ⟨52258, by decide⟩ ⟨52259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142365) = [(52257, 2), (52258, 2), (52259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum840 (mem261 Elkies28.K28Z004.datum840 hm0) ⟨52257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum841 (mem261 Elkies28.K28Z004.datum841 hm1) ⟨52258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum842 (mem261 Elkies28.K28Z004.datum842 hm2) ⟨52259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142365

namespace Row142366
local instance : Fact (Nat.Prime 644447) := ⟨Elkies28.K28Z004.datum843.prime⟩
noncomputable def split : SplitData 644447 where
  t0 := Elkies28.K28Z004.datum843.translatedRoot
  t1 := Elkies28.K28Z004.datum844.translatedRoot
  t2 := Elkies28.K28Z004.datum845.translatedRoot
  exponent := Elkies28.K28Z004.datum843.exponent
  root0 := Elkies28.K28Z004.datum843.root
  root1 := Elkies28.K28Z004.datum844.root
  root2 := Elkies28.K28Z004.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52260, by decide⟩ ⟨52261, by decide⟩ ⟨52262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142366) = [(52260, 2), (52261, 2), (52262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum843 (mem261 Elkies28.K28Z004.datum843 hm0) ⟨52260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum844 (mem261 Elkies28.K28Z004.datum844 hm1) ⟨52261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum845 (mem261 Elkies28.K28Z004.datum845 hm2) ⟨52262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142366

namespace Row142367
local instance : Fact (Nat.Prime 644531) := ⟨Elkies28.K28Z004.datum850.prime⟩
noncomputable def split : SplitData 644531 where
  t0 := Elkies28.K28Z004.datum850.translatedRoot
  t1 := Elkies28.K28Z004.datum851.translatedRoot
  t2 := Elkies28.K28Z004.datum852.translatedRoot
  exponent := Elkies28.K28Z004.datum850.exponent
  root0 := Elkies28.K28Z004.datum850.root
  root1 := Elkies28.K28Z004.datum851.root
  root2 := Elkies28.K28Z004.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52267, by decide⟩ ⟨52268, by decide⟩ ⟨52269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142367) = [(52267, 2), (52268, 2), (52269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum850 (mem261 Elkies28.K28Z004.datum850 hm0) ⟨52267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum851 (mem261 Elkies28.K28Z004.datum851 hm1) ⟨52268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum852 (mem261 Elkies28.K28Z004.datum852 hm2) ⟨52269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142367

namespace Row142368
local instance : Fact (Nat.Prime 644549) := ⟨Elkies28.K28Z004.datum853.prime⟩
noncomputable def split : SplitData 644549 where
  t0 := Elkies28.K28Z004.datum853.translatedRoot
  t1 := Elkies28.K28Z004.datum854.translatedRoot
  t2 := Elkies28.K28Z004.datum855.translatedRoot
  exponent := Elkies28.K28Z004.datum853.exponent
  root0 := Elkies28.K28Z004.datum853.root
  root1 := Elkies28.K28Z004.datum854.root
  root2 := Elkies28.K28Z004.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52270, by decide⟩ ⟨52271, by decide⟩ ⟨52272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142368) = [(52270, 2), (52271, 2), (52272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum853 (mem261 Elkies28.K28Z004.datum853 hm0) ⟨52270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum854 (mem261 Elkies28.K28Z004.datum854 hm1) ⟨52271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum855 (mem261 Elkies28.K28Z004.datum855 hm2) ⟨52272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142368

namespace Row142369
local instance : Fact (Nat.Prime 644557) := ⟨Elkies28.K28Z004.datum856.prime⟩
noncomputable def split : SplitData 644557 where
  t0 := Elkies28.K28Z004.datum856.translatedRoot
  t1 := Elkies28.K28Z004.datum857.translatedRoot
  t2 := Elkies28.K28Z004.datum858.translatedRoot
  exponent := Elkies28.K28Z004.datum856.exponent
  root0 := Elkies28.K28Z004.datum856.root
  root1 := Elkies28.K28Z004.datum857.root
  root2 := Elkies28.K28Z004.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52273, by decide⟩ ⟨52274, by decide⟩ ⟨52275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142369) = [(52273, 2), (52274, 2), (52275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum856 (mem261 Elkies28.K28Z004.datum856 hm0) ⟨52273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum857 (mem261 Elkies28.K28Z004.datum857 hm1) ⟨52274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum858 (mem261 Elkies28.K28Z004.datum858 hm2) ⟨52275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142369

namespace Row142370
local instance : Fact (Nat.Prime 644669) := ⟨Elkies28.K28Z004.datum866.prime⟩
noncomputable def split : SplitData 644669 where
  t0 := Elkies28.K28Z004.datum866.translatedRoot
  t1 := Elkies28.K28Z004.datum867.translatedRoot
  t2 := Elkies28.K28Z004.datum868.translatedRoot
  exponent := Elkies28.K28Z004.datum866.exponent
  root0 := Elkies28.K28Z004.datum866.root
  root1 := Elkies28.K28Z004.datum867.root
  root2 := Elkies28.K28Z004.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52283, by decide⟩ ⟨52284, by decide⟩ ⟨52285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142370) = [(52283, 2), (52284, 2), (52285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum866 (mem261 Elkies28.K28Z004.datum866 hm0) ⟨52283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum867 (mem261 Elkies28.K28Z004.datum867 hm1) ⟨52284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum868 (mem261 Elkies28.K28Z004.datum868 hm2) ⟨52285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142370

namespace Row142371
local instance : Fact (Nat.Prime 644687) := ⟨Elkies28.K28Z004.datum870.prime⟩
noncomputable def split : SplitData 644687 where
  t0 := Elkies28.K28Z004.datum870.translatedRoot
  t1 := Elkies28.K28Z004.datum871.translatedRoot
  t2 := Elkies28.K28Z004.datum872.translatedRoot
  exponent := Elkies28.K28Z004.datum870.exponent
  root0 := Elkies28.K28Z004.datum870.root
  root1 := Elkies28.K28Z004.datum871.root
  root2 := Elkies28.K28Z004.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52287, by decide⟩ ⟨52288, by decide⟩ ⟨52289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142371) = [(52287, 2), (52288, 2), (52289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum870 (mem261 Elkies28.K28Z004.datum870 hm0) ⟨52287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum871 (mem261 Elkies28.K28Z004.datum871 hm1) ⟨52288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum872 (mem261 Elkies28.K28Z004.datum872 hm2) ⟨52289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142371

namespace Row142372
local instance : Fact (Nat.Prime 644717) := ⟨Elkies28.K28Z004.datum874.prime⟩
noncomputable def split : SplitData 644717 where
  t0 := Elkies28.K28Z004.datum874.translatedRoot
  t1 := Elkies28.K28Z004.datum875.translatedRoot
  t2 := Elkies28.K28Z004.datum876.translatedRoot
  exponent := Elkies28.K28Z004.datum874.exponent
  root0 := Elkies28.K28Z004.datum874.root
  root1 := Elkies28.K28Z004.datum875.root
  root2 := Elkies28.K28Z004.datum876.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52291, by decide⟩ ⟨52292, by decide⟩ ⟨52293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142372) = [(52291, 2), (52292, 2), (52293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum874 (mem261 Elkies28.K28Z004.datum874 hm0) ⟨52291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum875 (mem261 Elkies28.K28Z004.datum875 hm1) ⟨52292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum876 (mem261 Elkies28.K28Z004.datum876 hm2) ⟨52293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142372

namespace Row142373
local instance : Fact (Nat.Prime 644783) := ⟨Elkies28.K28Z004.datum880.prime⟩
noncomputable def split : SplitData 644783 where
  t0 := Elkies28.K28Z004.datum880.translatedRoot
  t1 := Elkies28.K28Z004.datum881.translatedRoot
  t2 := Elkies28.K28Z004.datum882.translatedRoot
  exponent := Elkies28.K28Z004.datum880.exponent
  root0 := Elkies28.K28Z004.datum880.root
  root1 := Elkies28.K28Z004.datum881.root
  root2 := Elkies28.K28Z004.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52297, by decide⟩ ⟨52298, by decide⟩ ⟨52299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142373) = [(52297, 2), (52298, 2), (52299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum880 (mem261 Elkies28.K28Z004.datum880 hm0) ⟨52297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum881 (mem261 Elkies28.K28Z004.datum881 hm1) ⟨52298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum882 (mem261 Elkies28.K28Z004.datum882 hm2) ⟨52299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142373

namespace Row142374
local instance : Fact (Nat.Prime 644789) := ⟨Elkies28.K28Z004.datum883.prime⟩
noncomputable def split : SplitData 644789 where
  t0 := Elkies28.K28Z004.datum883.translatedRoot
  t1 := Elkies28.K28Z004.datum884.translatedRoot
  t2 := Elkies28.K28Z004.datum885.translatedRoot
  exponent := Elkies28.K28Z004.datum883.exponent
  root0 := Elkies28.K28Z004.datum883.root
  root1 := Elkies28.K28Z004.datum884.root
  root2 := Elkies28.K28Z004.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52300, by decide⟩ ⟨52301, by decide⟩ ⟨52302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142374) = [(52300, 2), (52301, 2), (52302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum883 (mem261 Elkies28.K28Z004.datum883 hm0) ⟨52300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum884 (mem261 Elkies28.K28Z004.datum884 hm1) ⟨52301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum885 (mem261 Elkies28.K28Z004.datum885 hm2) ⟨52302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142374

namespace Row142375
local instance : Fact (Nat.Prime 644911) := ⟨Elkies28.K28Z004.datum891.prime⟩
noncomputable def split : SplitData 644911 where
  t0 := Elkies28.K28Z004.datum891.translatedRoot
  t1 := Elkies28.K28Z004.datum892.translatedRoot
  t2 := Elkies28.K28Z004.datum893.translatedRoot
  exponent := Elkies28.K28Z004.datum891.exponent
  root0 := Elkies28.K28Z004.datum891.root
  root1 := Elkies28.K28Z004.datum892.root
  root2 := Elkies28.K28Z004.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52308, by decide⟩ ⟨52309, by decide⟩ ⟨52310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142375) = [(52308, 2), (52309, 2), (52310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum891 (mem261 Elkies28.K28Z004.datum891 hm0) ⟨52308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum892 (mem261 Elkies28.K28Z004.datum892 hm1) ⟨52309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum893 (mem261 Elkies28.K28Z004.datum893 hm2) ⟨52310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142375

namespace Row142376
local instance : Fact (Nat.Prime 644977) := ⟨Elkies28.K28Z004.datum895.prime⟩
noncomputable def split : SplitData 644977 where
  t0 := Elkies28.K28Z004.datum895.translatedRoot
  t1 := Elkies28.K28Z004.datum896.translatedRoot
  t2 := Elkies28.K28Z004.datum897.translatedRoot
  exponent := Elkies28.K28Z004.datum895.exponent
  root0 := Elkies28.K28Z004.datum895.root
  root1 := Elkies28.K28Z004.datum896.root
  root2 := Elkies28.K28Z004.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52312, by decide⟩ ⟨52313, by decide⟩ ⟨52314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142376) = [(52312, 2), (52313, 2), (52314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum895 (mem261 Elkies28.K28Z004.datum895 hm0) ⟨52312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum896 (mem261 Elkies28.K28Z004.datum896 hm1) ⟨52313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum897 (mem261 Elkies28.K28Z004.datum897 hm2) ⟨52314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142376

namespace Row142377
local instance : Fact (Nat.Prime 644999) := ⟨Elkies28.K28Z004.datum898.prime⟩
noncomputable def split : SplitData 644999 where
  t0 := Elkies28.K28Z004.datum898.translatedRoot
  t1 := Elkies28.K28Z004.datum899.translatedRoot
  t2 := Elkies28.K28Z004.datum900.translatedRoot
  exponent := Elkies28.K28Z004.datum898.exponent
  root0 := Elkies28.K28Z004.datum898.root
  root1 := Elkies28.K28Z004.datum899.root
  root2 := Elkies28.K28Z004.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52315, by decide⟩ ⟨52316, by decide⟩ ⟨52317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142377) = [(52315, 2), (52316, 2), (52317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum898 (mem261 Elkies28.K28Z004.datum898 hm0) ⟨52315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum899 (mem261 Elkies28.K28Z004.datum899 hm1) ⟨52316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum900 (mem261 Elkies28.K28Z004.datum900 hm2) ⟨52317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142377

namespace Row142378
local instance : Fact (Nat.Prime 645013) := ⟨Elkies28.K28Z004.datum901.prime⟩
noncomputable def split : SplitData 645013 where
  t0 := Elkies28.K28Z004.datum901.translatedRoot
  t1 := Elkies28.K28Z004.datum902.translatedRoot
  t2 := Elkies28.K28Z004.datum903.translatedRoot
  exponent := Elkies28.K28Z004.datum901.exponent
  root0 := Elkies28.K28Z004.datum901.root
  root1 := Elkies28.K28Z004.datum902.root
  root2 := Elkies28.K28Z004.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52318, by decide⟩ ⟨52319, by decide⟩ ⟨52320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142378) = [(52318, 2), (52319, 2), (52320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum901 (mem261 Elkies28.K28Z004.datum901 hm0) ⟨52318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum902 (mem261 Elkies28.K28Z004.datum902 hm1) ⟨52319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum903 (mem261 Elkies28.K28Z004.datum903 hm2) ⟨52320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142378

namespace Row142379
local instance : Fact (Nat.Prime 645019) := ⟨Elkies28.K28Z004.datum904.prime⟩
noncomputable def split : SplitData 645019 where
  t0 := Elkies28.K28Z004.datum904.translatedRoot
  t1 := Elkies28.K28Z004.datum905.translatedRoot
  t2 := Elkies28.K28Z004.datum906.translatedRoot
  exponent := Elkies28.K28Z004.datum904.exponent
  root0 := Elkies28.K28Z004.datum904.root
  root1 := Elkies28.K28Z004.datum905.root
  root2 := Elkies28.K28Z004.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52321, by decide⟩ ⟨52322, by decide⟩ ⟨52323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142379) = [(52321, 2), (52322, 2), (52323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum904 (mem261 Elkies28.K28Z004.datum904 hm0) ⟨52321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum905 (mem261 Elkies28.K28Z004.datum905 hm1) ⟨52322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum906 (mem261 Elkies28.K28Z004.datum906 hm2) ⟨52323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142379

namespace Row142380
local instance : Fact (Nat.Prime 645077) := ⟨Elkies28.K28Z004.datum910.prime⟩
noncomputable def split : SplitData 645077 where
  t0 := Elkies28.K28Z004.datum910.translatedRoot
  t1 := Elkies28.K28Z004.datum911.translatedRoot
  t2 := Elkies28.K28Z004.datum912.translatedRoot
  exponent := Elkies28.K28Z004.datum910.exponent
  root0 := Elkies28.K28Z004.datum910.root
  root1 := Elkies28.K28Z004.datum911.root
  root2 := Elkies28.K28Z004.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52327, by decide⟩ ⟨52328, by decide⟩ ⟨52329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142380) = [(52327, 2), (52328, 2), (52329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum910 (mem261 Elkies28.K28Z004.datum910 hm0) ⟨52327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum911 (mem261 Elkies28.K28Z004.datum911 hm1) ⟨52328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum912 (mem261 Elkies28.K28Z004.datum912 hm2) ⟨52329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142380

namespace Row142381
local instance : Fact (Nat.Prime 645097) := ⟨Elkies28.K28Z004.datum915.prime⟩
noncomputable def split : SplitData 645097 where
  t0 := Elkies28.K28Z004.datum915.translatedRoot
  t1 := Elkies28.K28Z004.datum916.translatedRoot
  t2 := Elkies28.K28Z004.datum917.translatedRoot
  exponent := Elkies28.K28Z004.datum915.exponent
  root0 := Elkies28.K28Z004.datum915.root
  root1 := Elkies28.K28Z004.datum916.root
  root2 := Elkies28.K28Z004.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52332, by decide⟩ ⟨52333, by decide⟩ ⟨52334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142381) = [(52332, 2), (52333, 2), (52334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum915 (mem261 Elkies28.K28Z004.datum915 hm0) ⟨52332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum916 (mem261 Elkies28.K28Z004.datum916 hm1) ⟨52333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum917 (mem261 Elkies28.K28Z004.datum917 hm2) ⟨52334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142381

namespace Row142382
local instance : Fact (Nat.Prime 645313) := ⟨Elkies28.K28Z004.datum920.prime⟩
noncomputable def split : SplitData 645313 where
  t0 := Elkies28.K28Z004.datum920.translatedRoot
  t1 := Elkies28.K28Z004.datum921.translatedRoot
  t2 := Elkies28.K28Z004.datum922.translatedRoot
  exponent := Elkies28.K28Z004.datum920.exponent
  root0 := Elkies28.K28Z004.datum920.root
  root1 := Elkies28.K28Z004.datum921.root
  root2 := Elkies28.K28Z004.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52337, by decide⟩ ⟨52338, by decide⟩ ⟨52339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142382) = [(52337, 2), (52338, 2), (52339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum920 (mem261 Elkies28.K28Z004.datum920 hm0) ⟨52337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum921 (mem261 Elkies28.K28Z004.datum921 hm1) ⟨52338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum922 (mem261 Elkies28.K28Z004.datum922 hm2) ⟨52339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142382

namespace Row142383
local instance : Fact (Nat.Prime 645431) := ⟨Elkies28.K28Z004.datum927.prime⟩
noncomputable def split : SplitData 645431 where
  t0 := Elkies28.K28Z004.datum927.translatedRoot
  t1 := Elkies28.K28Z004.datum928.translatedRoot
  t2 := Elkies28.K28Z004.datum929.translatedRoot
  exponent := Elkies28.K28Z004.datum927.exponent
  root0 := Elkies28.K28Z004.datum927.root
  root1 := Elkies28.K28Z004.datum928.root
  root2 := Elkies28.K28Z004.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52344, by decide⟩ ⟨52345, by decide⟩ ⟨52346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142383) = [(52344, 2), (52345, 2), (52346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum927 (mem261 Elkies28.K28Z004.datum927 hm0) ⟨52344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum928 (mem261 Elkies28.K28Z004.datum928 hm1) ⟨52345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum929 (mem261 Elkies28.K28Z004.datum929 hm2) ⟨52346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142383

namespace Row142384
local instance : Fact (Nat.Prime 645443) := ⟨Elkies28.K28Z004.datum931.prime⟩
noncomputable def split : SplitData 645443 where
  t0 := Elkies28.K28Z004.datum931.translatedRoot
  t1 := Elkies28.K28Z004.datum932.translatedRoot
  t2 := Elkies28.K28Z004.datum933.translatedRoot
  exponent := Elkies28.K28Z004.datum931.exponent
  root0 := Elkies28.K28Z004.datum931.root
  root1 := Elkies28.K28Z004.datum932.root
  root2 := Elkies28.K28Z004.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52348, by decide⟩ ⟨52349, by decide⟩ ⟨52350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142384) = [(52348, 2), (52349, 2), (52350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum931 (mem261 Elkies28.K28Z004.datum931 hm0) ⟨52348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum932 (mem261 Elkies28.K28Z004.datum932 hm1) ⟨52349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum933 (mem261 Elkies28.K28Z004.datum933 hm2) ⟨52350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142384

namespace Row142385
local instance : Fact (Nat.Prime 645467) := ⟨Elkies28.K28Z004.datum934.prime⟩
noncomputable def split : SplitData 645467 where
  t0 := Elkies28.K28Z004.datum934.translatedRoot
  t1 := Elkies28.K28Z004.datum935.translatedRoot
  t2 := Elkies28.K28Z004.datum936.translatedRoot
  exponent := Elkies28.K28Z004.datum934.exponent
  root0 := Elkies28.K28Z004.datum934.root
  root1 := Elkies28.K28Z004.datum935.root
  root2 := Elkies28.K28Z004.datum936.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52351, by decide⟩ ⟨52352, by decide⟩ ⟨52353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142385) = [(52351, 2), (52352, 2), (52353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum934 (mem261 Elkies28.K28Z004.datum934 hm0) ⟨52351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum935 (mem261 Elkies28.K28Z004.datum935 hm1) ⟨52352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum936 (mem261 Elkies28.K28Z004.datum936 hm2) ⟨52353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142385

namespace Row142386
local instance : Fact (Nat.Prime 645481) := ⟨Elkies28.K28Z004.datum937.prime⟩
noncomputable def split : SplitData 645481 where
  t0 := Elkies28.K28Z004.datum937.translatedRoot
  t1 := Elkies28.K28Z004.datum938.translatedRoot
  t2 := Elkies28.K28Z004.datum939.translatedRoot
  exponent := Elkies28.K28Z004.datum937.exponent
  root0 := Elkies28.K28Z004.datum937.root
  root1 := Elkies28.K28Z004.datum938.root
  root2 := Elkies28.K28Z004.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52354, by decide⟩ ⟨52355, by decide⟩ ⟨52356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142386) = [(52354, 2), (52355, 2), (52356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum937 (mem261 Elkies28.K28Z004.datum937 hm0) ⟨52354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum938 (mem261 Elkies28.K28Z004.datum938 hm1) ⟨52355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum939 (mem261 Elkies28.K28Z004.datum939 hm2) ⟨52356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142386

namespace Row142387
local instance : Fact (Nat.Prime 645527) := ⟨Elkies28.K28Z004.datum943.prime⟩
noncomputable def split : SplitData 645527 where
  t0 := Elkies28.K28Z004.datum943.translatedRoot
  t1 := Elkies28.K28Z004.datum944.translatedRoot
  t2 := Elkies28.K28Z004.datum945.translatedRoot
  exponent := Elkies28.K28Z004.datum943.exponent
  root0 := Elkies28.K28Z004.datum943.root
  root1 := Elkies28.K28Z004.datum944.root
  root2 := Elkies28.K28Z004.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52360, by decide⟩ ⟨52361, by decide⟩ ⟨52362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142387) = [(52360, 2), (52361, 2), (52362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum943 (mem261 Elkies28.K28Z004.datum943 hm0) ⟨52360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum944 (mem261 Elkies28.K28Z004.datum944 hm1) ⟨52361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum945 (mem261 Elkies28.K28Z004.datum945 hm2) ⟨52362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142387

namespace Row142388
local instance : Fact (Nat.Prime 645577) := ⟨Elkies28.K28Z004.datum946.prime⟩
noncomputable def split : SplitData 645577 where
  t0 := Elkies28.K28Z004.datum946.translatedRoot
  t1 := Elkies28.K28Z004.datum947.translatedRoot
  t2 := Elkies28.K28Z004.datum948.translatedRoot
  exponent := Elkies28.K28Z004.datum946.exponent
  root0 := Elkies28.K28Z004.datum946.root
  root1 := Elkies28.K28Z004.datum947.root
  root2 := Elkies28.K28Z004.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52363, by decide⟩ ⟨52364, by decide⟩ ⟨52365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142388) = [(52363, 2), (52364, 2), (52365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum946 (mem261 Elkies28.K28Z004.datum946 hm0) ⟨52363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum947 (mem261 Elkies28.K28Z004.datum947 hm1) ⟨52364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum948 (mem261 Elkies28.K28Z004.datum948 hm2) ⟨52365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142388

namespace Row142389
local instance : Fact (Nat.Prime 645583) := ⟨Elkies28.K28Z004.datum950.prime⟩
noncomputable def split : SplitData 645583 where
  t0 := Elkies28.K28Z004.datum950.translatedRoot
  t1 := Elkies28.K28Z004.datum951.translatedRoot
  t2 := Elkies28.K28Z004.datum952.translatedRoot
  exponent := Elkies28.K28Z004.datum950.exponent
  root0 := Elkies28.K28Z004.datum950.root
  root1 := Elkies28.K28Z004.datum951.root
  root2 := Elkies28.K28Z004.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52367, by decide⟩ ⟨52368, by decide⟩ ⟨52369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142389) = [(52367, 2), (52368, 2), (52369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum950 (mem261 Elkies28.K28Z004.datum950 hm0) ⟨52367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum951 (mem261 Elkies28.K28Z004.datum951 hm1) ⟨52368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum952 (mem261 Elkies28.K28Z004.datum952 hm2) ⟨52369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142389

namespace Row142390
local instance : Fact (Nat.Prime 645691) := ⟨Elkies28.K28Z004.datum961.prime⟩
noncomputable def split : SplitData 645691 where
  t0 := Elkies28.K28Z004.datum961.translatedRoot
  t1 := Elkies28.K28Z004.datum962.translatedRoot
  t2 := Elkies28.K28Z004.datum963.translatedRoot
  exponent := Elkies28.K28Z004.datum961.exponent
  root0 := Elkies28.K28Z004.datum961.root
  root1 := Elkies28.K28Z004.datum962.root
  root2 := Elkies28.K28Z004.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52378, by decide⟩ ⟨52379, by decide⟩ ⟨52380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142390) = [(52378, 2), (52379, 2), (52380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum961 (mem261 Elkies28.K28Z004.datum961 hm0) ⟨52378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum962 (mem261 Elkies28.K28Z004.datum962 hm1) ⟨52379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum963 (mem261 Elkies28.K28Z004.datum963 hm2) ⟨52380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142390

namespace Row142391
local instance : Fact (Nat.Prime 645833) := ⟨Elkies28.K28Z004.datum971.prime⟩
noncomputable def split : SplitData 645833 where
  t0 := Elkies28.K28Z004.datum971.translatedRoot
  t1 := Elkies28.K28Z004.datum972.translatedRoot
  t2 := Elkies28.K28Z004.datum973.translatedRoot
  exponent := Elkies28.K28Z004.datum971.exponent
  root0 := Elkies28.K28Z004.datum971.root
  root1 := Elkies28.K28Z004.datum972.root
  root2 := Elkies28.K28Z004.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52388, by decide⟩ ⟨52389, by decide⟩ ⟨52390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142391) = [(52388, 2), (52389, 2), (52390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum971 (mem261 Elkies28.K28Z004.datum971 hm0) ⟨52388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum972 (mem261 Elkies28.K28Z004.datum972 hm1) ⟨52389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum973 (mem261 Elkies28.K28Z004.datum973 hm2) ⟨52390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142391

namespace Row142392
local instance : Fact (Nat.Prime 645877) := ⟨Elkies28.K28Z004.datum975.prime⟩
noncomputable def split : SplitData 645877 where
  t0 := Elkies28.K28Z004.datum975.translatedRoot
  t1 := Elkies28.K28Z004.datum976.translatedRoot
  t2 := Elkies28.K28Z004.datum977.translatedRoot
  exponent := Elkies28.K28Z004.datum975.exponent
  root0 := Elkies28.K28Z004.datum975.root
  root1 := Elkies28.K28Z004.datum976.root
  root2 := Elkies28.K28Z004.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52392, by decide⟩ ⟨52393, by decide⟩ ⟨52394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142392) = [(52392, 2), (52393, 2), (52394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum975 (mem261 Elkies28.K28Z004.datum975 hm0) ⟨52392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum976 (mem261 Elkies28.K28Z004.datum976 hm1) ⟨52393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum977 (mem261 Elkies28.K28Z004.datum977 hm2) ⟨52394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142392

namespace Row142393
local instance : Fact (Nat.Prime 645889) := ⟨Elkies28.K28Z004.datum978.prime⟩
noncomputable def split : SplitData 645889 where
  t0 := Elkies28.K28Z004.datum978.translatedRoot
  t1 := Elkies28.K28Z004.datum979.translatedRoot
  t2 := Elkies28.K28Z004.datum980.translatedRoot
  exponent := Elkies28.K28Z004.datum978.exponent
  root0 := Elkies28.K28Z004.datum978.root
  root1 := Elkies28.K28Z004.datum979.root
  root2 := Elkies28.K28Z004.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52395, by decide⟩ ⟨52396, by decide⟩ ⟨52397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142393) = [(52395, 2), (52396, 2), (52397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ Elkies28.K28C261.rawData := by simp [Elkies28.K28C261.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum978 (mem261 Elkies28.K28Z004.datum978 hm0) ⟨52395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum979 (mem261 Elkies28.K28Z004.datum979 hm1) ⟨52396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum980 (mem261 Elkies28.K28Z004.datum980 hm2) ⟨52397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142393

namespace Row142394
local instance : Fact (Nat.Prime 645937) := ⟨Elkies28.K28Z004.datum984.prime⟩
noncomputable def split : SplitData 645937 where
  t0 := Elkies28.K28Z004.datum984.translatedRoot
  t1 := Elkies28.K28Z004.datum985.translatedRoot
  t2 := Elkies28.K28Z004.datum986.translatedRoot
  exponent := Elkies28.K28Z004.datum984.exponent
  root0 := Elkies28.K28Z004.datum984.root
  root1 := Elkies28.K28Z004.datum985.root
  root2 := Elkies28.K28Z004.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52401, by decide⟩ ⟨52402, by decide⟩ ⟨52403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142394) = [(52401, 2), (52402, 2), (52403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum984 (mem262 Elkies28.K28Z004.datum984 hm0) ⟨52401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum985 (mem262 Elkies28.K28Z004.datum985 hm1) ⟨52402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum986 (mem262 Elkies28.K28Z004.datum986 hm2) ⟨52403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142394

namespace Row142395
local instance : Fact (Nat.Prime 646027) := ⟨Elkies28.K28Z004.datum989.prime⟩
noncomputable def split : SplitData 646027 where
  t0 := Elkies28.K28Z004.datum989.translatedRoot
  t1 := Elkies28.K28Z004.datum990.translatedRoot
  t2 := Elkies28.K28Z004.datum991.translatedRoot
  exponent := Elkies28.K28Z004.datum989.exponent
  root0 := Elkies28.K28Z004.datum989.root
  root1 := Elkies28.K28Z004.datum990.root
  root2 := Elkies28.K28Z004.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52406, by decide⟩ ⟨52407, by decide⟩ ⟨52408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142395) = [(52406, 2), (52407, 2), (52408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum989 (mem262 Elkies28.K28Z004.datum989 hm0) ⟨52406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum990 (mem262 Elkies28.K28Z004.datum990 hm1) ⟨52407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum991 (mem262 Elkies28.K28Z004.datum991 hm2) ⟨52408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142395

namespace Row142396
local instance : Fact (Nat.Prime 646169) := ⟨Elkies28.K28Z004.datum997.prime⟩
noncomputable def split : SplitData 646169 where
  t0 := Elkies28.K28Z004.datum997.translatedRoot
  t1 := Elkies28.K28Z004.datum998.translatedRoot
  t2 := Elkies28.K28Z004.datum999.translatedRoot
  exponent := Elkies28.K28Z004.datum997.exponent
  root0 := Elkies28.K28Z004.datum997.root
  root1 := Elkies28.K28Z004.datum998.root
  root2 := Elkies28.K28Z004.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52414, by decide⟩ ⟨52415, by decide⟩ ⟨52416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142396) = [(52414, 2), (52415, 2), (52416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z004.datum997 (mem262 Elkies28.K28Z004.datum997 hm0) ⟨52414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum998 (mem262 Elkies28.K28Z004.datum998 hm1) ⟨52415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z004.datum999 (mem262 Elkies28.K28Z004.datum999 hm2) ⟨52416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142396

namespace Row142397
local instance : Fact (Nat.Prime 646237) := ⟨Elkies28.K28Z005.datum002.prime⟩
noncomputable def split : SplitData 646237 where
  t0 := Elkies28.K28Z005.datum002.translatedRoot
  t1 := Elkies28.K28Z005.datum003.translatedRoot
  t2 := Elkies28.K28Z005.datum004.translatedRoot
  exponent := Elkies28.K28Z005.datum002.exponent
  root0 := Elkies28.K28Z005.datum002.root
  root1 := Elkies28.K28Z005.datum003.root
  root2 := Elkies28.K28Z005.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52419, by decide⟩ ⟨52420, by decide⟩ ⟨52421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142397) = [(52419, 2), (52420, 2), (52421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum002 (mem262 Elkies28.K28Z005.datum002 hm0) ⟨52419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum003 (mem262 Elkies28.K28Z005.datum003 hm1) ⟨52420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum004 (mem262 Elkies28.K28Z005.datum004 hm2) ⟨52421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142397

namespace Row142398
local instance : Fact (Nat.Prime 646259) := ⟨Elkies28.K28Z005.datum005.prime⟩
noncomputable def split : SplitData 646259 where
  t0 := Elkies28.K28Z005.datum005.translatedRoot
  t1 := Elkies28.K28Z005.datum006.translatedRoot
  t2 := Elkies28.K28Z005.datum007.translatedRoot
  exponent := Elkies28.K28Z005.datum005.exponent
  root0 := Elkies28.K28Z005.datum005.root
  root1 := Elkies28.K28Z005.datum006.root
  root2 := Elkies28.K28Z005.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52422, by decide⟩ ⟨52423, by decide⟩ ⟨52424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142398) = [(52422, 2), (52423, 2), (52424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum005 (mem262 Elkies28.K28Z005.datum005 hm0) ⟨52422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum006 (mem262 Elkies28.K28Z005.datum006 hm1) ⟨52423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum007 (mem262 Elkies28.K28Z005.datum007 hm2) ⟨52424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142398

namespace Row142399
local instance : Fact (Nat.Prime 646421) := ⟨Elkies28.K28Z005.datum016.prime⟩
noncomputable def split : SplitData 646421 where
  t0 := Elkies28.K28Z005.datum016.translatedRoot
  t1 := Elkies28.K28Z005.datum017.translatedRoot
  t2 := Elkies28.K28Z005.datum018.translatedRoot
  exponent := Elkies28.K28Z005.datum016.exponent
  root0 := Elkies28.K28Z005.datum016.root
  root1 := Elkies28.K28Z005.datum017.root
  root2 := Elkies28.K28Z005.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52433, by decide⟩ ⟨52434, by decide⟩ ⟨52435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142399) = [(52433, 2), (52434, 2), (52435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum016 (mem262 Elkies28.K28Z005.datum016 hm0) ⟨52433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum017 (mem262 Elkies28.K28Z005.datum017 hm1) ⟨52434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum018 (mem262 Elkies28.K28Z005.datum018 hm2) ⟨52435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142399

namespace Row142400
local instance : Fact (Nat.Prime 646453) := ⟨Elkies28.K28Z005.datum019.prime⟩
noncomputable def split : SplitData 646453 where
  t0 := Elkies28.K28Z005.datum019.translatedRoot
  t1 := Elkies28.K28Z005.datum020.translatedRoot
  t2 := Elkies28.K28Z005.datum021.translatedRoot
  exponent := Elkies28.K28Z005.datum019.exponent
  root0 := Elkies28.K28Z005.datum019.root
  root1 := Elkies28.K28Z005.datum020.root
  root2 := Elkies28.K28Z005.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52436, by decide⟩ ⟨52437, by decide⟩ ⟨52438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142400) = [(52436, 2), (52437, 2), (52438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum019 (mem262 Elkies28.K28Z005.datum019 hm0) ⟨52436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum020 (mem262 Elkies28.K28Z005.datum020 hm1) ⟨52437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum021 (mem262 Elkies28.K28Z005.datum021 hm2) ⟨52438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142400

namespace Row142401
local instance : Fact (Nat.Prime 646631) := ⟨Elkies28.K28Z005.datum031.prime⟩
noncomputable def split : SplitData 646631 where
  t0 := Elkies28.K28Z005.datum031.translatedRoot
  t1 := Elkies28.K28Z005.datum032.translatedRoot
  t2 := Elkies28.K28Z005.datum033.translatedRoot
  exponent := Elkies28.K28Z005.datum031.exponent
  root0 := Elkies28.K28Z005.datum031.root
  root1 := Elkies28.K28Z005.datum032.root
  root2 := Elkies28.K28Z005.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52448, by decide⟩ ⟨52449, by decide⟩ ⟨52450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142401) = [(52448, 2), (52449, 2), (52450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum031 (mem262 Elkies28.K28Z005.datum031 hm0) ⟨52448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum032 (mem262 Elkies28.K28Z005.datum032 hm1) ⟨52449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum033 (mem262 Elkies28.K28Z005.datum033 hm2) ⟨52450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142401

namespace Row142402
local instance : Fact (Nat.Prime 646889) := ⟨Elkies28.K28Z005.datum041.prime⟩
noncomputable def split : SplitData 646889 where
  t0 := Elkies28.K28Z005.datum041.translatedRoot
  t1 := Elkies28.K28Z005.datum042.translatedRoot
  t2 := Elkies28.K28Z005.datum043.translatedRoot
  exponent := Elkies28.K28Z005.datum041.exponent
  root0 := Elkies28.K28Z005.datum041.root
  root1 := Elkies28.K28Z005.datum042.root
  root2 := Elkies28.K28Z005.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52458, by decide⟩ ⟨52459, by decide⟩ ⟨52460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142402) = [(52458, 2), (52459, 2), (52460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum041 (mem262 Elkies28.K28Z005.datum041 hm0) ⟨52458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum042 (mem262 Elkies28.K28Z005.datum042 hm1) ⟨52459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum043 (mem262 Elkies28.K28Z005.datum043 hm2) ⟨52460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142402

namespace Row142403
local instance : Fact (Nat.Prime 646913) := ⟨Elkies28.K28Z005.datum045.prime⟩
noncomputable def split : SplitData 646913 where
  t0 := Elkies28.K28Z005.datum045.translatedRoot
  t1 := Elkies28.K28Z005.datum046.translatedRoot
  t2 := Elkies28.K28Z005.datum047.translatedRoot
  exponent := Elkies28.K28Z005.datum045.exponent
  root0 := Elkies28.K28Z005.datum045.root
  root1 := Elkies28.K28Z005.datum046.root
  root2 := Elkies28.K28Z005.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52462, by decide⟩ ⟨52463, by decide⟩ ⟨52464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142403) = [(52462, 2), (52463, 2), (52464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum045 (mem262 Elkies28.K28Z005.datum045 hm0) ⟨52462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum046 (mem262 Elkies28.K28Z005.datum046 hm1) ⟨52463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum047 (mem262 Elkies28.K28Z005.datum047 hm2) ⟨52464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142403

namespace Row142404
local instance : Fact (Nat.Prime 646937) := ⟨Elkies28.K28Z005.datum048.prime⟩
noncomputable def split : SplitData 646937 where
  t0 := Elkies28.K28Z005.datum048.translatedRoot
  t1 := Elkies28.K28Z005.datum049.translatedRoot
  t2 := Elkies28.K28Z005.datum050.translatedRoot
  exponent := Elkies28.K28Z005.datum048.exponent
  root0 := Elkies28.K28Z005.datum048.root
  root1 := Elkies28.K28Z005.datum049.root
  root2 := Elkies28.K28Z005.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52465, by decide⟩ ⟨52466, by decide⟩ ⟨52467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142404) = [(52465, 2), (52466, 2), (52467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum048 (mem262 Elkies28.K28Z005.datum048 hm0) ⟨52465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum049 (mem262 Elkies28.K28Z005.datum049 hm1) ⟨52466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum050 (mem262 Elkies28.K28Z005.datum050 hm2) ⟨52467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142404

namespace Row142405
local instance : Fact (Nat.Prime 646957) := ⟨Elkies28.K28Z005.datum051.prime⟩
noncomputable def split : SplitData 646957 where
  t0 := Elkies28.K28Z005.datum051.translatedRoot
  t1 := Elkies28.K28Z005.datum052.translatedRoot
  t2 := Elkies28.K28Z005.datum053.translatedRoot
  exponent := Elkies28.K28Z005.datum051.exponent
  root0 := Elkies28.K28Z005.datum051.root
  root1 := Elkies28.K28Z005.datum052.root
  root2 := Elkies28.K28Z005.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52468, by decide⟩ ⟨52469, by decide⟩ ⟨52470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142405) = [(52468, 2), (52469, 2), (52470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum051 (mem262 Elkies28.K28Z005.datum051 hm0) ⟨52468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum052 (mem262 Elkies28.K28Z005.datum052 hm1) ⟨52469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum053 (mem262 Elkies28.K28Z005.datum053 hm2) ⟨52470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142405

namespace Row142406
local instance : Fact (Nat.Prime 647147) := ⟨Elkies28.K28Z005.datum066.prime⟩
noncomputable def split : SplitData 647147 where
  t0 := Elkies28.K28Z005.datum066.translatedRoot
  t1 := Elkies28.K28Z005.datum067.translatedRoot
  t2 := Elkies28.K28Z005.datum068.translatedRoot
  exponent := Elkies28.K28Z005.datum066.exponent
  root0 := Elkies28.K28Z005.datum066.root
  root1 := Elkies28.K28Z005.datum067.root
  root2 := Elkies28.K28Z005.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52483, by decide⟩ ⟨52484, by decide⟩ ⟨52485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142406) = [(52483, 2), (52484, 2), (52485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum066 (mem262 Elkies28.K28Z005.datum066 hm0) ⟨52483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum067 (mem262 Elkies28.K28Z005.datum067 hm1) ⟨52484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum068 (mem262 Elkies28.K28Z005.datum068 hm2) ⟨52485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142406

namespace Row142407
local instance : Fact (Nat.Prime 647341) := ⟨Elkies28.K28Z005.datum077.prime⟩
noncomputable def split : SplitData 647341 where
  t0 := Elkies28.K28Z005.datum077.translatedRoot
  t1 := Elkies28.K28Z005.datum078.translatedRoot
  t2 := Elkies28.K28Z005.datum079.translatedRoot
  exponent := Elkies28.K28Z005.datum077.exponent
  root0 := Elkies28.K28Z005.datum077.root
  root1 := Elkies28.K28Z005.datum078.root
  root2 := Elkies28.K28Z005.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52494, by decide⟩ ⟨52495, by decide⟩ ⟨52496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142407) = [(52494, 2), (52495, 2), (52496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum077 (mem262 Elkies28.K28Z005.datum077 hm0) ⟨52494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum078 (mem262 Elkies28.K28Z005.datum078 hm1) ⟨52495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum079 (mem262 Elkies28.K28Z005.datum079 hm2) ⟨52496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142407

namespace Row142408
local instance : Fact (Nat.Prime 647453) := ⟨Elkies28.K28Z005.datum085.prime⟩
noncomputable def split : SplitData 647453 where
  t0 := Elkies28.K28Z005.datum085.translatedRoot
  t1 := Elkies28.K28Z005.datum086.translatedRoot
  t2 := Elkies28.K28Z005.datum087.translatedRoot
  exponent := Elkies28.K28Z005.datum085.exponent
  root0 := Elkies28.K28Z005.datum085.root
  root1 := Elkies28.K28Z005.datum086.root
  root2 := Elkies28.K28Z005.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52502, by decide⟩ ⟨52503, by decide⟩ ⟨52504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142408) = [(52502, 2), (52503, 2), (52504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum085 (mem262 Elkies28.K28Z005.datum085 hm0) ⟨52502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum086 (mem262 Elkies28.K28Z005.datum086 hm1) ⟨52503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum087 (mem262 Elkies28.K28Z005.datum087 hm2) ⟨52504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142408

namespace Row142409
local instance : Fact (Nat.Prime 647557) := ⟨Elkies28.K28Z005.datum090.prime⟩
noncomputable def split : SplitData 647557 where
  t0 := Elkies28.K28Z005.datum090.translatedRoot
  t1 := Elkies28.K28Z005.datum091.translatedRoot
  t2 := Elkies28.K28Z005.datum092.translatedRoot
  exponent := Elkies28.K28Z005.datum090.exponent
  root0 := Elkies28.K28Z005.datum090.root
  root1 := Elkies28.K28Z005.datum091.root
  root2 := Elkies28.K28Z005.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52507, by decide⟩ ⟨52508, by decide⟩ ⟨52509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142409) = [(52507, 2), (52508, 2), (52509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum090 (mem262 Elkies28.K28Z005.datum090 hm0) ⟨52507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum091 (mem262 Elkies28.K28Z005.datum091 hm1) ⟨52508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum092 (mem262 Elkies28.K28Z005.datum092 hm2) ⟨52509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142409

namespace Row142410
local instance : Fact (Nat.Prime 647617) := ⟨Elkies28.K28Z005.datum096.prime⟩
noncomputable def split : SplitData 647617 where
  t0 := Elkies28.K28Z005.datum096.translatedRoot
  t1 := Elkies28.K28Z005.datum097.translatedRoot
  t2 := Elkies28.K28Z005.datum098.translatedRoot
  exponent := Elkies28.K28Z005.datum096.exponent
  root0 := Elkies28.K28Z005.datum096.root
  root1 := Elkies28.K28Z005.datum097.root
  root2 := Elkies28.K28Z005.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52513, by decide⟩ ⟨52514, by decide⟩ ⟨52515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142410) = [(52513, 2), (52514, 2), (52515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum096 (mem262 Elkies28.K28Z005.datum096 hm0) ⟨52513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum097 (mem262 Elkies28.K28Z005.datum097 hm1) ⟨52514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum098 (mem262 Elkies28.K28Z005.datum098 hm2) ⟨52515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142410

namespace Row142411
local instance : Fact (Nat.Prime 647627) := ⟨Elkies28.K28Z005.datum099.prime⟩
noncomputable def split : SplitData 647627 where
  t0 := Elkies28.K28Z005.datum099.translatedRoot
  t1 := Elkies28.K28Z005.datum100.translatedRoot
  t2 := Elkies28.K28Z005.datum101.translatedRoot
  exponent := Elkies28.K28Z005.datum099.exponent
  root0 := Elkies28.K28Z005.datum099.root
  root1 := Elkies28.K28Z005.datum100.root
  root2 := Elkies28.K28Z005.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52516, by decide⟩ ⟨52517, by decide⟩ ⟨52518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142411) = [(52516, 2), (52517, 2), (52518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum099 (mem262 Elkies28.K28Z005.datum099 hm0) ⟨52516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum100 (mem262 Elkies28.K28Z005.datum100 hm1) ⟨52517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum101 (mem262 Elkies28.K28Z005.datum101 hm2) ⟨52518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142411

namespace Row142412
local instance : Fact (Nat.Prime 647753) := ⟨Elkies28.K28Z005.datum106.prime⟩
noncomputable def split : SplitData 647753 where
  t0 := Elkies28.K28Z005.datum106.translatedRoot
  t1 := Elkies28.K28Z005.datum107.translatedRoot
  t2 := Elkies28.K28Z005.datum108.translatedRoot
  exponent := Elkies28.K28Z005.datum106.exponent
  root0 := Elkies28.K28Z005.datum106.root
  root1 := Elkies28.K28Z005.datum107.root
  root2 := Elkies28.K28Z005.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52523, by decide⟩ ⟨52524, by decide⟩ ⟨52525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142412) = [(52523, 2), (52524, 2), (52525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum106 (mem262 Elkies28.K28Z005.datum106 hm0) ⟨52523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum107 (mem262 Elkies28.K28Z005.datum107 hm1) ⟨52524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum108 (mem262 Elkies28.K28Z005.datum108 hm2) ⟨52525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142412

namespace Row142413
local instance : Fact (Nat.Prime 647783) := ⟨Elkies28.K28Z005.datum109.prime⟩
noncomputable def split : SplitData 647783 where
  t0 := Elkies28.K28Z005.datum109.translatedRoot
  t1 := Elkies28.K28Z005.datum110.translatedRoot
  t2 := Elkies28.K28Z005.datum111.translatedRoot
  exponent := Elkies28.K28Z005.datum109.exponent
  root0 := Elkies28.K28Z005.datum109.root
  root1 := Elkies28.K28Z005.datum110.root
  root2 := Elkies28.K28Z005.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52526, by decide⟩ ⟨52527, by decide⟩ ⟨52528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142413) = [(52526, 2), (52527, 2), (52528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum109 (mem262 Elkies28.K28Z005.datum109 hm0) ⟨52526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum110 (mem262 Elkies28.K28Z005.datum110 hm1) ⟨52527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum111 (mem262 Elkies28.K28Z005.datum111 hm2) ⟨52528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142413

namespace Row142414
local instance : Fact (Nat.Prime 647861) := ⟨Elkies28.K28Z005.datum117.prime⟩
noncomputable def split : SplitData 647861 where
  t0 := Elkies28.K28Z005.datum117.translatedRoot
  t1 := Elkies28.K28Z005.datum118.translatedRoot
  t2 := Elkies28.K28Z005.datum119.translatedRoot
  exponent := Elkies28.K28Z005.datum117.exponent
  root0 := Elkies28.K28Z005.datum117.root
  root1 := Elkies28.K28Z005.datum118.root
  root2 := Elkies28.K28Z005.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52534, by decide⟩ ⟨52535, by decide⟩ ⟨52536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142414) = [(52534, 2), (52535, 2), (52536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum117 (mem262 Elkies28.K28Z005.datum117 hm0) ⟨52534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum118 (mem262 Elkies28.K28Z005.datum118 hm1) ⟨52535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum119 (mem262 Elkies28.K28Z005.datum119 hm2) ⟨52536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142414

namespace Row142415
local instance : Fact (Nat.Prime 647951) := ⟨Elkies28.K28Z005.datum122.prime⟩
noncomputable def split : SplitData 647951 where
  t0 := Elkies28.K28Z005.datum122.translatedRoot
  t1 := Elkies28.K28Z005.datum123.translatedRoot
  t2 := Elkies28.K28Z005.datum124.translatedRoot
  exponent := Elkies28.K28Z005.datum122.exponent
  root0 := Elkies28.K28Z005.datum122.root
  root1 := Elkies28.K28Z005.datum123.root
  root2 := Elkies28.K28Z005.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52539, by decide⟩ ⟨52540, by decide⟩ ⟨52541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142415) = [(52539, 2), (52540, 2), (52541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum122 (mem262 Elkies28.K28Z005.datum122 hm0) ⟨52539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum123 (mem262 Elkies28.K28Z005.datum123 hm1) ⟨52540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum124 (mem262 Elkies28.K28Z005.datum124 hm2) ⟨52541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142415

namespace Row142416
local instance : Fact (Nat.Prime 647963) := ⟨Elkies28.K28Z005.datum126.prime⟩
noncomputable def split : SplitData 647963 where
  t0 := Elkies28.K28Z005.datum126.translatedRoot
  t1 := Elkies28.K28Z005.datum127.translatedRoot
  t2 := Elkies28.K28Z005.datum128.translatedRoot
  exponent := Elkies28.K28Z005.datum126.exponent
  root0 := Elkies28.K28Z005.datum126.root
  root1 := Elkies28.K28Z005.datum127.root
  root2 := Elkies28.K28Z005.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52543, by decide⟩ ⟨52544, by decide⟩ ⟨52545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142416) = [(52543, 2), (52544, 2), (52545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum126 (mem262 Elkies28.K28Z005.datum126 hm0) ⟨52543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum127 (mem262 Elkies28.K28Z005.datum127 hm1) ⟨52544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum128 (mem262 Elkies28.K28Z005.datum128 hm2) ⟨52545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142416

namespace Row142417
local instance : Fact (Nat.Prime 647987) := ⟨Elkies28.K28Z005.datum129.prime⟩
noncomputable def split : SplitData 647987 where
  t0 := Elkies28.K28Z005.datum129.translatedRoot
  t1 := Elkies28.K28Z005.datum130.translatedRoot
  t2 := Elkies28.K28Z005.datum131.translatedRoot
  exponent := Elkies28.K28Z005.datum129.exponent
  root0 := Elkies28.K28Z005.datum129.root
  root1 := Elkies28.K28Z005.datum130.root
  root2 := Elkies28.K28Z005.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52546, by decide⟩ ⟨52547, by decide⟩ ⟨52548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142417) = [(52546, 2), (52547, 2), (52548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum129 (mem262 Elkies28.K28Z005.datum129 hm0) ⟨52546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum130 (mem262 Elkies28.K28Z005.datum130 hm1) ⟨52547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum131 (mem262 Elkies28.K28Z005.datum131 hm2) ⟨52548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142417

namespace Row142418
local instance : Fact (Nat.Prime 648079) := ⟨Elkies28.K28Z005.datum136.prime⟩
noncomputable def split : SplitData 648079 where
  t0 := Elkies28.K28Z005.datum136.translatedRoot
  t1 := Elkies28.K28Z005.datum137.translatedRoot
  t2 := Elkies28.K28Z005.datum138.translatedRoot
  exponent := Elkies28.K28Z005.datum136.exponent
  root0 := Elkies28.K28Z005.datum136.root
  root1 := Elkies28.K28Z005.datum137.root
  root2 := Elkies28.K28Z005.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52553, by decide⟩ ⟨52554, by decide⟩ ⟨52555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142418) = [(52553, 2), (52554, 2), (52555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum136 (mem262 Elkies28.K28Z005.datum136 hm0) ⟨52553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum137 (mem262 Elkies28.K28Z005.datum137 hm1) ⟨52554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum138 (mem262 Elkies28.K28Z005.datum138 hm2) ⟨52555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142418

namespace Row142419
local instance : Fact (Nat.Prime 648229) := ⟨Elkies28.K28Z005.datum146.prime⟩
noncomputable def split : SplitData 648229 where
  t0 := Elkies28.K28Z005.datum146.translatedRoot
  t1 := Elkies28.K28Z005.datum147.translatedRoot
  t2 := Elkies28.K28Z005.datum148.translatedRoot
  exponent := Elkies28.K28Z005.datum146.exponent
  root0 := Elkies28.K28Z005.datum146.root
  root1 := Elkies28.K28Z005.datum147.root
  root2 := Elkies28.K28Z005.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52563, by decide⟩ ⟨52564, by decide⟩ ⟨52565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142419) = [(52563, 2), (52564, 2), (52565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum146 (mem262 Elkies28.K28Z005.datum146 hm0) ⟨52563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum147 (mem262 Elkies28.K28Z005.datum147 hm1) ⟨52564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum148 (mem262 Elkies28.K28Z005.datum148 hm2) ⟨52565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142419

namespace Row142420
local instance : Fact (Nat.Prime 648257) := ⟨Elkies28.K28Z005.datum150.prime⟩
noncomputable def split : SplitData 648257 where
  t0 := Elkies28.K28Z005.datum150.translatedRoot
  t1 := Elkies28.K28Z005.datum151.translatedRoot
  t2 := Elkies28.K28Z005.datum152.translatedRoot
  exponent := Elkies28.K28Z005.datum150.exponent
  root0 := Elkies28.K28Z005.datum150.root
  root1 := Elkies28.K28Z005.datum151.root
  root2 := Elkies28.K28Z005.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52567, by decide⟩ ⟨52568, by decide⟩ ⟨52569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142420) = [(52567, 2), (52568, 2), (52569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum150 (mem262 Elkies28.K28Z005.datum150 hm0) ⟨52567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum151 (mem262 Elkies28.K28Z005.datum151 hm1) ⟨52568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum152 (mem262 Elkies28.K28Z005.datum152 hm2) ⟨52569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142420

namespace Row142421
local instance : Fact (Nat.Prime 648259) := ⟨Elkies28.K28Z005.datum153.prime⟩
noncomputable def split : SplitData 648259 where
  t0 := Elkies28.K28Z005.datum153.translatedRoot
  t1 := Elkies28.K28Z005.datum154.translatedRoot
  t2 := Elkies28.K28Z005.datum155.translatedRoot
  exponent := Elkies28.K28Z005.datum153.exponent
  root0 := Elkies28.K28Z005.datum153.root
  root1 := Elkies28.K28Z005.datum154.root
  root2 := Elkies28.K28Z005.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52570, by decide⟩ ⟨52571, by decide⟩ ⟨52572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142421) = [(52570, 2), (52571, 2), (52572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum153 (mem262 Elkies28.K28Z005.datum153 hm0) ⟨52570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum154 (mem262 Elkies28.K28Z005.datum154 hm1) ⟨52571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum155 (mem262 Elkies28.K28Z005.datum155 hm2) ⟨52572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142421

namespace Row142422
local instance : Fact (Nat.Prime 648631) := ⟨Elkies28.K28Z005.datum169.prime⟩
noncomputable def split : SplitData 648631 where
  t0 := Elkies28.K28Z005.datum169.translatedRoot
  t1 := Elkies28.K28Z005.datum170.translatedRoot
  t2 := Elkies28.K28Z005.datum171.translatedRoot
  exponent := Elkies28.K28Z005.datum169.exponent
  root0 := Elkies28.K28Z005.datum169.root
  root1 := Elkies28.K28Z005.datum170.root
  root2 := Elkies28.K28Z005.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52586, by decide⟩ ⟨52587, by decide⟩ ⟨52588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142422) = [(52586, 2), (52587, 2), (52588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum169 (mem262 Elkies28.K28Z005.datum169 hm0) ⟨52586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum170 (mem262 Elkies28.K28Z005.datum170 hm1) ⟨52587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum171 (mem262 Elkies28.K28Z005.datum171 hm2) ⟨52588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142422

namespace Row142423
local instance : Fact (Nat.Prime 648803) := ⟨Elkies28.K28Z005.datum178.prime⟩
noncomputable def split : SplitData 648803 where
  t0 := Elkies28.K28Z005.datum178.translatedRoot
  t1 := Elkies28.K28Z005.datum179.translatedRoot
  t2 := Elkies28.K28Z005.datum180.translatedRoot
  exponent := Elkies28.K28Z005.datum178.exponent
  root0 := Elkies28.K28Z005.datum178.root
  root1 := Elkies28.K28Z005.datum179.root
  root2 := Elkies28.K28Z005.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52595, by decide⟩ ⟨52596, by decide⟩ ⟨52597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142423) = [(52595, 2), (52596, 2), (52597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ Elkies28.K28C262.rawData := by simp [Elkies28.K28C262.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum178 (mem262 Elkies28.K28Z005.datum178 hm0) ⟨52595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum179 (mem262 Elkies28.K28Z005.datum179 hm1) ⟨52596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum180 (mem262 Elkies28.K28Z005.datum180 hm2) ⟨52597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142423

namespace Row142424
local instance : Fact (Nat.Prime 648871) := ⟨Elkies28.K28Z005.datum184.prime⟩
noncomputable def split : SplitData 648871 where
  t0 := Elkies28.K28Z005.datum184.translatedRoot
  t1 := Elkies28.K28Z005.datum185.translatedRoot
  t2 := Elkies28.K28Z005.datum186.translatedRoot
  exponent := Elkies28.K28Z005.datum184.exponent
  root0 := Elkies28.K28Z005.datum184.root
  root1 := Elkies28.K28Z005.datum185.root
  root2 := Elkies28.K28Z005.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52601, by decide⟩ ⟨52602, by decide⟩ ⟨52603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142424) = [(52601, 2), (52602, 2), (52603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum184 (mem263 Elkies28.K28Z005.datum184 hm0) ⟨52601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum185 (mem263 Elkies28.K28Z005.datum185 hm1) ⟨52602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum186 (mem263 Elkies28.K28Z005.datum186 hm2) ⟨52603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142424

namespace Row142425
local instance : Fact (Nat.Prime 648887) := ⟨Elkies28.K28Z005.datum187.prime⟩
noncomputable def split : SplitData 648887 where
  t0 := Elkies28.K28Z005.datum187.translatedRoot
  t1 := Elkies28.K28Z005.datum188.translatedRoot
  t2 := Elkies28.K28Z005.datum189.translatedRoot
  exponent := Elkies28.K28Z005.datum187.exponent
  root0 := Elkies28.K28Z005.datum187.root
  root1 := Elkies28.K28Z005.datum188.root
  root2 := Elkies28.K28Z005.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52604, by decide⟩ ⟨52605, by decide⟩ ⟨52606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142425) = [(52604, 2), (52605, 2), (52606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum187 (mem263 Elkies28.K28Z005.datum187 hm0) ⟨52604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum188 (mem263 Elkies28.K28Z005.datum188 hm1) ⟨52605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum189 (mem263 Elkies28.K28Z005.datum189 hm2) ⟨52606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142425

namespace Row142426
local instance : Fact (Nat.Prime 648889) := ⟨Elkies28.K28Z005.datum190.prime⟩
noncomputable def split : SplitData 648889 where
  t0 := Elkies28.K28Z005.datum190.translatedRoot
  t1 := Elkies28.K28Z005.datum191.translatedRoot
  t2 := Elkies28.K28Z005.datum192.translatedRoot
  exponent := Elkies28.K28Z005.datum190.exponent
  root0 := Elkies28.K28Z005.datum190.root
  root1 := Elkies28.K28Z005.datum191.root
  root2 := Elkies28.K28Z005.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52607, by decide⟩ ⟨52608, by decide⟩ ⟨52609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142426) = [(52607, 2), (52608, 2), (52609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum190 (mem263 Elkies28.K28Z005.datum190 hm0) ⟨52607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum191 (mem263 Elkies28.K28Z005.datum191 hm1) ⟨52608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum192 (mem263 Elkies28.K28Z005.datum192 hm2) ⟨52609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142426

namespace Row142427
local instance : Fact (Nat.Prime 648961) := ⟨Elkies28.K28Z005.datum196.prime⟩
noncomputable def split : SplitData 648961 where
  t0 := Elkies28.K28Z005.datum196.translatedRoot
  t1 := Elkies28.K28Z005.datum197.translatedRoot
  t2 := Elkies28.K28Z005.datum198.translatedRoot
  exponent := Elkies28.K28Z005.datum196.exponent
  root0 := Elkies28.K28Z005.datum196.root
  root1 := Elkies28.K28Z005.datum197.root
  root2 := Elkies28.K28Z005.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52613, by decide⟩ ⟨52614, by decide⟩ ⟨52615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142427) = [(52613, 2), (52614, 2), (52615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum196 (mem263 Elkies28.K28Z005.datum196 hm0) ⟨52613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum197 (mem263 Elkies28.K28Z005.datum197 hm1) ⟨52614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum198 (mem263 Elkies28.K28Z005.datum198 hm2) ⟨52615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142427

namespace Row142428
local instance : Fact (Nat.Prime 648997) := ⟨Elkies28.K28Z005.datum199.prime⟩
noncomputable def split : SplitData 648997 where
  t0 := Elkies28.K28Z005.datum199.translatedRoot
  t1 := Elkies28.K28Z005.datum200.translatedRoot
  t2 := Elkies28.K28Z005.datum201.translatedRoot
  exponent := Elkies28.K28Z005.datum199.exponent
  root0 := Elkies28.K28Z005.datum199.root
  root1 := Elkies28.K28Z005.datum200.root
  root2 := Elkies28.K28Z005.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52616, by decide⟩ ⟨52617, by decide⟩ ⟨52618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142428) = [(52616, 2), (52617, 2), (52618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum199 (mem263 Elkies28.K28Z005.datum199 hm0) ⟨52616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum200 (mem263 Elkies28.K28Z005.datum200 hm1) ⟨52617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum201 (mem263 Elkies28.K28Z005.datum201 hm2) ⟨52618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142428

namespace Row142429
local instance : Fact (Nat.Prime 649001) := ⟨Elkies28.K28Z005.datum202.prime⟩
noncomputable def split : SplitData 649001 where
  t0 := Elkies28.K28Z005.datum202.translatedRoot
  t1 := Elkies28.K28Z005.datum203.translatedRoot
  t2 := Elkies28.K28Z005.datum204.translatedRoot
  exponent := Elkies28.K28Z005.datum202.exponent
  root0 := Elkies28.K28Z005.datum202.root
  root1 := Elkies28.K28Z005.datum203.root
  root2 := Elkies28.K28Z005.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52619, by decide⟩ ⟨52620, by decide⟩ ⟨52621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142429) = [(52619, 2), (52620, 2), (52621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum202 (mem263 Elkies28.K28Z005.datum202 hm0) ⟨52619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum203 (mem263 Elkies28.K28Z005.datum203 hm1) ⟨52620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum204 (mem263 Elkies28.K28Z005.datum204 hm2) ⟨52621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142429

namespace Row142430
local instance : Fact (Nat.Prime 649063) := ⟨Elkies28.K28Z005.datum207.prime⟩
noncomputable def split : SplitData 649063 where
  t0 := Elkies28.K28Z005.datum207.translatedRoot
  t1 := Elkies28.K28Z005.datum208.translatedRoot
  t2 := Elkies28.K28Z005.datum209.translatedRoot
  exponent := Elkies28.K28Z005.datum207.exponent
  root0 := Elkies28.K28Z005.datum207.root
  root1 := Elkies28.K28Z005.datum208.root
  root2 := Elkies28.K28Z005.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52624, by decide⟩ ⟨52625, by decide⟩ ⟨52626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142430) = [(52624, 2), (52625, 2), (52626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum207 (mem263 Elkies28.K28Z005.datum207 hm0) ⟨52624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum208 (mem263 Elkies28.K28Z005.datum208 hm1) ⟨52625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum209 (mem263 Elkies28.K28Z005.datum209 hm2) ⟨52626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142430

namespace Row142431
local instance : Fact (Nat.Prime 649069) := ⟨Elkies28.K28Z005.datum210.prime⟩
noncomputable def split : SplitData 649069 where
  t0 := Elkies28.K28Z005.datum210.translatedRoot
  t1 := Elkies28.K28Z005.datum211.translatedRoot
  t2 := Elkies28.K28Z005.datum212.translatedRoot
  exponent := Elkies28.K28Z005.datum210.exponent
  root0 := Elkies28.K28Z005.datum210.root
  root1 := Elkies28.K28Z005.datum211.root
  root2 := Elkies28.K28Z005.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52627, by decide⟩ ⟨52628, by decide⟩ ⟨52629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142431) = [(52627, 2), (52628, 2), (52629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum210 (mem263 Elkies28.K28Z005.datum210 hm0) ⟨52627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum211 (mem263 Elkies28.K28Z005.datum211 hm1) ⟨52628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum212 (mem263 Elkies28.K28Z005.datum212 hm2) ⟨52629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142431

namespace Row142432
local instance : Fact (Nat.Prime 649141) := ⟨Elkies28.K28Z005.datum217.prime⟩
noncomputable def split : SplitData 649141 where
  t0 := Elkies28.K28Z005.datum217.translatedRoot
  t1 := Elkies28.K28Z005.datum218.translatedRoot
  t2 := Elkies28.K28Z005.datum219.translatedRoot
  exponent := Elkies28.K28Z005.datum217.exponent
  root0 := Elkies28.K28Z005.datum217.root
  root1 := Elkies28.K28Z005.datum218.root
  root2 := Elkies28.K28Z005.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52634, by decide⟩ ⟨52635, by decide⟩ ⟨52636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142432) = [(52634, 2), (52635, 2), (52636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum217 (mem263 Elkies28.K28Z005.datum217 hm0) ⟨52634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum218 (mem263 Elkies28.K28Z005.datum218 hm1) ⟨52635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum219 (mem263 Elkies28.K28Z005.datum219 hm2) ⟨52636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142432

namespace Row142433
local instance : Fact (Nat.Prime 649183) := ⟨Elkies28.K28Z005.datum223.prime⟩
noncomputable def split : SplitData 649183 where
  t0 := Elkies28.K28Z005.datum223.translatedRoot
  t1 := Elkies28.K28Z005.datum224.translatedRoot
  t2 := Elkies28.K28Z005.datum225.translatedRoot
  exponent := Elkies28.K28Z005.datum223.exponent
  root0 := Elkies28.K28Z005.datum223.root
  root1 := Elkies28.K28Z005.datum224.root
  root2 := Elkies28.K28Z005.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52640, by decide⟩ ⟨52641, by decide⟩ ⟨52642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142433) = [(52640, 2), (52641, 2), (52642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum223 (mem263 Elkies28.K28Z005.datum223 hm0) ⟨52640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum224 (mem263 Elkies28.K28Z005.datum224 hm1) ⟨52641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum225 (mem263 Elkies28.K28Z005.datum225 hm2) ⟨52642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142433

namespace Row142434
local instance : Fact (Nat.Prime 649279) := ⟨Elkies28.K28Z005.datum228.prime⟩
noncomputable def split : SplitData 649279 where
  t0 := Elkies28.K28Z005.datum228.translatedRoot
  t1 := Elkies28.K28Z005.datum229.translatedRoot
  t2 := Elkies28.K28Z005.datum230.translatedRoot
  exponent := Elkies28.K28Z005.datum228.exponent
  root0 := Elkies28.K28Z005.datum228.root
  root1 := Elkies28.K28Z005.datum229.root
  root2 := Elkies28.K28Z005.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52645, by decide⟩ ⟨52646, by decide⟩ ⟨52647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142434) = [(52645, 2), (52646, 2), (52647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum228 (mem263 Elkies28.K28Z005.datum228 hm0) ⟨52645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum229 (mem263 Elkies28.K28Z005.datum229 hm1) ⟨52646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum230 (mem263 Elkies28.K28Z005.datum230 hm2) ⟨52647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142434

namespace Row142435
local instance : Fact (Nat.Prime 649321) := ⟨Elkies28.K28Z005.datum234.prime⟩
noncomputable def split : SplitData 649321 where
  t0 := Elkies28.K28Z005.datum234.translatedRoot
  t1 := Elkies28.K28Z005.datum235.translatedRoot
  t2 := Elkies28.K28Z005.datum236.translatedRoot
  exponent := Elkies28.K28Z005.datum234.exponent
  root0 := Elkies28.K28Z005.datum234.root
  root1 := Elkies28.K28Z005.datum235.root
  root2 := Elkies28.K28Z005.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52651, by decide⟩ ⟨52652, by decide⟩ ⟨52653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142435) = [(52651, 2), (52652, 2), (52653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum234 (mem263 Elkies28.K28Z005.datum234 hm0) ⟨52651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum235 (mem263 Elkies28.K28Z005.datum235 hm1) ⟨52652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum236 (mem263 Elkies28.K28Z005.datum236 hm2) ⟨52653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142435

namespace Row142436
local instance : Fact (Nat.Prime 649361) := ⟨Elkies28.K28Z005.datum237.prime⟩
noncomputable def split : SplitData 649361 where
  t0 := Elkies28.K28Z005.datum237.translatedRoot
  t1 := Elkies28.K28Z005.datum238.translatedRoot
  t2 := Elkies28.K28Z005.datum239.translatedRoot
  exponent := Elkies28.K28Z005.datum237.exponent
  root0 := Elkies28.K28Z005.datum237.root
  root1 := Elkies28.K28Z005.datum238.root
  root2 := Elkies28.K28Z005.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52654, by decide⟩ ⟨52655, by decide⟩ ⟨52656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142436) = [(52654, 2), (52655, 2), (52656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum237 (mem263 Elkies28.K28Z005.datum237 hm0) ⟨52654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum238 (mem263 Elkies28.K28Z005.datum238 hm1) ⟨52655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum239 (mem263 Elkies28.K28Z005.datum239 hm2) ⟨52656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142436

namespace Row142437
local instance : Fact (Nat.Prime 649457) := ⟨Elkies28.K28Z005.datum243.prime⟩
noncomputable def split : SplitData 649457 where
  t0 := Elkies28.K28Z005.datum243.translatedRoot
  t1 := Elkies28.K28Z005.datum244.translatedRoot
  t2 := Elkies28.K28Z005.datum245.translatedRoot
  exponent := Elkies28.K28Z005.datum243.exponent
  root0 := Elkies28.K28Z005.datum243.root
  root1 := Elkies28.K28Z005.datum244.root
  root2 := Elkies28.K28Z005.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52660, by decide⟩ ⟨52661, by decide⟩ ⟨52662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142437) = [(52660, 2), (52661, 2), (52662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum243 (mem263 Elkies28.K28Z005.datum243 hm0) ⟨52660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum244 (mem263 Elkies28.K28Z005.datum244 hm1) ⟨52661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum245 (mem263 Elkies28.K28Z005.datum245 hm2) ⟨52662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142437

namespace Row142438
local instance : Fact (Nat.Prime 649499) := ⟨Elkies28.K28Z005.datum248.prime⟩
noncomputable def split : SplitData 649499 where
  t0 := Elkies28.K28Z005.datum248.translatedRoot
  t1 := Elkies28.K28Z005.datum249.translatedRoot
  t2 := Elkies28.K28Z005.datum250.translatedRoot
  exponent := Elkies28.K28Z005.datum248.exponent
  root0 := Elkies28.K28Z005.datum248.root
  root1 := Elkies28.K28Z005.datum249.root
  root2 := Elkies28.K28Z005.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52665, by decide⟩ ⟨52666, by decide⟩ ⟨52667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142438) = [(52665, 2), (52666, 2), (52667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum248 (mem263 Elkies28.K28Z005.datum248 hm0) ⟨52665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum249 (mem263 Elkies28.K28Z005.datum249 hm1) ⟨52666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum250 (mem263 Elkies28.K28Z005.datum250 hm2) ⟨52667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142438

namespace Row142439
local instance : Fact (Nat.Prime 649541) := ⟨Elkies28.K28Z005.datum254.prime⟩
noncomputable def split : SplitData 649541 where
  t0 := Elkies28.K28Z005.datum254.translatedRoot
  t1 := Elkies28.K28Z005.datum255.translatedRoot
  t2 := Elkies28.K28Z005.datum256.translatedRoot
  exponent := Elkies28.K28Z005.datum254.exponent
  root0 := Elkies28.K28Z005.datum254.root
  root1 := Elkies28.K28Z005.datum255.root
  root2 := Elkies28.K28Z005.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52671, by decide⟩ ⟨52672, by decide⟩ ⟨52673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142439) = [(52671, 2), (52672, 2), (52673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum254 (mem263 Elkies28.K28Z005.datum254 hm0) ⟨52671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum255 (mem263 Elkies28.K28Z005.datum255 hm1) ⟨52672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum256 (mem263 Elkies28.K28Z005.datum256 hm2) ⟨52673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142439

namespace Row142440
local instance : Fact (Nat.Prime 649651) := ⟨Elkies28.K28Z005.datum263.prime⟩
noncomputable def split : SplitData 649651 where
  t0 := Elkies28.K28Z005.datum263.translatedRoot
  t1 := Elkies28.K28Z005.datum264.translatedRoot
  t2 := Elkies28.K28Z005.datum265.translatedRoot
  exponent := Elkies28.K28Z005.datum263.exponent
  root0 := Elkies28.K28Z005.datum263.root
  root1 := Elkies28.K28Z005.datum264.root
  root2 := Elkies28.K28Z005.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52680, by decide⟩ ⟨52681, by decide⟩ ⟨52682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142440) = [(52680, 2), (52681, 2), (52682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum263 (mem263 Elkies28.K28Z005.datum263 hm0) ⟨52680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum264 (mem263 Elkies28.K28Z005.datum264 hm1) ⟨52681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum265 (mem263 Elkies28.K28Z005.datum265 hm2) ⟨52682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142440

namespace Row142441
local instance : Fact (Nat.Prime 649739) := ⟨Elkies28.K28Z005.datum270.prime⟩
noncomputable def split : SplitData 649739 where
  t0 := Elkies28.K28Z005.datum270.translatedRoot
  t1 := Elkies28.K28Z005.datum271.translatedRoot
  t2 := Elkies28.K28Z005.datum272.translatedRoot
  exponent := Elkies28.K28Z005.datum270.exponent
  root0 := Elkies28.K28Z005.datum270.root
  root1 := Elkies28.K28Z005.datum271.root
  root2 := Elkies28.K28Z005.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52687, by decide⟩ ⟨52688, by decide⟩ ⟨52689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142441) = [(52687, 2), (52688, 2), (52689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum270 (mem263 Elkies28.K28Z005.datum270 hm0) ⟨52687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum271 (mem263 Elkies28.K28Z005.datum271 hm1) ⟨52688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum272 (mem263 Elkies28.K28Z005.datum272 hm2) ⟨52689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142441

namespace Row142442
local instance : Fact (Nat.Prime 649771) := ⟨Elkies28.K28Z005.datum274.prime⟩
noncomputable def split : SplitData 649771 where
  t0 := Elkies28.K28Z005.datum274.translatedRoot
  t1 := Elkies28.K28Z005.datum275.translatedRoot
  t2 := Elkies28.K28Z005.datum276.translatedRoot
  exponent := Elkies28.K28Z005.datum274.exponent
  root0 := Elkies28.K28Z005.datum274.root
  root1 := Elkies28.K28Z005.datum275.root
  root2 := Elkies28.K28Z005.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52691, by decide⟩ ⟨52692, by decide⟩ ⟨52693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142442) = [(52691, 2), (52692, 2), (52693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum274 (mem263 Elkies28.K28Z005.datum274 hm0) ⟨52691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum275 (mem263 Elkies28.K28Z005.datum275 hm1) ⟨52692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum276 (mem263 Elkies28.K28Z005.datum276 hm2) ⟨52693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142442

namespace Row142443
local instance : Fact (Nat.Prime 649787) := ⟨Elkies28.K28Z005.datum279.prime⟩
noncomputable def split : SplitData 649787 where
  t0 := Elkies28.K28Z005.datum279.translatedRoot
  t1 := Elkies28.K28Z005.datum280.translatedRoot
  t2 := Elkies28.K28Z005.datum281.translatedRoot
  exponent := Elkies28.K28Z005.datum279.exponent
  root0 := Elkies28.K28Z005.datum279.root
  root1 := Elkies28.K28Z005.datum280.root
  root2 := Elkies28.K28Z005.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52696, by decide⟩ ⟨52697, by decide⟩ ⟨52698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142443) = [(52696, 2), (52697, 2), (52698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum279 (mem263 Elkies28.K28Z005.datum279 hm0) ⟨52696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum280 (mem263 Elkies28.K28Z005.datum280 hm1) ⟨52697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum281 (mem263 Elkies28.K28Z005.datum281 hm2) ⟨52698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142443

namespace Row142444
local instance : Fact (Nat.Prime 649849) := ⟨Elkies28.K28Z005.datum284.prime⟩
noncomputable def split : SplitData 649849 where
  t0 := Elkies28.K28Z005.datum284.translatedRoot
  t1 := Elkies28.K28Z005.datum285.translatedRoot
  t2 := Elkies28.K28Z005.datum286.translatedRoot
  exponent := Elkies28.K28Z005.datum284.exponent
  root0 := Elkies28.K28Z005.datum284.root
  root1 := Elkies28.K28Z005.datum285.root
  root2 := Elkies28.K28Z005.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52701, by decide⟩ ⟨52702, by decide⟩ ⟨52703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142444) = [(52701, 2), (52702, 2), (52703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum284 (mem263 Elkies28.K28Z005.datum284 hm0) ⟨52701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum285 (mem263 Elkies28.K28Z005.datum285 hm1) ⟨52702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum286 (mem263 Elkies28.K28Z005.datum286 hm2) ⟨52703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142444

namespace Row142445
local instance : Fact (Nat.Prime 650017) := ⟨Elkies28.K28Z005.datum293.prime⟩
noncomputable def split : SplitData 650017 where
  t0 := Elkies28.K28Z005.datum293.translatedRoot
  t1 := Elkies28.K28Z005.datum294.translatedRoot
  t2 := Elkies28.K28Z005.datum295.translatedRoot
  exponent := Elkies28.K28Z005.datum293.exponent
  root0 := Elkies28.K28Z005.datum293.root
  root1 := Elkies28.K28Z005.datum294.root
  root2 := Elkies28.K28Z005.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52710, by decide⟩ ⟨52711, by decide⟩ ⟨52712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142445) = [(52710, 2), (52711, 2), (52712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum293 (mem263 Elkies28.K28Z005.datum293 hm0) ⟨52710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum294 (mem263 Elkies28.K28Z005.datum294 hm1) ⟨52711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum295 (mem263 Elkies28.K28Z005.datum295 hm2) ⟨52712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142445

namespace Row142446
local instance : Fact (Nat.Prime 650189) := ⟨Elkies28.K28Z005.datum301.prime⟩
noncomputable def split : SplitData 650189 where
  t0 := Elkies28.K28Z005.datum301.translatedRoot
  t1 := Elkies28.K28Z005.datum302.translatedRoot
  t2 := Elkies28.K28Z005.datum303.translatedRoot
  exponent := Elkies28.K28Z005.datum301.exponent
  root0 := Elkies28.K28Z005.datum301.root
  root1 := Elkies28.K28Z005.datum302.root
  root2 := Elkies28.K28Z005.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52718, by decide⟩ ⟨52719, by decide⟩ ⟨52720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142446) = [(52718, 2), (52719, 2), (52720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum301 (mem263 Elkies28.K28Z005.datum301 hm0) ⟨52718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum302 (mem263 Elkies28.K28Z005.datum302 hm1) ⟨52719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum303 (mem263 Elkies28.K28Z005.datum303 hm2) ⟨52720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142446

namespace Row142447
local instance : Fact (Nat.Prime 650413) := ⟨Elkies28.K28Z005.datum310.prime⟩
noncomputable def split : SplitData 650413 where
  t0 := Elkies28.K28Z005.datum310.translatedRoot
  t1 := Elkies28.K28Z005.datum311.translatedRoot
  t2 := Elkies28.K28Z005.datum312.translatedRoot
  exponent := Elkies28.K28Z005.datum310.exponent
  root0 := Elkies28.K28Z005.datum310.root
  root1 := Elkies28.K28Z005.datum311.root
  root2 := Elkies28.K28Z005.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52727, by decide⟩ ⟨52728, by decide⟩ ⟨52729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142447) = [(52727, 2), (52728, 2), (52729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum310 (mem263 Elkies28.K28Z005.datum310 hm0) ⟨52727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum311 (mem263 Elkies28.K28Z005.datum311 hm1) ⟨52728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum312 (mem263 Elkies28.K28Z005.datum312 hm2) ⟨52729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142447

def part000 : List (Fin 149155) := [rowFin 142348, rowFin 142349, rowFin 142350, rowFin 142351, rowFin 142352, rowFin 142353, rowFin 142354, rowFin 142355, rowFin 142356, rowFin 142357]

def part001 : List (Fin 149155) := [rowFin 142358, rowFin 142359, rowFin 142360, rowFin 142361, rowFin 142362, rowFin 142363, rowFin 142364, rowFin 142365, rowFin 142366, rowFin 142367]

def part002 : List (Fin 149155) := [rowFin 142368, rowFin 142369, rowFin 142370, rowFin 142371, rowFin 142372, rowFin 142373, rowFin 142374, rowFin 142375, rowFin 142376, rowFin 142377]

def part003 : List (Fin 149155) := [rowFin 142378, rowFin 142379, rowFin 142380, rowFin 142381, rowFin 142382, rowFin 142383, rowFin 142384, rowFin 142385, rowFin 142386, rowFin 142387]

def part004 : List (Fin 149155) := [rowFin 142388, rowFin 142389, rowFin 142390, rowFin 142391, rowFin 142392, rowFin 142393, rowFin 142394, rowFin 142395, rowFin 142396, rowFin 142397]

def part005 : List (Fin 149155) := [rowFin 142398, rowFin 142399, rowFin 142400, rowFin 142401, rowFin 142402, rowFin 142403, rowFin 142404, rowFin 142405, rowFin 142406, rowFin 142407]

def part006 : List (Fin 149155) := [rowFin 142408, rowFin 142409, rowFin 142410, rowFin 142411, rowFin 142412, rowFin 142413, rowFin 142414, rowFin 142415, rowFin 142416, rowFin 142417]

def part007 : List (Fin 149155) := [rowFin 142418, rowFin 142419, rowFin 142420, rowFin 142421, rowFin 142422, rowFin 142423, rowFin 142424, rowFin 142425, rowFin 142426, rowFin 142427]

def part008 : List (Fin 149155) := [rowFin 142428, rowFin 142429, rowFin 142430, rowFin 142431, rowFin 142432, rowFin 142433, rowFin 142434, rowFin 142435, rowFin 142436, rowFin 142437]

def part009 : List (Fin 149155) := [rowFin 142438, rowFin 142439, rowFin 142440, rowFin 142441, rowFin 142442, rowFin 142443, rowFin 142444, rowFin 142445, rowFin 142446, rowFin 142447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142348.done (And.intro Row142349.done (And.intro Row142350.done (And.intro Row142351.done (And.intro Row142352.done (And.intro Row142353.done (And.intro Row142354.done (And.intro Row142355.done (And.intro Row142356.done (Row142357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142358.done (And.intro Row142359.done (And.intro Row142360.done (And.intro Row142361.done (And.intro Row142362.done (And.intro Row142363.done (And.intro Row142364.done (And.intro Row142365.done (And.intro Row142366.done (Row142367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142368.done (And.intro Row142369.done (And.intro Row142370.done (And.intro Row142371.done (And.intro Row142372.done (And.intro Row142373.done (And.intro Row142374.done (And.intro Row142375.done (And.intro Row142376.done (Row142377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142378.done (And.intro Row142379.done (And.intro Row142380.done (And.intro Row142381.done (And.intro Row142382.done (And.intro Row142383.done (And.intro Row142384.done (And.intro Row142385.done (And.intro Row142386.done (Row142387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142388.done (And.intro Row142389.done (And.intro Row142390.done (And.intro Row142391.done (And.intro Row142392.done (And.intro Row142393.done (And.intro Row142394.done (And.intro Row142395.done (And.intro Row142396.done (Row142397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142398.done (And.intro Row142399.done (And.intro Row142400.done (And.intro Row142401.done (And.intro Row142402.done (And.intro Row142403.done (And.intro Row142404.done (And.intro Row142405.done (And.intro Row142406.done (Row142407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142408.done (And.intro Row142409.done (And.intro Row142410.done (And.intro Row142411.done (And.intro Row142412.done (And.intro Row142413.done (And.intro Row142414.done (And.intro Row142415.done (And.intro Row142416.done (Row142417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142418.done (And.intro Row142419.done (And.intro Row142420.done (And.intro Row142421.done (And.intro Row142422.done (And.intro Row142423.done (And.intro Row142424.done (And.intro Row142425.done (And.intro Row142426.done (Row142427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142428.done (And.intro Row142429.done (And.intro Row142430.done (And.intro Row142431.done (And.intro Row142432.done (And.intro Row142433.done (And.intro Row142434.done (And.intro Row142435.done (And.intro Row142436.done (Row142437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142438.done (And.intro Row142439.done (And.intro Row142440.done (And.intro Row142441.done (And.intro Row142442.done (And.intro Row142443.done (And.intro Row142444.done (And.intro Row142445.done (And.intro Row142446.done (Row142447.done)))))))))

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
end Elkies28.ScalarShards.G088
