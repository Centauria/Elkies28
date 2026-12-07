import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z022
import roots.K28Z023

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G118
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem350 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C350.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem351 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C351.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem352 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C352.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))

private lemma mem353 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C353.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row145348
local instance : Fact (Nat.Prime 886511) := ⟨Elkies28.K28Z022.datum751.prime⟩
noncomputable def split : SplitData 886511 where
  t0 := Elkies28.K28Z022.datum751.translatedRoot
  t1 := Elkies28.K28Z022.datum752.translatedRoot
  t2 := Elkies28.K28Z022.datum753.translatedRoot
  exponent := Elkies28.K28Z022.datum751.exponent
  root0 := Elkies28.K28Z022.datum751.root
  root1 := Elkies28.K28Z022.datum752.root
  root2 := Elkies28.K28Z022.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70168, by decide⟩ ⟨70169, by decide⟩ ⟨70170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145348) = [(70168, 2), (70169, 2), (70170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum751 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum752 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum753 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum751 (mem350 Elkies28.K28Z022.datum751 hm0) ⟨70168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum752 (mem350 Elkies28.K28Z022.datum752 hm1) ⟨70169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum753 (mem350 Elkies28.K28Z022.datum753 hm2) ⟨70170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145348

namespace Row145349
local instance : Fact (Nat.Prime 886541) := ⟨Elkies28.K28Z022.datum756.prime⟩
noncomputable def split : SplitData 886541 where
  t0 := Elkies28.K28Z022.datum756.translatedRoot
  t1 := Elkies28.K28Z022.datum757.translatedRoot
  t2 := Elkies28.K28Z022.datum758.translatedRoot
  exponent := Elkies28.K28Z022.datum756.exponent
  root0 := Elkies28.K28Z022.datum756.root
  root1 := Elkies28.K28Z022.datum757.root
  root2 := Elkies28.K28Z022.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70173, by decide⟩ ⟨70174, by decide⟩ ⟨70175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145349) = [(70173, 2), (70174, 2), (70175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum756 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum757 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum758 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum756 (mem350 Elkies28.K28Z022.datum756 hm0) ⟨70173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum757 (mem350 Elkies28.K28Z022.datum757 hm1) ⟨70174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum758 (mem350 Elkies28.K28Z022.datum758 hm2) ⟨70175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145349

namespace Row145350
local instance : Fact (Nat.Prime 886583) := ⟨Elkies28.K28Z022.datum761.prime⟩
noncomputable def split : SplitData 886583 where
  t0 := Elkies28.K28Z022.datum761.translatedRoot
  t1 := Elkies28.K28Z022.datum762.translatedRoot
  t2 := Elkies28.K28Z022.datum763.translatedRoot
  exponent := Elkies28.K28Z022.datum761.exponent
  root0 := Elkies28.K28Z022.datum761.root
  root1 := Elkies28.K28Z022.datum762.root
  root2 := Elkies28.K28Z022.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70178, by decide⟩ ⟨70179, by decide⟩ ⟨70180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145350) = [(70178, 2), (70179, 2), (70180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum761 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum762 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum763 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum761 (mem350 Elkies28.K28Z022.datum761 hm0) ⟨70178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum762 (mem350 Elkies28.K28Z022.datum762 hm1) ⟨70179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum763 (mem350 Elkies28.K28Z022.datum763 hm2) ⟨70180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145350

namespace Row145351
local instance : Fact (Nat.Prime 886913) := ⟨Elkies28.K28Z022.datum773.prime⟩
noncomputable def split : SplitData 886913 where
  t0 := Elkies28.K28Z022.datum773.translatedRoot
  t1 := Elkies28.K28Z022.datum774.translatedRoot
  t2 := Elkies28.K28Z022.datum775.translatedRoot
  exponent := Elkies28.K28Z022.datum773.exponent
  root0 := Elkies28.K28Z022.datum773.root
  root1 := Elkies28.K28Z022.datum774.root
  root2 := Elkies28.K28Z022.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70190, by decide⟩ ⟨70191, by decide⟩ ⟨70192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145351) = [(70190, 2), (70191, 2), (70192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum773 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum774 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum775 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum773 (mem350 Elkies28.K28Z022.datum773 hm0) ⟨70190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum774 (mem350 Elkies28.K28Z022.datum774 hm1) ⟨70191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum775 (mem350 Elkies28.K28Z022.datum775 hm2) ⟨70192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145351

namespace Row145352
local instance : Fact (Nat.Prime 886981) := ⟨Elkies28.K28Z022.datum778.prime⟩
noncomputable def split : SplitData 886981 where
  t0 := Elkies28.K28Z022.datum778.translatedRoot
  t1 := Elkies28.K28Z022.datum779.translatedRoot
  t2 := Elkies28.K28Z022.datum780.translatedRoot
  exponent := Elkies28.K28Z022.datum778.exponent
  root0 := Elkies28.K28Z022.datum778.root
  root1 := Elkies28.K28Z022.datum779.root
  root2 := Elkies28.K28Z022.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70195, by decide⟩ ⟨70196, by decide⟩ ⟨70197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145352) = [(70195, 2), (70196, 2), (70197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum778 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum779 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum780 ∈ Elkies28.K28C350.rawData := by simp [Elkies28.K28C350.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum778 (mem350 Elkies28.K28Z022.datum778 hm0) ⟨70195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum779 (mem350 Elkies28.K28Z022.datum779 hm1) ⟨70196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum780 (mem350 Elkies28.K28Z022.datum780 hm2) ⟨70197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145352

namespace Row145353
local instance : Fact (Nat.Prime 887323) := ⟨Elkies28.K28Z022.datum800.prime⟩
noncomputable def split : SplitData 887323 where
  t0 := Elkies28.K28Z022.datum800.translatedRoot
  t1 := Elkies28.K28Z022.datum801.translatedRoot
  t2 := Elkies28.K28Z022.datum802.translatedRoot
  exponent := Elkies28.K28Z022.datum800.exponent
  root0 := Elkies28.K28Z022.datum800.root
  root1 := Elkies28.K28Z022.datum801.root
  root2 := Elkies28.K28Z022.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70217, by decide⟩ ⟨70218, by decide⟩ ⟨70219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145353) = [(70217, 2), (70218, 2), (70219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum800 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum801 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum802 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum800 (mem351 Elkies28.K28Z022.datum800 hm0) ⟨70217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum801 (mem351 Elkies28.K28Z022.datum801 hm1) ⟨70218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum802 (mem351 Elkies28.K28Z022.datum802 hm2) ⟨70219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145353

namespace Row145354
local instance : Fact (Nat.Prime 887377) := ⟨Elkies28.K28Z022.datum803.prime⟩
noncomputable def split : SplitData 887377 where
  t0 := Elkies28.K28Z022.datum803.translatedRoot
  t1 := Elkies28.K28Z022.datum804.translatedRoot
  t2 := Elkies28.K28Z022.datum805.translatedRoot
  exponent := Elkies28.K28Z022.datum803.exponent
  root0 := Elkies28.K28Z022.datum803.root
  root1 := Elkies28.K28Z022.datum804.root
  root2 := Elkies28.K28Z022.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70220, by decide⟩ ⟨70221, by decide⟩ ⟨70222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145354) = [(70220, 2), (70221, 2), (70222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum803 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum804 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum805 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum803 (mem351 Elkies28.K28Z022.datum803 hm0) ⟨70220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum804 (mem351 Elkies28.K28Z022.datum804 hm1) ⟨70221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum805 (mem351 Elkies28.K28Z022.datum805 hm2) ⟨70222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145354

namespace Row145355
local instance : Fact (Nat.Prime 887423) := ⟨Elkies28.K28Z022.datum808.prime⟩
noncomputable def split : SplitData 887423 where
  t0 := Elkies28.K28Z022.datum808.translatedRoot
  t1 := Elkies28.K28Z022.datum809.translatedRoot
  t2 := Elkies28.K28Z022.datum810.translatedRoot
  exponent := Elkies28.K28Z022.datum808.exponent
  root0 := Elkies28.K28Z022.datum808.root
  root1 := Elkies28.K28Z022.datum809.root
  root2 := Elkies28.K28Z022.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70225, by decide⟩ ⟨70226, by decide⟩ ⟨70227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145355) = [(70225, 2), (70226, 2), (70227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum808 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum809 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum810 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum808 (mem351 Elkies28.K28Z022.datum808 hm0) ⟨70225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum809 (mem351 Elkies28.K28Z022.datum809 hm1) ⟨70226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum810 (mem351 Elkies28.K28Z022.datum810 hm2) ⟨70227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145355

namespace Row145356
local instance : Fact (Nat.Prime 887449) := ⟨Elkies28.K28Z022.datum811.prime⟩
noncomputable def split : SplitData 887449 where
  t0 := Elkies28.K28Z022.datum811.translatedRoot
  t1 := Elkies28.K28Z022.datum812.translatedRoot
  t2 := Elkies28.K28Z022.datum813.translatedRoot
  exponent := Elkies28.K28Z022.datum811.exponent
  root0 := Elkies28.K28Z022.datum811.root
  root1 := Elkies28.K28Z022.datum812.root
  root2 := Elkies28.K28Z022.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70228, by decide⟩ ⟨70229, by decide⟩ ⟨70230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145356) = [(70228, 2), (70229, 2), (70230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum811 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum812 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum813 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum811 (mem351 Elkies28.K28Z022.datum811 hm0) ⟨70228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum812 (mem351 Elkies28.K28Z022.datum812 hm1) ⟨70229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum813 (mem351 Elkies28.K28Z022.datum813 hm2) ⟨70230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145356

namespace Row145357
local instance : Fact (Nat.Prime 887479) := ⟨Elkies28.K28Z022.datum815.prime⟩
noncomputable def split : SplitData 887479 where
  t0 := Elkies28.K28Z022.datum815.translatedRoot
  t1 := Elkies28.K28Z022.datum816.translatedRoot
  t2 := Elkies28.K28Z022.datum817.translatedRoot
  exponent := Elkies28.K28Z022.datum815.exponent
  root0 := Elkies28.K28Z022.datum815.root
  root1 := Elkies28.K28Z022.datum816.root
  root2 := Elkies28.K28Z022.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70232, by decide⟩ ⟨70233, by decide⟩ ⟨70234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145357) = [(70232, 2), (70233, 2), (70234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum815 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum816 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum817 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum815 (mem351 Elkies28.K28Z022.datum815 hm0) ⟨70232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum816 (mem351 Elkies28.K28Z022.datum816 hm1) ⟨70233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum817 (mem351 Elkies28.K28Z022.datum817 hm2) ⟨70234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145357

namespace Row145358
local instance : Fact (Nat.Prime 887483) := ⟨Elkies28.K28Z022.datum818.prime⟩
noncomputable def split : SplitData 887483 where
  t0 := Elkies28.K28Z022.datum818.translatedRoot
  t1 := Elkies28.K28Z022.datum819.translatedRoot
  t2 := Elkies28.K28Z022.datum820.translatedRoot
  exponent := Elkies28.K28Z022.datum818.exponent
  root0 := Elkies28.K28Z022.datum818.root
  root1 := Elkies28.K28Z022.datum819.root
  root2 := Elkies28.K28Z022.datum820.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70235, by decide⟩ ⟨70236, by decide⟩ ⟨70237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145358) = [(70235, 2), (70236, 2), (70237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum818 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum819 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum820 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum818 (mem351 Elkies28.K28Z022.datum818 hm0) ⟨70235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum819 (mem351 Elkies28.K28Z022.datum819 hm1) ⟨70236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum820 (mem351 Elkies28.K28Z022.datum820 hm2) ⟨70237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145358

namespace Row145359
local instance : Fact (Nat.Prime 887633) := ⟨Elkies28.K28Z022.datum829.prime⟩
noncomputable def split : SplitData 887633 where
  t0 := Elkies28.K28Z022.datum829.translatedRoot
  t1 := Elkies28.K28Z022.datum830.translatedRoot
  t2 := Elkies28.K28Z022.datum831.translatedRoot
  exponent := Elkies28.K28Z022.datum829.exponent
  root0 := Elkies28.K28Z022.datum829.root
  root1 := Elkies28.K28Z022.datum830.root
  root2 := Elkies28.K28Z022.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70246, by decide⟩ ⟨70247, by decide⟩ ⟨70248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145359) = [(70246, 2), (70247, 2), (70248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum829 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum830 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum831 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum829 (mem351 Elkies28.K28Z022.datum829 hm0) ⟨70246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum830 (mem351 Elkies28.K28Z022.datum830 hm1) ⟨70247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum831 (mem351 Elkies28.K28Z022.datum831 hm2) ⟨70248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145359

namespace Row145360
local instance : Fact (Nat.Prime 887671) := ⟨Elkies28.K28Z022.datum835.prime⟩
noncomputable def split : SplitData 887671 where
  t0 := Elkies28.K28Z022.datum835.translatedRoot
  t1 := Elkies28.K28Z022.datum836.translatedRoot
  t2 := Elkies28.K28Z022.datum837.translatedRoot
  exponent := Elkies28.K28Z022.datum835.exponent
  root0 := Elkies28.K28Z022.datum835.root
  root1 := Elkies28.K28Z022.datum836.root
  root2 := Elkies28.K28Z022.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70252, by decide⟩ ⟨70253, by decide⟩ ⟨70254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145360) = [(70252, 2), (70253, 2), (70254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum835 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum836 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum837 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum835 (mem351 Elkies28.K28Z022.datum835 hm0) ⟨70252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum836 (mem351 Elkies28.K28Z022.datum836 hm1) ⟨70253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum837 (mem351 Elkies28.K28Z022.datum837 hm2) ⟨70254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145360

namespace Row145361
local instance : Fact (Nat.Prime 887849) := ⟨Elkies28.K28Z022.datum845.prime⟩
noncomputable def split : SplitData 887849 where
  t0 := Elkies28.K28Z022.datum845.translatedRoot
  t1 := Elkies28.K28Z022.datum846.translatedRoot
  t2 := Elkies28.K28Z022.datum847.translatedRoot
  exponent := Elkies28.K28Z022.datum845.exponent
  root0 := Elkies28.K28Z022.datum845.root
  root1 := Elkies28.K28Z022.datum846.root
  root2 := Elkies28.K28Z022.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70262, by decide⟩ ⟨70263, by decide⟩ ⟨70264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145361) = [(70262, 2), (70263, 2), (70264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum845 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum846 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum847 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum845 (mem351 Elkies28.K28Z022.datum845 hm0) ⟨70262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum846 (mem351 Elkies28.K28Z022.datum846 hm1) ⟨70263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum847 (mem351 Elkies28.K28Z022.datum847 hm2) ⟨70264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145361

namespace Row145362
local instance : Fact (Nat.Prime 887903) := ⟨Elkies28.K28Z022.datum848.prime⟩
noncomputable def split : SplitData 887903 where
  t0 := Elkies28.K28Z022.datum848.translatedRoot
  t1 := Elkies28.K28Z022.datum849.translatedRoot
  t2 := Elkies28.K28Z022.datum850.translatedRoot
  exponent := Elkies28.K28Z022.datum848.exponent
  root0 := Elkies28.K28Z022.datum848.root
  root1 := Elkies28.K28Z022.datum849.root
  root2 := Elkies28.K28Z022.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70265, by decide⟩ ⟨70266, by decide⟩ ⟨70267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145362) = [(70265, 2), (70266, 2), (70267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum848 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum849 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum850 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum848 (mem351 Elkies28.K28Z022.datum848 hm0) ⟨70265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum849 (mem351 Elkies28.K28Z022.datum849 hm1) ⟨70266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum850 (mem351 Elkies28.K28Z022.datum850 hm2) ⟨70267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145362

namespace Row145363
local instance : Fact (Nat.Prime 887947) := ⟨Elkies28.K28Z022.datum853.prime⟩
noncomputable def split : SplitData 887947 where
  t0 := Elkies28.K28Z022.datum853.translatedRoot
  t1 := Elkies28.K28Z022.datum854.translatedRoot
  t2 := Elkies28.K28Z022.datum855.translatedRoot
  exponent := Elkies28.K28Z022.datum853.exponent
  root0 := Elkies28.K28Z022.datum853.root
  root1 := Elkies28.K28Z022.datum854.root
  root2 := Elkies28.K28Z022.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70270, by decide⟩ ⟨70271, by decide⟩ ⟨70272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145363) = [(70270, 2), (70271, 2), (70272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum853 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum854 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum855 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum853 (mem351 Elkies28.K28Z022.datum853 hm0) ⟨70270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum854 (mem351 Elkies28.K28Z022.datum854 hm1) ⟨70271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum855 (mem351 Elkies28.K28Z022.datum855 hm2) ⟨70272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145363

namespace Row145364
local instance : Fact (Nat.Prime 887987) := ⟨Elkies28.K28Z022.datum856.prime⟩
noncomputable def split : SplitData 887987 where
  t0 := Elkies28.K28Z022.datum856.translatedRoot
  t1 := Elkies28.K28Z022.datum857.translatedRoot
  t2 := Elkies28.K28Z022.datum858.translatedRoot
  exponent := Elkies28.K28Z022.datum856.exponent
  root0 := Elkies28.K28Z022.datum856.root
  root1 := Elkies28.K28Z022.datum857.root
  root2 := Elkies28.K28Z022.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70273, by decide⟩ ⟨70274, by decide⟩ ⟨70275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145364) = [(70273, 2), (70274, 2), (70275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum856 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum857 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum858 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum856 (mem351 Elkies28.K28Z022.datum856 hm0) ⟨70273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum857 (mem351 Elkies28.K28Z022.datum857 hm1) ⟨70274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum858 (mem351 Elkies28.K28Z022.datum858 hm2) ⟨70275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145364

namespace Row145365
local instance : Fact (Nat.Prime 888059) := ⟨Elkies28.K28Z022.datum862.prime⟩
noncomputable def split : SplitData 888059 where
  t0 := Elkies28.K28Z022.datum862.translatedRoot
  t1 := Elkies28.K28Z022.datum863.translatedRoot
  t2 := Elkies28.K28Z022.datum864.translatedRoot
  exponent := Elkies28.K28Z022.datum862.exponent
  root0 := Elkies28.K28Z022.datum862.root
  root1 := Elkies28.K28Z022.datum863.root
  root2 := Elkies28.K28Z022.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70279, by decide⟩ ⟨70280, by decide⟩ ⟨70281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145365) = [(70279, 2), (70280, 2), (70281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum862 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum863 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum864 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum862 (mem351 Elkies28.K28Z022.datum862 hm0) ⟨70279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum863 (mem351 Elkies28.K28Z022.datum863 hm1) ⟨70280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum864 (mem351 Elkies28.K28Z022.datum864 hm2) ⟨70281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145365

namespace Row145366
local instance : Fact (Nat.Prime 888077) := ⟨Elkies28.K28Z022.datum866.prime⟩
noncomputable def split : SplitData 888077 where
  t0 := Elkies28.K28Z022.datum866.translatedRoot
  t1 := Elkies28.K28Z022.datum867.translatedRoot
  t2 := Elkies28.K28Z022.datum868.translatedRoot
  exponent := Elkies28.K28Z022.datum866.exponent
  root0 := Elkies28.K28Z022.datum866.root
  root1 := Elkies28.K28Z022.datum867.root
  root2 := Elkies28.K28Z022.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70283, by decide⟩ ⟨70284, by decide⟩ ⟨70285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145366) = [(70283, 2), (70284, 2), (70285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum866 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum867 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum868 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum866 (mem351 Elkies28.K28Z022.datum866 hm0) ⟨70283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum867 (mem351 Elkies28.K28Z022.datum867 hm1) ⟨70284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum868 (mem351 Elkies28.K28Z022.datum868 hm2) ⟨70285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145366

namespace Row145367
local instance : Fact (Nat.Prime 888179) := ⟨Elkies28.K28Z022.datum872.prime⟩
noncomputable def split : SplitData 888179 where
  t0 := Elkies28.K28Z022.datum872.translatedRoot
  t1 := Elkies28.K28Z022.datum873.translatedRoot
  t2 := Elkies28.K28Z022.datum874.translatedRoot
  exponent := Elkies28.K28Z022.datum872.exponent
  root0 := Elkies28.K28Z022.datum872.root
  root1 := Elkies28.K28Z022.datum873.root
  root2 := Elkies28.K28Z022.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70289, by decide⟩ ⟨70290, by decide⟩ ⟨70291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145367) = [(70289, 2), (70290, 2), (70291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum872 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum873 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum874 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum872 (mem351 Elkies28.K28Z022.datum872 hm0) ⟨70289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum873 (mem351 Elkies28.K28Z022.datum873 hm1) ⟨70290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum874 (mem351 Elkies28.K28Z022.datum874 hm2) ⟨70291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145367

namespace Row145368
local instance : Fact (Nat.Prime 888287) := ⟨Elkies28.K28Z022.datum879.prime⟩
noncomputable def split : SplitData 888287 where
  t0 := Elkies28.K28Z022.datum879.translatedRoot
  t1 := Elkies28.K28Z022.datum880.translatedRoot
  t2 := Elkies28.K28Z022.datum881.translatedRoot
  exponent := Elkies28.K28Z022.datum879.exponent
  root0 := Elkies28.K28Z022.datum879.root
  root1 := Elkies28.K28Z022.datum880.root
  root2 := Elkies28.K28Z022.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70296, by decide⟩ ⟨70297, by decide⟩ ⟨70298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145368) = [(70296, 2), (70297, 2), (70298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum879 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum880 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum881 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum879 (mem351 Elkies28.K28Z022.datum879 hm0) ⟨70296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum880 (mem351 Elkies28.K28Z022.datum880 hm1) ⟨70297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum881 (mem351 Elkies28.K28Z022.datum881 hm2) ⟨70298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145368

namespace Row145369
local instance : Fact (Nat.Prime 888319) := ⟨Elkies28.K28Z022.datum882.prime⟩
noncomputable def split : SplitData 888319 where
  t0 := Elkies28.K28Z022.datum882.translatedRoot
  t1 := Elkies28.K28Z022.datum883.translatedRoot
  t2 := Elkies28.K28Z022.datum884.translatedRoot
  exponent := Elkies28.K28Z022.datum882.exponent
  root0 := Elkies28.K28Z022.datum882.root
  root1 := Elkies28.K28Z022.datum883.root
  root2 := Elkies28.K28Z022.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70299, by decide⟩ ⟨70300, by decide⟩ ⟨70301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145369) = [(70299, 2), (70300, 2), (70301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum882 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum883 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum884 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum882 (mem351 Elkies28.K28Z022.datum882 hm0) ⟨70299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum883 (mem351 Elkies28.K28Z022.datum883 hm1) ⟨70300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum884 (mem351 Elkies28.K28Z022.datum884 hm2) ⟨70301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145369

namespace Row145370
local instance : Fact (Nat.Prime 888397) := ⟨Elkies28.K28Z022.datum889.prime⟩
noncomputable def split : SplitData 888397 where
  t0 := Elkies28.K28Z022.datum889.translatedRoot
  t1 := Elkies28.K28Z022.datum890.translatedRoot
  t2 := Elkies28.K28Z022.datum891.translatedRoot
  exponent := Elkies28.K28Z022.datum889.exponent
  root0 := Elkies28.K28Z022.datum889.root
  root1 := Elkies28.K28Z022.datum890.root
  root2 := Elkies28.K28Z022.datum891.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70306, by decide⟩ ⟨70307, by decide⟩ ⟨70308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145370) = [(70306, 2), (70307, 2), (70308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum889 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum890 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum891 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum889 (mem351 Elkies28.K28Z022.datum889 hm0) ⟨70306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum890 (mem351 Elkies28.K28Z022.datum890 hm1) ⟨70307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum891 (mem351 Elkies28.K28Z022.datum891 hm2) ⟨70308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145370

namespace Row145371
local instance : Fact (Nat.Prime 888413) := ⟨Elkies28.K28Z022.datum892.prime⟩
noncomputable def split : SplitData 888413 where
  t0 := Elkies28.K28Z022.datum892.translatedRoot
  t1 := Elkies28.K28Z022.datum893.translatedRoot
  t2 := Elkies28.K28Z022.datum894.translatedRoot
  exponent := Elkies28.K28Z022.datum892.exponent
  root0 := Elkies28.K28Z022.datum892.root
  root1 := Elkies28.K28Z022.datum893.root
  root2 := Elkies28.K28Z022.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70309, by decide⟩ ⟨70310, by decide⟩ ⟨70311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145371) = [(70309, 2), (70310, 2), (70311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum892 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum893 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum894 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum892 (mem351 Elkies28.K28Z022.datum892 hm0) ⟨70309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum893 (mem351 Elkies28.K28Z022.datum893 hm1) ⟨70310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum894 (mem351 Elkies28.K28Z022.datum894 hm2) ⟨70311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145371

namespace Row145372
local instance : Fact (Nat.Prime 888427) := ⟨Elkies28.K28Z022.datum895.prime⟩
noncomputable def split : SplitData 888427 where
  t0 := Elkies28.K28Z022.datum895.translatedRoot
  t1 := Elkies28.K28Z022.datum896.translatedRoot
  t2 := Elkies28.K28Z022.datum897.translatedRoot
  exponent := Elkies28.K28Z022.datum895.exponent
  root0 := Elkies28.K28Z022.datum895.root
  root1 := Elkies28.K28Z022.datum896.root
  root2 := Elkies28.K28Z022.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70312, by decide⟩ ⟨70313, by decide⟩ ⟨70314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145372) = [(70312, 2), (70313, 2), (70314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum895 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum896 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum897 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum895 (mem351 Elkies28.K28Z022.datum895 hm0) ⟨70312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum896 (mem351 Elkies28.K28Z022.datum896 hm1) ⟨70313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum897 (mem351 Elkies28.K28Z022.datum897 hm2) ⟨70314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145372

namespace Row145373
local instance : Fact (Nat.Prime 888773) := ⟨Elkies28.K28Z022.datum910.prime⟩
noncomputable def split : SplitData 888773 where
  t0 := Elkies28.K28Z022.datum910.translatedRoot
  t1 := Elkies28.K28Z022.datum911.translatedRoot
  t2 := Elkies28.K28Z022.datum912.translatedRoot
  exponent := Elkies28.K28Z022.datum910.exponent
  root0 := Elkies28.K28Z022.datum910.root
  root1 := Elkies28.K28Z022.datum911.root
  root2 := Elkies28.K28Z022.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70327, by decide⟩ ⟨70328, by decide⟩ ⟨70329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145373) = [(70327, 2), (70328, 2), (70329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum910 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum911 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum912 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum910 (mem351 Elkies28.K28Z022.datum910 hm0) ⟨70327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum911 (mem351 Elkies28.K28Z022.datum911 hm1) ⟨70328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum912 (mem351 Elkies28.K28Z022.datum912 hm2) ⟨70329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145373

namespace Row145374
local instance : Fact (Nat.Prime 888781) := ⟨Elkies28.K28Z022.datum914.prime⟩
noncomputable def split : SplitData 888781 where
  t0 := Elkies28.K28Z022.datum914.translatedRoot
  t1 := Elkies28.K28Z022.datum915.translatedRoot
  t2 := Elkies28.K28Z022.datum916.translatedRoot
  exponent := Elkies28.K28Z022.datum914.exponent
  root0 := Elkies28.K28Z022.datum914.root
  root1 := Elkies28.K28Z022.datum915.root
  root2 := Elkies28.K28Z022.datum916.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70331, by decide⟩ ⟨70332, by decide⟩ ⟨70333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145374) = [(70331, 2), (70332, 2), (70333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum914 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum915 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum916 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum914 (mem351 Elkies28.K28Z022.datum914 hm0) ⟨70331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum915 (mem351 Elkies28.K28Z022.datum915 hm1) ⟨70332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum916 (mem351 Elkies28.K28Z022.datum916 hm2) ⟨70333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145374

namespace Row145375
local instance : Fact (Nat.Prime 888793) := ⟨Elkies28.K28Z022.datum917.prime⟩
noncomputable def split : SplitData 888793 where
  t0 := Elkies28.K28Z022.datum917.translatedRoot
  t1 := Elkies28.K28Z022.datum918.translatedRoot
  t2 := Elkies28.K28Z022.datum919.translatedRoot
  exponent := Elkies28.K28Z022.datum917.exponent
  root0 := Elkies28.K28Z022.datum917.root
  root1 := Elkies28.K28Z022.datum918.root
  root2 := Elkies28.K28Z022.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70334, by decide⟩ ⟨70335, by decide⟩ ⟨70336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145375) = [(70334, 2), (70335, 2), (70336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum917 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum918 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum919 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum917 (mem351 Elkies28.K28Z022.datum917 hm0) ⟨70334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum918 (mem351 Elkies28.K28Z022.datum918 hm1) ⟨70335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum919 (mem351 Elkies28.K28Z022.datum919 hm2) ⟨70336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145375

namespace Row145376
local instance : Fact (Nat.Prime 888799) := ⟨Elkies28.K28Z022.datum920.prime⟩
noncomputable def split : SplitData 888799 where
  t0 := Elkies28.K28Z022.datum920.translatedRoot
  t1 := Elkies28.K28Z022.datum921.translatedRoot
  t2 := Elkies28.K28Z022.datum922.translatedRoot
  exponent := Elkies28.K28Z022.datum920.exponent
  root0 := Elkies28.K28Z022.datum920.root
  root1 := Elkies28.K28Z022.datum921.root
  root2 := Elkies28.K28Z022.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70337, by decide⟩ ⟨70338, by decide⟩ ⟨70339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145376) = [(70337, 2), (70338, 2), (70339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum920 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum921 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum922 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum920 (mem351 Elkies28.K28Z022.datum920 hm0) ⟨70337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum921 (mem351 Elkies28.K28Z022.datum921 hm1) ⟨70338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum922 (mem351 Elkies28.K28Z022.datum922 hm2) ⟨70339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145376

namespace Row145377
local instance : Fact (Nat.Prime 888959) := ⟨Elkies28.K28Z022.datum929.prime⟩
noncomputable def split : SplitData 888959 where
  t0 := Elkies28.K28Z022.datum929.translatedRoot
  t1 := Elkies28.K28Z022.datum930.translatedRoot
  t2 := Elkies28.K28Z022.datum931.translatedRoot
  exponent := Elkies28.K28Z022.datum929.exponent
  root0 := Elkies28.K28Z022.datum929.root
  root1 := Elkies28.K28Z022.datum930.root
  root2 := Elkies28.K28Z022.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70346, by decide⟩ ⟨70347, by decide⟩ ⟨70348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145377) = [(70346, 2), (70347, 2), (70348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum929 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum930 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum931 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum929 (mem351 Elkies28.K28Z022.datum929 hm0) ⟨70346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum930 (mem351 Elkies28.K28Z022.datum930 hm1) ⟨70347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum931 (mem351 Elkies28.K28Z022.datum931 hm2) ⟨70348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145377

namespace Row145378
local instance : Fact (Nat.Prime 888961) := ⟨Elkies28.K28Z022.datum932.prime⟩
noncomputable def split : SplitData 888961 where
  t0 := Elkies28.K28Z022.datum932.translatedRoot
  t1 := Elkies28.K28Z022.datum933.translatedRoot
  t2 := Elkies28.K28Z022.datum934.translatedRoot
  exponent := Elkies28.K28Z022.datum932.exponent
  root0 := Elkies28.K28Z022.datum932.root
  root1 := Elkies28.K28Z022.datum933.root
  root2 := Elkies28.K28Z022.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70349, by decide⟩ ⟨70350, by decide⟩ ⟨70351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145378) = [(70349, 2), (70350, 2), (70351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum932 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum933 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum934 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum932 (mem351 Elkies28.K28Z022.datum932 hm0) ⟨70349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum933 (mem351 Elkies28.K28Z022.datum933 hm1) ⟨70350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum934 (mem351 Elkies28.K28Z022.datum934 hm2) ⟨70351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145378

namespace Row145379
local instance : Fact (Nat.Prime 888967) := ⟨Elkies28.K28Z022.datum935.prime⟩
noncomputable def split : SplitData 888967 where
  t0 := Elkies28.K28Z022.datum935.translatedRoot
  t1 := Elkies28.K28Z022.datum936.translatedRoot
  t2 := Elkies28.K28Z022.datum937.translatedRoot
  exponent := Elkies28.K28Z022.datum935.exponent
  root0 := Elkies28.K28Z022.datum935.root
  root1 := Elkies28.K28Z022.datum936.root
  root2 := Elkies28.K28Z022.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70352, by decide⟩ ⟨70353, by decide⟩ ⟨70354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145379) = [(70352, 2), (70353, 2), (70354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum935 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum936 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum937 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum935 (mem351 Elkies28.K28Z022.datum935 hm0) ⟨70352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum936 (mem351 Elkies28.K28Z022.datum936 hm1) ⟨70353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum937 (mem351 Elkies28.K28Z022.datum937 hm2) ⟨70354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145379

namespace Row145380
local instance : Fact (Nat.Prime 888983) := ⟨Elkies28.K28Z022.datum938.prime⟩
noncomputable def split : SplitData 888983 where
  t0 := Elkies28.K28Z022.datum938.translatedRoot
  t1 := Elkies28.K28Z022.datum939.translatedRoot
  t2 := Elkies28.K28Z022.datum940.translatedRoot
  exponent := Elkies28.K28Z022.datum938.exponent
  root0 := Elkies28.K28Z022.datum938.root
  root1 := Elkies28.K28Z022.datum939.root
  root2 := Elkies28.K28Z022.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70355, by decide⟩ ⟨70356, by decide⟩ ⟨70357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145380) = [(70355, 2), (70356, 2), (70357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum938 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum939 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum940 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum938 (mem351 Elkies28.K28Z022.datum938 hm0) ⟨70355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum939 (mem351 Elkies28.K28Z022.datum939 hm1) ⟨70356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum940 (mem351 Elkies28.K28Z022.datum940 hm2) ⟨70357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145380

namespace Row145381
local instance : Fact (Nat.Prime 889001) := ⟨Elkies28.K28Z022.datum941.prime⟩
noncomputable def split : SplitData 889001 where
  t0 := Elkies28.K28Z022.datum941.translatedRoot
  t1 := Elkies28.K28Z022.datum942.translatedRoot
  t2 := Elkies28.K28Z022.datum943.translatedRoot
  exponent := Elkies28.K28Z022.datum941.exponent
  root0 := Elkies28.K28Z022.datum941.root
  root1 := Elkies28.K28Z022.datum942.root
  root2 := Elkies28.K28Z022.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70358, by decide⟩ ⟨70359, by decide⟩ ⟨70360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145381) = [(70358, 2), (70359, 2), (70360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum941 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum942 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum943 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum941 (mem351 Elkies28.K28Z022.datum941 hm0) ⟨70358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum942 (mem351 Elkies28.K28Z022.datum942 hm1) ⟨70359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum943 (mem351 Elkies28.K28Z022.datum943 hm2) ⟨70360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145381

namespace Row145382
local instance : Fact (Nat.Prime 889289) := ⟨Elkies28.K28Z022.datum956.prime⟩
noncomputable def split : SplitData 889289 where
  t0 := Elkies28.K28Z022.datum956.translatedRoot
  t1 := Elkies28.K28Z022.datum957.translatedRoot
  t2 := Elkies28.K28Z022.datum958.translatedRoot
  exponent := Elkies28.K28Z022.datum956.exponent
  root0 := Elkies28.K28Z022.datum956.root
  root1 := Elkies28.K28Z022.datum957.root
  root2 := Elkies28.K28Z022.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70373, by decide⟩ ⟨70374, by decide⟩ ⟨70375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145382) = [(70373, 2), (70374, 2), (70375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum956 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum957 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum958 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum956 (mem351 Elkies28.K28Z022.datum956 hm0) ⟨70373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum957 (mem351 Elkies28.K28Z022.datum957 hm1) ⟨70374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum958 (mem351 Elkies28.K28Z022.datum958 hm2) ⟨70375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145382

namespace Row145383
local instance : Fact (Nat.Prime 889309) := ⟨Elkies28.K28Z022.datum959.prime⟩
noncomputable def split : SplitData 889309 where
  t0 := Elkies28.K28Z022.datum959.translatedRoot
  t1 := Elkies28.K28Z022.datum960.translatedRoot
  t2 := Elkies28.K28Z022.datum961.translatedRoot
  exponent := Elkies28.K28Z022.datum959.exponent
  root0 := Elkies28.K28Z022.datum959.root
  root1 := Elkies28.K28Z022.datum960.root
  root2 := Elkies28.K28Z022.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70376, by decide⟩ ⟨70377, by decide⟩ ⟨70378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145383) = [(70376, 2), (70377, 2), (70378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum959 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum960 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum961 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum959 (mem351 Elkies28.K28Z022.datum959 hm0) ⟨70376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum960 (mem351 Elkies28.K28Z022.datum960 hm1) ⟨70377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum961 (mem351 Elkies28.K28Z022.datum961 hm2) ⟨70378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145383

namespace Row145384
local instance : Fact (Nat.Prime 889367) := ⟨Elkies28.K28Z022.datum967.prime⟩
noncomputable def split : SplitData 889367 where
  t0 := Elkies28.K28Z022.datum967.translatedRoot
  t1 := Elkies28.K28Z022.datum968.translatedRoot
  t2 := Elkies28.K28Z022.datum969.translatedRoot
  exponent := Elkies28.K28Z022.datum967.exponent
  root0 := Elkies28.K28Z022.datum967.root
  root1 := Elkies28.K28Z022.datum968.root
  root2 := Elkies28.K28Z022.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70384, by decide⟩ ⟨70385, by decide⟩ ⟨70386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145384) = [(70384, 2), (70385, 2), (70386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum967 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum968 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum969 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum967 (mem351 Elkies28.K28Z022.datum967 hm0) ⟨70384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum968 (mem351 Elkies28.K28Z022.datum968 hm1) ⟨70385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum969 (mem351 Elkies28.K28Z022.datum969 hm2) ⟨70386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145384

namespace Row145385
local instance : Fact (Nat.Prime 889579) := ⟨Elkies28.K28Z022.datum978.prime⟩
noncomputable def split : SplitData 889579 where
  t0 := Elkies28.K28Z022.datum978.translatedRoot
  t1 := Elkies28.K28Z022.datum979.translatedRoot
  t2 := Elkies28.K28Z022.datum980.translatedRoot
  exponent := Elkies28.K28Z022.datum978.exponent
  root0 := Elkies28.K28Z022.datum978.root
  root1 := Elkies28.K28Z022.datum979.root
  root2 := Elkies28.K28Z022.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70395, by decide⟩ ⟨70396, by decide⟩ ⟨70397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145385) = [(70395, 2), (70396, 2), (70397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum978 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum979 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum980 ∈ Elkies28.K28C351.rawData := by simp [Elkies28.K28C351.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum978 (mem351 Elkies28.K28Z022.datum978 hm0) ⟨70395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum979 (mem351 Elkies28.K28Z022.datum979 hm1) ⟨70396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum980 (mem351 Elkies28.K28Z022.datum980 hm2) ⟨70397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145385

namespace Row145386
local instance : Fact (Nat.Prime 889687) := ⟨Elkies28.K28Z022.datum987.prime⟩
noncomputable def split : SplitData 889687 where
  t0 := Elkies28.K28Z022.datum987.translatedRoot
  t1 := Elkies28.K28Z022.datum988.translatedRoot
  t2 := Elkies28.K28Z022.datum989.translatedRoot
  exponent := Elkies28.K28Z022.datum987.exponent
  root0 := Elkies28.K28Z022.datum987.root
  root1 := Elkies28.K28Z022.datum988.root
  root2 := Elkies28.K28Z022.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70404, by decide⟩ ⟨70405, by decide⟩ ⟨70406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145386) = [(70404, 2), (70405, 2), (70406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum987 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum988 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum989 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum987 (mem352 Elkies28.K28Z022.datum987 hm0) ⟨70404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum988 (mem352 Elkies28.K28Z022.datum988 hm1) ⟨70405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum989 (mem352 Elkies28.K28Z022.datum989 hm2) ⟨70406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145386

namespace Row145387
local instance : Fact (Nat.Prime 889747) := ⟨Elkies28.K28Z022.datum993.prime⟩
noncomputable def split : SplitData 889747 where
  t0 := Elkies28.K28Z022.datum993.translatedRoot
  t1 := Elkies28.K28Z022.datum994.translatedRoot
  t2 := Elkies28.K28Z022.datum995.translatedRoot
  exponent := Elkies28.K28Z022.datum993.exponent
  root0 := Elkies28.K28Z022.datum993.root
  root1 := Elkies28.K28Z022.datum994.root
  root2 := Elkies28.K28Z022.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70410, by decide⟩ ⟨70411, by decide⟩ ⟨70412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145387) = [(70410, 2), (70411, 2), (70412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum993 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum994 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum995 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum993 (mem352 Elkies28.K28Z022.datum993 hm0) ⟨70410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum994 (mem352 Elkies28.K28Z022.datum994 hm1) ⟨70411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum995 (mem352 Elkies28.K28Z022.datum995 hm2) ⟨70412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145387

namespace Row145388
local instance : Fact (Nat.Prime 889873) := ⟨Elkies28.K28Z022.datum997.prime⟩
noncomputable def split : SplitData 889873 where
  t0 := Elkies28.K28Z022.datum997.translatedRoot
  t1 := Elkies28.K28Z022.datum998.translatedRoot
  t2 := Elkies28.K28Z022.datum999.translatedRoot
  exponent := Elkies28.K28Z022.datum997.exponent
  root0 := Elkies28.K28Z022.datum997.root
  root1 := Elkies28.K28Z022.datum998.root
  root2 := Elkies28.K28Z022.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70414, by decide⟩ ⟨70415, by decide⟩ ⟨70416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145388) = [(70414, 2), (70415, 2), (70416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum997 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum998 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z022.datum999 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z022.datum997 (mem352 Elkies28.K28Z022.datum997 hm0) ⟨70414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum998 (mem352 Elkies28.K28Z022.datum998 hm1) ⟨70415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z022.datum999 (mem352 Elkies28.K28Z022.datum999 hm2) ⟨70416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145388

namespace Row145389
local instance : Fact (Nat.Prime 889877) := ⟨Elkies28.K28Z023.datum000.prime⟩
noncomputable def split : SplitData 889877 where
  t0 := Elkies28.K28Z023.datum000.translatedRoot
  t1 := Elkies28.K28Z023.datum001.translatedRoot
  t2 := Elkies28.K28Z023.datum002.translatedRoot
  exponent := Elkies28.K28Z023.datum000.exponent
  root0 := Elkies28.K28Z023.datum000.root
  root1 := Elkies28.K28Z023.datum001.root
  root2 := Elkies28.K28Z023.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70417, by decide⟩ ⟨70418, by decide⟩ ⟨70419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145389) = [(70417, 2), (70418, 2), (70419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum000 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum001 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum002 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum000 (mem352 Elkies28.K28Z023.datum000 hm0) ⟨70417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum001 (mem352 Elkies28.K28Z023.datum001 hm1) ⟨70418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum002 (mem352 Elkies28.K28Z023.datum002 hm2) ⟨70419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145389

namespace Row145390
local instance : Fact (Nat.Prime 889879) := ⟨Elkies28.K28Z023.datum003.prime⟩
noncomputable def split : SplitData 889879 where
  t0 := Elkies28.K28Z023.datum003.translatedRoot
  t1 := Elkies28.K28Z023.datum004.translatedRoot
  t2 := Elkies28.K28Z023.datum005.translatedRoot
  exponent := Elkies28.K28Z023.datum003.exponent
  root0 := Elkies28.K28Z023.datum003.root
  root1 := Elkies28.K28Z023.datum004.root
  root2 := Elkies28.K28Z023.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70420, by decide⟩ ⟨70421, by decide⟩ ⟨70422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145390) = [(70420, 2), (70421, 2), (70422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum003 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum004 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum005 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum003 (mem352 Elkies28.K28Z023.datum003 hm0) ⟨70420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum004 (mem352 Elkies28.K28Z023.datum004 hm1) ⟨70421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum005 (mem352 Elkies28.K28Z023.datum005 hm2) ⟨70422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145390

namespace Row145391
local instance : Fact (Nat.Prime 889891) := ⟨Elkies28.K28Z023.datum006.prime⟩
noncomputable def split : SplitData 889891 where
  t0 := Elkies28.K28Z023.datum006.translatedRoot
  t1 := Elkies28.K28Z023.datum007.translatedRoot
  t2 := Elkies28.K28Z023.datum008.translatedRoot
  exponent := Elkies28.K28Z023.datum006.exponent
  root0 := Elkies28.K28Z023.datum006.root
  root1 := Elkies28.K28Z023.datum007.root
  root2 := Elkies28.K28Z023.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70423, by decide⟩ ⟨70424, by decide⟩ ⟨70425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145391) = [(70423, 2), (70424, 2), (70425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum006 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum007 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum008 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum006 (mem352 Elkies28.K28Z023.datum006 hm0) ⟨70423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum007 (mem352 Elkies28.K28Z023.datum007 hm1) ⟨70424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum008 (mem352 Elkies28.K28Z023.datum008 hm2) ⟨70425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145391

namespace Row145392
local instance : Fact (Nat.Prime 889901) := ⟨Elkies28.K28Z023.datum009.prime⟩
noncomputable def split : SplitData 889901 where
  t0 := Elkies28.K28Z023.datum009.translatedRoot
  t1 := Elkies28.K28Z023.datum010.translatedRoot
  t2 := Elkies28.K28Z023.datum011.translatedRoot
  exponent := Elkies28.K28Z023.datum009.exponent
  root0 := Elkies28.K28Z023.datum009.root
  root1 := Elkies28.K28Z023.datum010.root
  root2 := Elkies28.K28Z023.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70426, by decide⟩ ⟨70427, by decide⟩ ⟨70428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145392) = [(70426, 2), (70427, 2), (70428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum009 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum010 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum011 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum009 (mem352 Elkies28.K28Z023.datum009 hm0) ⟨70426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum010 (mem352 Elkies28.K28Z023.datum010 hm1) ⟨70427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum011 (mem352 Elkies28.K28Z023.datum011 hm2) ⟨70428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145392

namespace Row145393
local instance : Fact (Nat.Prime 889921) := ⟨Elkies28.K28Z023.datum013.prime⟩
noncomputable def split : SplitData 889921 where
  t0 := Elkies28.K28Z023.datum013.translatedRoot
  t1 := Elkies28.K28Z023.datum014.translatedRoot
  t2 := Elkies28.K28Z023.datum015.translatedRoot
  exponent := Elkies28.K28Z023.datum013.exponent
  root0 := Elkies28.K28Z023.datum013.root
  root1 := Elkies28.K28Z023.datum014.root
  root2 := Elkies28.K28Z023.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70430, by decide⟩ ⟨70431, by decide⟩ ⟨70432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145393) = [(70430, 2), (70431, 2), (70432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum013 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum014 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum015 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum013 (mem352 Elkies28.K28Z023.datum013 hm0) ⟨70430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum014 (mem352 Elkies28.K28Z023.datum014 hm1) ⟨70431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum015 (mem352 Elkies28.K28Z023.datum015 hm2) ⟨70432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145393

namespace Row145394
local instance : Fact (Nat.Prime 890063) := ⟨Elkies28.K28Z023.datum023.prime⟩
noncomputable def split : SplitData 890063 where
  t0 := Elkies28.K28Z023.datum023.translatedRoot
  t1 := Elkies28.K28Z023.datum024.translatedRoot
  t2 := Elkies28.K28Z023.datum025.translatedRoot
  exponent := Elkies28.K28Z023.datum023.exponent
  root0 := Elkies28.K28Z023.datum023.root
  root1 := Elkies28.K28Z023.datum024.root
  root2 := Elkies28.K28Z023.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70440, by decide⟩ ⟨70441, by decide⟩ ⟨70442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145394) = [(70440, 2), (70441, 2), (70442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum023 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum024 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum025 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum023 (mem352 Elkies28.K28Z023.datum023 hm0) ⟨70440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum024 (mem352 Elkies28.K28Z023.datum024 hm1) ⟨70441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum025 (mem352 Elkies28.K28Z023.datum025 hm2) ⟨70442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145394

namespace Row145395
local instance : Fact (Nat.Prime 890107) := ⟨Elkies28.K28Z023.datum026.prime⟩
noncomputable def split : SplitData 890107 where
  t0 := Elkies28.K28Z023.datum026.translatedRoot
  t1 := Elkies28.K28Z023.datum027.translatedRoot
  t2 := Elkies28.K28Z023.datum028.translatedRoot
  exponent := Elkies28.K28Z023.datum026.exponent
  root0 := Elkies28.K28Z023.datum026.root
  root1 := Elkies28.K28Z023.datum027.root
  root2 := Elkies28.K28Z023.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70443, by decide⟩ ⟨70444, by decide⟩ ⟨70445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145395) = [(70443, 2), (70444, 2), (70445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum026 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum027 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum028 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum026 (mem352 Elkies28.K28Z023.datum026 hm0) ⟨70443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum027 (mem352 Elkies28.K28Z023.datum027 hm1) ⟨70444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum028 (mem352 Elkies28.K28Z023.datum028 hm2) ⟨70445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145395

namespace Row145396
local instance : Fact (Nat.Prime 890287) := ⟨Elkies28.K28Z023.datum035.prime⟩
noncomputable def split : SplitData 890287 where
  t0 := Elkies28.K28Z023.datum035.translatedRoot
  t1 := Elkies28.K28Z023.datum036.translatedRoot
  t2 := Elkies28.K28Z023.datum037.translatedRoot
  exponent := Elkies28.K28Z023.datum035.exponent
  root0 := Elkies28.K28Z023.datum035.root
  root1 := Elkies28.K28Z023.datum036.root
  root2 := Elkies28.K28Z023.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70452, by decide⟩ ⟨70453, by decide⟩ ⟨70454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145396) = [(70452, 2), (70453, 2), (70454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum035 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum036 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum037 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum035 (mem352 Elkies28.K28Z023.datum035 hm0) ⟨70452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum036 (mem352 Elkies28.K28Z023.datum036 hm1) ⟨70453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum037 (mem352 Elkies28.K28Z023.datum037 hm2) ⟨70454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145396

namespace Row145397
local instance : Fact (Nat.Prime 890371) := ⟨Elkies28.K28Z023.datum041.prime⟩
noncomputable def split : SplitData 890371 where
  t0 := Elkies28.K28Z023.datum041.translatedRoot
  t1 := Elkies28.K28Z023.datum042.translatedRoot
  t2 := Elkies28.K28Z023.datum043.translatedRoot
  exponent := Elkies28.K28Z023.datum041.exponent
  root0 := Elkies28.K28Z023.datum041.root
  root1 := Elkies28.K28Z023.datum042.root
  root2 := Elkies28.K28Z023.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70458, by decide⟩ ⟨70459, by decide⟩ ⟨70460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145397) = [(70458, 2), (70459, 2), (70460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum041 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum042 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum043 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum041 (mem352 Elkies28.K28Z023.datum041 hm0) ⟨70458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum042 (mem352 Elkies28.K28Z023.datum042 hm1) ⟨70459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum043 (mem352 Elkies28.K28Z023.datum043 hm2) ⟨70460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145397

namespace Row145398
local instance : Fact (Nat.Prime 890419) := ⟨Elkies28.K28Z023.datum044.prime⟩
noncomputable def split : SplitData 890419 where
  t0 := Elkies28.K28Z023.datum044.translatedRoot
  t1 := Elkies28.K28Z023.datum045.translatedRoot
  t2 := Elkies28.K28Z023.datum046.translatedRoot
  exponent := Elkies28.K28Z023.datum044.exponent
  root0 := Elkies28.K28Z023.datum044.root
  root1 := Elkies28.K28Z023.datum045.root
  root2 := Elkies28.K28Z023.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70461, by decide⟩ ⟨70462, by decide⟩ ⟨70463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145398) = [(70461, 2), (70462, 2), (70463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum044 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum045 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum046 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum044 (mem352 Elkies28.K28Z023.datum044 hm0) ⟨70461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum045 (mem352 Elkies28.K28Z023.datum045 hm1) ⟨70462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum046 (mem352 Elkies28.K28Z023.datum046 hm2) ⟨70463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145398

namespace Row145399
local instance : Fact (Nat.Prime 890437) := ⟨Elkies28.K28Z023.datum048.prime⟩
noncomputable def split : SplitData 890437 where
  t0 := Elkies28.K28Z023.datum048.translatedRoot
  t1 := Elkies28.K28Z023.datum049.translatedRoot
  t2 := Elkies28.K28Z023.datum050.translatedRoot
  exponent := Elkies28.K28Z023.datum048.exponent
  root0 := Elkies28.K28Z023.datum048.root
  root1 := Elkies28.K28Z023.datum049.root
  root2 := Elkies28.K28Z023.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70465, by decide⟩ ⟨70466, by decide⟩ ⟨70467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145399) = [(70465, 2), (70466, 2), (70467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum048 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum049 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum050 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum048 (mem352 Elkies28.K28Z023.datum048 hm0) ⟨70465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum049 (mem352 Elkies28.K28Z023.datum049 hm1) ⟨70466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum050 (mem352 Elkies28.K28Z023.datum050 hm2) ⟨70467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145399

namespace Row145400
local instance : Fact (Nat.Prime 890671) := ⟨Elkies28.K28Z023.datum058.prime⟩
noncomputable def split : SplitData 890671 where
  t0 := Elkies28.K28Z023.datum058.translatedRoot
  t1 := Elkies28.K28Z023.datum059.translatedRoot
  t2 := Elkies28.K28Z023.datum060.translatedRoot
  exponent := Elkies28.K28Z023.datum058.exponent
  root0 := Elkies28.K28Z023.datum058.root
  root1 := Elkies28.K28Z023.datum059.root
  root2 := Elkies28.K28Z023.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70475, by decide⟩ ⟨70476, by decide⟩ ⟨70477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145400) = [(70475, 2), (70476, 2), (70477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum058 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum059 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum060 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum058 (mem352 Elkies28.K28Z023.datum058 hm0) ⟨70475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum059 (mem352 Elkies28.K28Z023.datum059 hm1) ⟨70476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum060 (mem352 Elkies28.K28Z023.datum060 hm2) ⟨70477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145400

namespace Row145401
local instance : Fact (Nat.Prime 890711) := ⟨Elkies28.K28Z023.datum062.prime⟩
noncomputable def split : SplitData 890711 where
  t0 := Elkies28.K28Z023.datum062.translatedRoot
  t1 := Elkies28.K28Z023.datum063.translatedRoot
  t2 := Elkies28.K28Z023.datum064.translatedRoot
  exponent := Elkies28.K28Z023.datum062.exponent
  root0 := Elkies28.K28Z023.datum062.root
  root1 := Elkies28.K28Z023.datum063.root
  root2 := Elkies28.K28Z023.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70479, by decide⟩ ⟨70480, by decide⟩ ⟨70481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145401) = [(70479, 2), (70480, 2), (70481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum062 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum063 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum064 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum062 (mem352 Elkies28.K28Z023.datum062 hm0) ⟨70479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum063 (mem352 Elkies28.K28Z023.datum063 hm1) ⟨70480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum064 (mem352 Elkies28.K28Z023.datum064 hm2) ⟨70481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145401

namespace Row145402
local instance : Fact (Nat.Prime 890761) := ⟨Elkies28.K28Z023.datum066.prime⟩
noncomputable def split : SplitData 890761 where
  t0 := Elkies28.K28Z023.datum066.translatedRoot
  t1 := Elkies28.K28Z023.datum067.translatedRoot
  t2 := Elkies28.K28Z023.datum068.translatedRoot
  exponent := Elkies28.K28Z023.datum066.exponent
  root0 := Elkies28.K28Z023.datum066.root
  root1 := Elkies28.K28Z023.datum067.root
  root2 := Elkies28.K28Z023.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70483, by decide⟩ ⟨70484, by decide⟩ ⟨70485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145402) = [(70483, 2), (70484, 2), (70485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum066 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum067 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum068 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum066 (mem352 Elkies28.K28Z023.datum066 hm0) ⟨70483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum067 (mem352 Elkies28.K28Z023.datum067 hm1) ⟨70484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum068 (mem352 Elkies28.K28Z023.datum068 hm2) ⟨70485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145402

namespace Row145403
local instance : Fact (Nat.Prime 890833) := ⟨Elkies28.K28Z023.datum071.prime⟩
noncomputable def split : SplitData 890833 where
  t0 := Elkies28.K28Z023.datum071.translatedRoot
  t1 := Elkies28.K28Z023.datum072.translatedRoot
  t2 := Elkies28.K28Z023.datum073.translatedRoot
  exponent := Elkies28.K28Z023.datum071.exponent
  root0 := Elkies28.K28Z023.datum071.root
  root1 := Elkies28.K28Z023.datum072.root
  root2 := Elkies28.K28Z023.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70488, by decide⟩ ⟨70489, by decide⟩ ⟨70490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145403) = [(70488, 2), (70489, 2), (70490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum071 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum072 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum073 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum071 (mem352 Elkies28.K28Z023.datum071 hm0) ⟨70488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum072 (mem352 Elkies28.K28Z023.datum072 hm1) ⟨70489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum073 (mem352 Elkies28.K28Z023.datum073 hm2) ⟨70490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145403

namespace Row145404
local instance : Fact (Nat.Prime 890969) := ⟨Elkies28.K28Z023.datum079.prime⟩
noncomputable def split : SplitData 890969 where
  t0 := Elkies28.K28Z023.datum079.translatedRoot
  t1 := Elkies28.K28Z023.datum080.translatedRoot
  t2 := Elkies28.K28Z023.datum081.translatedRoot
  exponent := Elkies28.K28Z023.datum079.exponent
  root0 := Elkies28.K28Z023.datum079.root
  root1 := Elkies28.K28Z023.datum080.root
  root2 := Elkies28.K28Z023.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70496, by decide⟩ ⟨70497, by decide⟩ ⟨70498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145404) = [(70496, 2), (70497, 2), (70498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum079 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum080 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum081 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum079 (mem352 Elkies28.K28Z023.datum079 hm0) ⟨70496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum080 (mem352 Elkies28.K28Z023.datum080 hm1) ⟨70497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum081 (mem352 Elkies28.K28Z023.datum081 hm2) ⟨70498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145404

namespace Row145405
local instance : Fact (Nat.Prime 890999) := ⟨Elkies28.K28Z023.datum082.prime⟩
noncomputable def split : SplitData 890999 where
  t0 := Elkies28.K28Z023.datum082.translatedRoot
  t1 := Elkies28.K28Z023.datum083.translatedRoot
  t2 := Elkies28.K28Z023.datum084.translatedRoot
  exponent := Elkies28.K28Z023.datum082.exponent
  root0 := Elkies28.K28Z023.datum082.root
  root1 := Elkies28.K28Z023.datum083.root
  root2 := Elkies28.K28Z023.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70499, by decide⟩ ⟨70500, by decide⟩ ⟨70501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145405) = [(70499, 2), (70500, 2), (70501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum082 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum083 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum084 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum082 (mem352 Elkies28.K28Z023.datum082 hm0) ⟨70499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum083 (mem352 Elkies28.K28Z023.datum083 hm1) ⟨70500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum084 (mem352 Elkies28.K28Z023.datum084 hm2) ⟨70501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145405

namespace Row145406
local instance : Fact (Nat.Prime 891001) := ⟨Elkies28.K28Z023.datum085.prime⟩
noncomputable def split : SplitData 891001 where
  t0 := Elkies28.K28Z023.datum085.translatedRoot
  t1 := Elkies28.K28Z023.datum086.translatedRoot
  t2 := Elkies28.K28Z023.datum087.translatedRoot
  exponent := Elkies28.K28Z023.datum085.exponent
  root0 := Elkies28.K28Z023.datum085.root
  root1 := Elkies28.K28Z023.datum086.root
  root2 := Elkies28.K28Z023.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70502, by decide⟩ ⟨70503, by decide⟩ ⟨70504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145406) = [(70502, 2), (70503, 2), (70504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum085 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum086 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum087 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum085 (mem352 Elkies28.K28Z023.datum085 hm0) ⟨70502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum086 (mem352 Elkies28.K28Z023.datum086 hm1) ⟨70503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum087 (mem352 Elkies28.K28Z023.datum087 hm2) ⟨70504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145406

namespace Row145407
local instance : Fact (Nat.Prime 891161) := ⟨Elkies28.K28Z023.datum094.prime⟩
noncomputable def split : SplitData 891161 where
  t0 := Elkies28.K28Z023.datum094.translatedRoot
  t1 := Elkies28.K28Z023.datum095.translatedRoot
  t2 := Elkies28.K28Z023.datum096.translatedRoot
  exponent := Elkies28.K28Z023.datum094.exponent
  root0 := Elkies28.K28Z023.datum094.root
  root1 := Elkies28.K28Z023.datum095.root
  root2 := Elkies28.K28Z023.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70511, by decide⟩ ⟨70512, by decide⟩ ⟨70513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145407) = [(70511, 2), (70512, 2), (70513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum094 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum095 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum096 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum094 (mem352 Elkies28.K28Z023.datum094 hm0) ⟨70511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum095 (mem352 Elkies28.K28Z023.datum095 hm1) ⟨70512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum096 (mem352 Elkies28.K28Z023.datum096 hm2) ⟨70513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145407

namespace Row145408
local instance : Fact (Nat.Prime 891349) := ⟨Elkies28.K28Z023.datum105.prime⟩
noncomputable def split : SplitData 891349 where
  t0 := Elkies28.K28Z023.datum105.translatedRoot
  t1 := Elkies28.K28Z023.datum106.translatedRoot
  t2 := Elkies28.K28Z023.datum107.translatedRoot
  exponent := Elkies28.K28Z023.datum105.exponent
  root0 := Elkies28.K28Z023.datum105.root
  root1 := Elkies28.K28Z023.datum106.root
  root2 := Elkies28.K28Z023.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70522, by decide⟩ ⟨70523, by decide⟩ ⟨70524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145408) = [(70522, 2), (70523, 2), (70524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum105 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum106 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum107 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum105 (mem352 Elkies28.K28Z023.datum105 hm0) ⟨70522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum106 (mem352 Elkies28.K28Z023.datum106 hm1) ⟨70523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum107 (mem352 Elkies28.K28Z023.datum107 hm2) ⟨70524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145408

namespace Row145409
local instance : Fact (Nat.Prime 891389) := ⟨Elkies28.K28Z023.datum108.prime⟩
noncomputable def split : SplitData 891389 where
  t0 := Elkies28.K28Z023.datum108.translatedRoot
  t1 := Elkies28.K28Z023.datum109.translatedRoot
  t2 := Elkies28.K28Z023.datum110.translatedRoot
  exponent := Elkies28.K28Z023.datum108.exponent
  root0 := Elkies28.K28Z023.datum108.root
  root1 := Elkies28.K28Z023.datum109.root
  root2 := Elkies28.K28Z023.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70525, by decide⟩ ⟨70526, by decide⟩ ⟨70527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145409) = [(70525, 2), (70526, 2), (70527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum108 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum109 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum110 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum108 (mem352 Elkies28.K28Z023.datum108 hm0) ⟨70525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum109 (mem352 Elkies28.K28Z023.datum109 hm1) ⟨70526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum110 (mem352 Elkies28.K28Z023.datum110 hm2) ⟨70527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145409

namespace Row145410
local instance : Fact (Nat.Prime 891391) := ⟨Elkies28.K28Z023.datum111.prime⟩
noncomputable def split : SplitData 891391 where
  t0 := Elkies28.K28Z023.datum111.translatedRoot
  t1 := Elkies28.K28Z023.datum112.translatedRoot
  t2 := Elkies28.K28Z023.datum113.translatedRoot
  exponent := Elkies28.K28Z023.datum111.exponent
  root0 := Elkies28.K28Z023.datum111.root
  root1 := Elkies28.K28Z023.datum112.root
  root2 := Elkies28.K28Z023.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70528, by decide⟩ ⟨70529, by decide⟩ ⟨70530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145410) = [(70528, 2), (70529, 2), (70530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum111 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum112 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum113 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum111 (mem352 Elkies28.K28Z023.datum111 hm0) ⟨70528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum112 (mem352 Elkies28.K28Z023.datum112 hm1) ⟨70529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum113 (mem352 Elkies28.K28Z023.datum113 hm2) ⟨70530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145410

namespace Row145411
local instance : Fact (Nat.Prime 891421) := ⟨Elkies28.K28Z023.datum114.prime⟩
noncomputable def split : SplitData 891421 where
  t0 := Elkies28.K28Z023.datum114.translatedRoot
  t1 := Elkies28.K28Z023.datum115.translatedRoot
  t2 := Elkies28.K28Z023.datum116.translatedRoot
  exponent := Elkies28.K28Z023.datum114.exponent
  root0 := Elkies28.K28Z023.datum114.root
  root1 := Elkies28.K28Z023.datum115.root
  root2 := Elkies28.K28Z023.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70531, by decide⟩ ⟨70532, by decide⟩ ⟨70533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145411) = [(70531, 2), (70532, 2), (70533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum114 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum115 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum116 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum114 (mem352 Elkies28.K28Z023.datum114 hm0) ⟨70531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum115 (mem352 Elkies28.K28Z023.datum115 hm1) ⟨70532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum116 (mem352 Elkies28.K28Z023.datum116 hm2) ⟨70533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145411

namespace Row145412
local instance : Fact (Nat.Prime 891521) := ⟨Elkies28.K28Z023.datum121.prime⟩
noncomputable def split : SplitData 891521 where
  t0 := Elkies28.K28Z023.datum121.translatedRoot
  t1 := Elkies28.K28Z023.datum122.translatedRoot
  t2 := Elkies28.K28Z023.datum123.translatedRoot
  exponent := Elkies28.K28Z023.datum121.exponent
  root0 := Elkies28.K28Z023.datum121.root
  root1 := Elkies28.K28Z023.datum122.root
  root2 := Elkies28.K28Z023.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70538, by decide⟩ ⟨70539, by decide⟩ ⟨70540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145412) = [(70538, 2), (70539, 2), (70540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum121 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum122 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum123 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum121 (mem352 Elkies28.K28Z023.datum121 hm0) ⟨70538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum122 (mem352 Elkies28.K28Z023.datum122 hm1) ⟨70539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum123 (mem352 Elkies28.K28Z023.datum123 hm2) ⟨70540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145412

namespace Row145413
local instance : Fact (Nat.Prime 891577) := ⟨Elkies28.K28Z023.datum129.prime⟩
noncomputable def split : SplitData 891577 where
  t0 := Elkies28.K28Z023.datum129.translatedRoot
  t1 := Elkies28.K28Z023.datum130.translatedRoot
  t2 := Elkies28.K28Z023.datum131.translatedRoot
  exponent := Elkies28.K28Z023.datum129.exponent
  root0 := Elkies28.K28Z023.datum129.root
  root1 := Elkies28.K28Z023.datum130.root
  root2 := Elkies28.K28Z023.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70546, by decide⟩ ⟨70547, by decide⟩ ⟨70548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145413) = [(70546, 2), (70547, 2), (70548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum129 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum130 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum131 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum129 (mem352 Elkies28.K28Z023.datum129 hm0) ⟨70546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum130 (mem352 Elkies28.K28Z023.datum130 hm1) ⟨70547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum131 (mem352 Elkies28.K28Z023.datum131 hm2) ⟨70548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145413

namespace Row145414
local instance : Fact (Nat.Prime 891587) := ⟨Elkies28.K28Z023.datum132.prime⟩
noncomputable def split : SplitData 891587 where
  t0 := Elkies28.K28Z023.datum132.translatedRoot
  t1 := Elkies28.K28Z023.datum133.translatedRoot
  t2 := Elkies28.K28Z023.datum134.translatedRoot
  exponent := Elkies28.K28Z023.datum132.exponent
  root0 := Elkies28.K28Z023.datum132.root
  root1 := Elkies28.K28Z023.datum133.root
  root2 := Elkies28.K28Z023.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70549, by decide⟩ ⟨70550, by decide⟩ ⟨70551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145414) = [(70549, 2), (70550, 2), (70551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum132 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum133 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum134 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum132 (mem352 Elkies28.K28Z023.datum132 hm0) ⟨70549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum133 (mem352 Elkies28.K28Z023.datum133 hm1) ⟨70550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum134 (mem352 Elkies28.K28Z023.datum134 hm2) ⟨70551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145414

namespace Row145415
local instance : Fact (Nat.Prime 891593) := ⟨Elkies28.K28Z023.datum135.prime⟩
noncomputable def split : SplitData 891593 where
  t0 := Elkies28.K28Z023.datum135.translatedRoot
  t1 := Elkies28.K28Z023.datum136.translatedRoot
  t2 := Elkies28.K28Z023.datum137.translatedRoot
  exponent := Elkies28.K28Z023.datum135.exponent
  root0 := Elkies28.K28Z023.datum135.root
  root1 := Elkies28.K28Z023.datum136.root
  root2 := Elkies28.K28Z023.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70552, by decide⟩ ⟨70553, by decide⟩ ⟨70554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145415) = [(70552, 2), (70553, 2), (70554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum135 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum136 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum137 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum135 (mem352 Elkies28.K28Z023.datum135 hm0) ⟨70552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum136 (mem352 Elkies28.K28Z023.datum136 hm1) ⟨70553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum137 (mem352 Elkies28.K28Z023.datum137 hm2) ⟨70554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145415

namespace Row145416
local instance : Fact (Nat.Prime 891677) := ⟨Elkies28.K28Z023.datum140.prime⟩
noncomputable def split : SplitData 891677 where
  t0 := Elkies28.K28Z023.datum140.translatedRoot
  t1 := Elkies28.K28Z023.datum141.translatedRoot
  t2 := Elkies28.K28Z023.datum142.translatedRoot
  exponent := Elkies28.K28Z023.datum140.exponent
  root0 := Elkies28.K28Z023.datum140.root
  root1 := Elkies28.K28Z023.datum141.root
  root2 := Elkies28.K28Z023.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70557, by decide⟩ ⟨70558, by decide⟩ ⟨70559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145416) = [(70557, 2), (70558, 2), (70559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum140 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum141 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum142 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum140 (mem352 Elkies28.K28Z023.datum140 hm0) ⟨70557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum141 (mem352 Elkies28.K28Z023.datum141 hm1) ⟨70558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum142 (mem352 Elkies28.K28Z023.datum142 hm2) ⟨70559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145416

namespace Row145417
local instance : Fact (Nat.Prime 891707) := ⟨Elkies28.K28Z023.datum143.prime⟩
noncomputable def split : SplitData 891707 where
  t0 := Elkies28.K28Z023.datum143.translatedRoot
  t1 := Elkies28.K28Z023.datum144.translatedRoot
  t2 := Elkies28.K28Z023.datum145.translatedRoot
  exponent := Elkies28.K28Z023.datum143.exponent
  root0 := Elkies28.K28Z023.datum143.root
  root1 := Elkies28.K28Z023.datum144.root
  root2 := Elkies28.K28Z023.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70560, by decide⟩ ⟨70561, by decide⟩ ⟨70562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145417) = [(70560, 2), (70561, 2), (70562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum143 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum145 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum143 (mem352 Elkies28.K28Z023.datum143 hm0) ⟨70560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum144 (mem352 Elkies28.K28Z023.datum144 hm1) ⟨70561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum145 (mem352 Elkies28.K28Z023.datum145 hm2) ⟨70562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145417

namespace Row145418
local instance : Fact (Nat.Prime 891809) := ⟨Elkies28.K28Z023.datum150.prime⟩
noncomputable def split : SplitData 891809 where
  t0 := Elkies28.K28Z023.datum150.translatedRoot
  t1 := Elkies28.K28Z023.datum151.translatedRoot
  t2 := Elkies28.K28Z023.datum152.translatedRoot
  exponent := Elkies28.K28Z023.datum150.exponent
  root0 := Elkies28.K28Z023.datum150.root
  root1 := Elkies28.K28Z023.datum151.root
  root2 := Elkies28.K28Z023.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70567, by decide⟩ ⟨70568, by decide⟩ ⟨70569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145418) = [(70567, 2), (70568, 2), (70569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum150 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum151 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum152 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum150 (mem352 Elkies28.K28Z023.datum150 hm0) ⟨70567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum151 (mem352 Elkies28.K28Z023.datum151 hm1) ⟨70568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum152 (mem352 Elkies28.K28Z023.datum152 hm2) ⟨70569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145418

namespace Row145419
local instance : Fact (Nat.Prime 891893) := ⟨Elkies28.K28Z023.datum159.prime⟩
noncomputable def split : SplitData 891893 where
  t0 := Elkies28.K28Z023.datum159.translatedRoot
  t1 := Elkies28.K28Z023.datum160.translatedRoot
  t2 := Elkies28.K28Z023.datum161.translatedRoot
  exponent := Elkies28.K28Z023.datum159.exponent
  root0 := Elkies28.K28Z023.datum159.root
  root1 := Elkies28.K28Z023.datum160.root
  root2 := Elkies28.K28Z023.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70576, by decide⟩ ⟨70577, by decide⟩ ⟨70578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145419) = [(70576, 2), (70577, 2), (70578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum159 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum160 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum161 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum159 (mem352 Elkies28.K28Z023.datum159 hm0) ⟨70576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum160 (mem352 Elkies28.K28Z023.datum160 hm1) ⟨70577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum161 (mem352 Elkies28.K28Z023.datum161 hm2) ⟨70578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145419

namespace Row145420
local instance : Fact (Nat.Prime 891991) := ⟨Elkies28.K28Z023.datum166.prime⟩
noncomputable def split : SplitData 891991 where
  t0 := Elkies28.K28Z023.datum166.translatedRoot
  t1 := Elkies28.K28Z023.datum167.translatedRoot
  t2 := Elkies28.K28Z023.datum168.translatedRoot
  exponent := Elkies28.K28Z023.datum166.exponent
  root0 := Elkies28.K28Z023.datum166.root
  root1 := Elkies28.K28Z023.datum167.root
  root2 := Elkies28.K28Z023.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70583, by decide⟩ ⟨70584, by decide⟩ ⟨70585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145420) = [(70583, 2), (70584, 2), (70585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum166 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum167 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum168 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum166 (mem352 Elkies28.K28Z023.datum166 hm0) ⟨70583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum167 (mem352 Elkies28.K28Z023.datum167 hm1) ⟨70584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum168 (mem352 Elkies28.K28Z023.datum168 hm2) ⟨70585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145420

namespace Row145421
local instance : Fact (Nat.Prime 892093) := ⟨Elkies28.K28Z023.datum176.prime⟩
noncomputable def split : SplitData 892093 where
  t0 := Elkies28.K28Z023.datum176.translatedRoot
  t1 := Elkies28.K28Z023.datum177.translatedRoot
  t2 := Elkies28.K28Z023.datum178.translatedRoot
  exponent := Elkies28.K28Z023.datum176.exponent
  root0 := Elkies28.K28Z023.datum176.root
  root1 := Elkies28.K28Z023.datum177.root
  root2 := Elkies28.K28Z023.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70593, by decide⟩ ⟨70594, by decide⟩ ⟨70595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145421) = [(70593, 2), (70594, 2), (70595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum176 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum177 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum178 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum176 (mem352 Elkies28.K28Z023.datum176 hm0) ⟨70593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum177 (mem352 Elkies28.K28Z023.datum177 hm1) ⟨70594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum178 (mem352 Elkies28.K28Z023.datum178 hm2) ⟨70595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145421

namespace Row145422
local instance : Fact (Nat.Prime 892141) := ⟨Elkies28.K28Z023.datum180.prime⟩
noncomputable def split : SplitData 892141 where
  t0 := Elkies28.K28Z023.datum180.translatedRoot
  t1 := Elkies28.K28Z023.datum181.translatedRoot
  t2 := Elkies28.K28Z023.datum182.translatedRoot
  exponent := Elkies28.K28Z023.datum180.exponent
  root0 := Elkies28.K28Z023.datum180.root
  root1 := Elkies28.K28Z023.datum181.root
  root2 := Elkies28.K28Z023.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70597, by decide⟩ ⟨70598, by decide⟩ ⟨70599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145422) = [(70597, 2), (70598, 2), (70599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum180 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum181 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum182 ∈ Elkies28.K28C352.rawData := by simp [Elkies28.K28C352.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum180 (mem352 Elkies28.K28Z023.datum180 hm0) ⟨70597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum181 (mem352 Elkies28.K28Z023.datum181 hm1) ⟨70598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum182 (mem352 Elkies28.K28Z023.datum182 hm2) ⟨70599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145422

namespace Row145423
local instance : Fact (Nat.Prime 892237) := ⟨Elkies28.K28Z023.datum188.prime⟩
noncomputable def split : SplitData 892237 where
  t0 := Elkies28.K28Z023.datum188.translatedRoot
  t1 := Elkies28.K28Z023.datum189.translatedRoot
  t2 := Elkies28.K28Z023.datum190.translatedRoot
  exponent := Elkies28.K28Z023.datum188.exponent
  root0 := Elkies28.K28Z023.datum188.root
  root1 := Elkies28.K28Z023.datum189.root
  root2 := Elkies28.K28Z023.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70605, by decide⟩ ⟨70606, by decide⟩ ⟨70607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145423) = [(70605, 2), (70606, 2), (70607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum188 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum189 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum190 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum188 (mem353 Elkies28.K28Z023.datum188 hm0) ⟨70605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum189 (mem353 Elkies28.K28Z023.datum189 hm1) ⟨70606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum190 (mem353 Elkies28.K28Z023.datum190 hm2) ⟨70607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145423

namespace Row145424
local instance : Fact (Nat.Prime 892291) := ⟨Elkies28.K28Z023.datum195.prime⟩
noncomputable def split : SplitData 892291 where
  t0 := Elkies28.K28Z023.datum195.translatedRoot
  t1 := Elkies28.K28Z023.datum196.translatedRoot
  t2 := Elkies28.K28Z023.datum197.translatedRoot
  exponent := Elkies28.K28Z023.datum195.exponent
  root0 := Elkies28.K28Z023.datum195.root
  root1 := Elkies28.K28Z023.datum196.root
  root2 := Elkies28.K28Z023.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70612, by decide⟩ ⟨70613, by decide⟩ ⟨70614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145424) = [(70612, 2), (70613, 2), (70614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum195 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum196 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum197 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum195 (mem353 Elkies28.K28Z023.datum195 hm0) ⟨70612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum196 (mem353 Elkies28.K28Z023.datum196 hm1) ⟨70613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum197 (mem353 Elkies28.K28Z023.datum197 hm2) ⟨70614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145424

namespace Row145425
local instance : Fact (Nat.Prime 892643) := ⟨Elkies28.K28Z023.datum210.prime⟩
noncomputable def split : SplitData 892643 where
  t0 := Elkies28.K28Z023.datum210.translatedRoot
  t1 := Elkies28.K28Z023.datum211.translatedRoot
  t2 := Elkies28.K28Z023.datum212.translatedRoot
  exponent := Elkies28.K28Z023.datum210.exponent
  root0 := Elkies28.K28Z023.datum210.root
  root1 := Elkies28.K28Z023.datum211.root
  root2 := Elkies28.K28Z023.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70627, by decide⟩ ⟨70628, by decide⟩ ⟨70629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145425) = [(70627, 2), (70628, 2), (70629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum210 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum211 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum212 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum210 (mem353 Elkies28.K28Z023.datum210 hm0) ⟨70627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum211 (mem353 Elkies28.K28Z023.datum211 hm1) ⟨70628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum212 (mem353 Elkies28.K28Z023.datum212 hm2) ⟨70629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145425

namespace Row145426
local instance : Fact (Nat.Prime 892763) := ⟨Elkies28.K28Z023.datum216.prime⟩
noncomputable def split : SplitData 892763 where
  t0 := Elkies28.K28Z023.datum216.translatedRoot
  t1 := Elkies28.K28Z023.datum217.translatedRoot
  t2 := Elkies28.K28Z023.datum218.translatedRoot
  exponent := Elkies28.K28Z023.datum216.exponent
  root0 := Elkies28.K28Z023.datum216.root
  root1 := Elkies28.K28Z023.datum217.root
  root2 := Elkies28.K28Z023.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70633, by decide⟩ ⟨70634, by decide⟩ ⟨70635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145426) = [(70633, 2), (70634, 2), (70635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum216 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum217 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum218 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum216 (mem353 Elkies28.K28Z023.datum216 hm0) ⟨70633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum217 (mem353 Elkies28.K28Z023.datum217 hm1) ⟨70634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum218 (mem353 Elkies28.K28Z023.datum218 hm2) ⟨70635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145426

namespace Row145427
local instance : Fact (Nat.Prime 892817) := ⟨Elkies28.K28Z023.datum222.prime⟩
noncomputable def split : SplitData 892817 where
  t0 := Elkies28.K28Z023.datum222.translatedRoot
  t1 := Elkies28.K28Z023.datum223.translatedRoot
  t2 := Elkies28.K28Z023.datum224.translatedRoot
  exponent := Elkies28.K28Z023.datum222.exponent
  root0 := Elkies28.K28Z023.datum222.root
  root1 := Elkies28.K28Z023.datum223.root
  root2 := Elkies28.K28Z023.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70639, by decide⟩ ⟨70640, by decide⟩ ⟨70641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145427) = [(70639, 2), (70640, 2), (70641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum222 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum223 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum224 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum222 (mem353 Elkies28.K28Z023.datum222 hm0) ⟨70639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum223 (mem353 Elkies28.K28Z023.datum223 hm1) ⟨70640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum224 (mem353 Elkies28.K28Z023.datum224 hm2) ⟨70641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145427

namespace Row145428
local instance : Fact (Nat.Prime 892901) := ⟨Elkies28.K28Z023.datum227.prime⟩
noncomputable def split : SplitData 892901 where
  t0 := Elkies28.K28Z023.datum227.translatedRoot
  t1 := Elkies28.K28Z023.datum228.translatedRoot
  t2 := Elkies28.K28Z023.datum229.translatedRoot
  exponent := Elkies28.K28Z023.datum227.exponent
  root0 := Elkies28.K28Z023.datum227.root
  root1 := Elkies28.K28Z023.datum228.root
  root2 := Elkies28.K28Z023.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70644, by decide⟩ ⟨70645, by decide⟩ ⟨70646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145428) = [(70644, 2), (70645, 2), (70646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum227 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum228 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum229 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum227 (mem353 Elkies28.K28Z023.datum227 hm0) ⟨70644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum228 (mem353 Elkies28.K28Z023.datum228 hm1) ⟨70645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum229 (mem353 Elkies28.K28Z023.datum229 hm2) ⟨70646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145428

namespace Row145429
local instance : Fact (Nat.Prime 892987) := ⟨Elkies28.K28Z023.datum232.prime⟩
noncomputable def split : SplitData 892987 where
  t0 := Elkies28.K28Z023.datum232.translatedRoot
  t1 := Elkies28.K28Z023.datum233.translatedRoot
  t2 := Elkies28.K28Z023.datum234.translatedRoot
  exponent := Elkies28.K28Z023.datum232.exponent
  root0 := Elkies28.K28Z023.datum232.root
  root1 := Elkies28.K28Z023.datum233.root
  root2 := Elkies28.K28Z023.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70649, by decide⟩ ⟨70650, by decide⟩ ⟨70651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145429) = [(70649, 2), (70650, 2), (70651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum232 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum233 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum234 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum232 (mem353 Elkies28.K28Z023.datum232 hm0) ⟨70649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum233 (mem353 Elkies28.K28Z023.datum233 hm1) ⟨70650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum234 (mem353 Elkies28.K28Z023.datum234 hm2) ⟨70651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145429

namespace Row145430
local instance : Fact (Nat.Prime 893161) := ⟨Elkies28.K28Z023.datum245.prime⟩
noncomputable def split : SplitData 893161 where
  t0 := Elkies28.K28Z023.datum245.translatedRoot
  t1 := Elkies28.K28Z023.datum246.translatedRoot
  t2 := Elkies28.K28Z023.datum247.translatedRoot
  exponent := Elkies28.K28Z023.datum245.exponent
  root0 := Elkies28.K28Z023.datum245.root
  root1 := Elkies28.K28Z023.datum246.root
  root2 := Elkies28.K28Z023.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70662, by decide⟩ ⟨70663, by decide⟩ ⟨70664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145430) = [(70662, 2), (70663, 2), (70664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum245 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum246 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum247 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum245 (mem353 Elkies28.K28Z023.datum245 hm0) ⟨70662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum246 (mem353 Elkies28.K28Z023.datum246 hm1) ⟨70663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum247 (mem353 Elkies28.K28Z023.datum247 hm2) ⟨70664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145430

namespace Row145431
local instance : Fact (Nat.Prime 893339) := ⟨Elkies28.K28Z023.datum252.prime⟩
noncomputable def split : SplitData 893339 where
  t0 := Elkies28.K28Z023.datum252.translatedRoot
  t1 := Elkies28.K28Z023.datum253.translatedRoot
  t2 := Elkies28.K28Z023.datum254.translatedRoot
  exponent := Elkies28.K28Z023.datum252.exponent
  root0 := Elkies28.K28Z023.datum252.root
  root1 := Elkies28.K28Z023.datum253.root
  root2 := Elkies28.K28Z023.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70669, by decide⟩ ⟨70670, by decide⟩ ⟨70671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145431) = [(70669, 2), (70670, 2), (70671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum252 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum253 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum254 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum252 (mem353 Elkies28.K28Z023.datum252 hm0) ⟨70669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum253 (mem353 Elkies28.K28Z023.datum253 hm1) ⟨70670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum254 (mem353 Elkies28.K28Z023.datum254 hm2) ⟨70671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145431

namespace Row145432
local instance : Fact (Nat.Prime 893363) := ⟨Elkies28.K28Z023.datum255.prime⟩
noncomputable def split : SplitData 893363 where
  t0 := Elkies28.K28Z023.datum255.translatedRoot
  t1 := Elkies28.K28Z023.datum256.translatedRoot
  t2 := Elkies28.K28Z023.datum257.translatedRoot
  exponent := Elkies28.K28Z023.datum255.exponent
  root0 := Elkies28.K28Z023.datum255.root
  root1 := Elkies28.K28Z023.datum256.root
  root2 := Elkies28.K28Z023.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70672, by decide⟩ ⟨70673, by decide⟩ ⟨70674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145432) = [(70672, 2), (70673, 2), (70674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum255 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum256 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum257 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum255 (mem353 Elkies28.K28Z023.datum255 hm0) ⟨70672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum256 (mem353 Elkies28.K28Z023.datum256 hm1) ⟨70673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum257 (mem353 Elkies28.K28Z023.datum257 hm2) ⟨70674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145432

namespace Row145433
local instance : Fact (Nat.Prime 893489) := ⟨Elkies28.K28Z023.datum261.prime⟩
noncomputable def split : SplitData 893489 where
  t0 := Elkies28.K28Z023.datum261.translatedRoot
  t1 := Elkies28.K28Z023.datum262.translatedRoot
  t2 := Elkies28.K28Z023.datum263.translatedRoot
  exponent := Elkies28.K28Z023.datum261.exponent
  root0 := Elkies28.K28Z023.datum261.root
  root1 := Elkies28.K28Z023.datum262.root
  root2 := Elkies28.K28Z023.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70678, by decide⟩ ⟨70679, by decide⟩ ⟨70680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145433) = [(70678, 2), (70679, 2), (70680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum261 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum262 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum263 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum261 (mem353 Elkies28.K28Z023.datum261 hm0) ⟨70678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum262 (mem353 Elkies28.K28Z023.datum262 hm1) ⟨70679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum263 (mem353 Elkies28.K28Z023.datum263 hm2) ⟨70680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145433

namespace Row145434
local instance : Fact (Nat.Prime 893567) := ⟨Elkies28.K28Z023.datum267.prime⟩
noncomputable def split : SplitData 893567 where
  t0 := Elkies28.K28Z023.datum267.translatedRoot
  t1 := Elkies28.K28Z023.datum268.translatedRoot
  t2 := Elkies28.K28Z023.datum269.translatedRoot
  exponent := Elkies28.K28Z023.datum267.exponent
  root0 := Elkies28.K28Z023.datum267.root
  root1 := Elkies28.K28Z023.datum268.root
  root2 := Elkies28.K28Z023.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70684, by decide⟩ ⟨70685, by decide⟩ ⟨70686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145434) = [(70684, 2), (70685, 2), (70686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum267 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum268 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum269 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum267 (mem353 Elkies28.K28Z023.datum267 hm0) ⟨70684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum268 (mem353 Elkies28.K28Z023.datum268 hm1) ⟨70685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum269 (mem353 Elkies28.K28Z023.datum269 hm2) ⟨70686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145434

namespace Row145435
local instance : Fact (Nat.Prime 893671) := ⟨Elkies28.K28Z023.datum273.prime⟩
noncomputable def split : SplitData 893671 where
  t0 := Elkies28.K28Z023.datum273.translatedRoot
  t1 := Elkies28.K28Z023.datum274.translatedRoot
  t2 := Elkies28.K28Z023.datum275.translatedRoot
  exponent := Elkies28.K28Z023.datum273.exponent
  root0 := Elkies28.K28Z023.datum273.root
  root1 := Elkies28.K28Z023.datum274.root
  root2 := Elkies28.K28Z023.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70690, by decide⟩ ⟨70691, by decide⟩ ⟨70692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145435) = [(70690, 2), (70691, 2), (70692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum273 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum274 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum275 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum273 (mem353 Elkies28.K28Z023.datum273 hm0) ⟨70690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum274 (mem353 Elkies28.K28Z023.datum274 hm1) ⟨70691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum275 (mem353 Elkies28.K28Z023.datum275 hm2) ⟨70692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145435

namespace Row145436
local instance : Fact (Nat.Prime 893797) := ⟨Elkies28.K28Z023.datum279.prime⟩
noncomputable def split : SplitData 893797 where
  t0 := Elkies28.K28Z023.datum279.translatedRoot
  t1 := Elkies28.K28Z023.datum280.translatedRoot
  t2 := Elkies28.K28Z023.datum281.translatedRoot
  exponent := Elkies28.K28Z023.datum279.exponent
  root0 := Elkies28.K28Z023.datum279.root
  root1 := Elkies28.K28Z023.datum280.root
  root2 := Elkies28.K28Z023.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70696, by decide⟩ ⟨70697, by decide⟩ ⟨70698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145436) = [(70696, 2), (70697, 2), (70698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum279 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum280 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum281 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum279 (mem353 Elkies28.K28Z023.datum279 hm0) ⟨70696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum280 (mem353 Elkies28.K28Z023.datum280 hm1) ⟨70697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum281 (mem353 Elkies28.K28Z023.datum281 hm2) ⟨70698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145436

namespace Row145437
local instance : Fact (Nat.Prime 893999) := ⟨Elkies28.K28Z023.datum289.prime⟩
noncomputable def split : SplitData 893999 where
  t0 := Elkies28.K28Z023.datum289.translatedRoot
  t1 := Elkies28.K28Z023.datum290.translatedRoot
  t2 := Elkies28.K28Z023.datum291.translatedRoot
  exponent := Elkies28.K28Z023.datum289.exponent
  root0 := Elkies28.K28Z023.datum289.root
  root1 := Elkies28.K28Z023.datum290.root
  root2 := Elkies28.K28Z023.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70706, by decide⟩ ⟨70707, by decide⟩ ⟨70708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145437) = [(70706, 2), (70707, 2), (70708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum289 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum290 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum291 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum289 (mem353 Elkies28.K28Z023.datum289 hm0) ⟨70706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum290 (mem353 Elkies28.K28Z023.datum290 hm1) ⟨70707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum291 (mem353 Elkies28.K28Z023.datum291 hm2) ⟨70708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145437

namespace Row145438
local instance : Fact (Nat.Prime 894139) := ⟨Elkies28.K28Z023.datum298.prime⟩
noncomputable def split : SplitData 894139 where
  t0 := Elkies28.K28Z023.datum298.translatedRoot
  t1 := Elkies28.K28Z023.datum299.translatedRoot
  t2 := Elkies28.K28Z023.datum300.translatedRoot
  exponent := Elkies28.K28Z023.datum298.exponent
  root0 := Elkies28.K28Z023.datum298.root
  root1 := Elkies28.K28Z023.datum299.root
  root2 := Elkies28.K28Z023.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70715, by decide⟩ ⟨70716, by decide⟩ ⟨70717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145438) = [(70715, 2), (70716, 2), (70717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum298 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum299 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum300 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum298 (mem353 Elkies28.K28Z023.datum298 hm0) ⟨70715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum299 (mem353 Elkies28.K28Z023.datum299 hm1) ⟨70716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum300 (mem353 Elkies28.K28Z023.datum300 hm2) ⟨70717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145438

namespace Row145439
local instance : Fact (Nat.Prime 894193) := ⟨Elkies28.K28Z023.datum305.prime⟩
noncomputable def split : SplitData 894193 where
  t0 := Elkies28.K28Z023.datum305.translatedRoot
  t1 := Elkies28.K28Z023.datum306.translatedRoot
  t2 := Elkies28.K28Z023.datum307.translatedRoot
  exponent := Elkies28.K28Z023.datum305.exponent
  root0 := Elkies28.K28Z023.datum305.root
  root1 := Elkies28.K28Z023.datum306.root
  root2 := Elkies28.K28Z023.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70722, by decide⟩ ⟨70723, by decide⟩ ⟨70724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145439) = [(70722, 2), (70723, 2), (70724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum305 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum306 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum307 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum305 (mem353 Elkies28.K28Z023.datum305 hm0) ⟨70722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum306 (mem353 Elkies28.K28Z023.datum306 hm1) ⟨70723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum307 (mem353 Elkies28.K28Z023.datum307 hm2) ⟨70724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145439

namespace Row145440
local instance : Fact (Nat.Prime 894343) := ⟨Elkies28.K28Z023.datum317.prime⟩
noncomputable def split : SplitData 894343 where
  t0 := Elkies28.K28Z023.datum317.translatedRoot
  t1 := Elkies28.K28Z023.datum318.translatedRoot
  t2 := Elkies28.K28Z023.datum319.translatedRoot
  exponent := Elkies28.K28Z023.datum317.exponent
  root0 := Elkies28.K28Z023.datum317.root
  root1 := Elkies28.K28Z023.datum318.root
  root2 := Elkies28.K28Z023.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70734, by decide⟩ ⟨70735, by decide⟩ ⟨70736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145440) = [(70734, 2), (70735, 2), (70736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum317 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum318 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum319 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum317 (mem353 Elkies28.K28Z023.datum317 hm0) ⟨70734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum318 (mem353 Elkies28.K28Z023.datum318 hm1) ⟨70735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum319 (mem353 Elkies28.K28Z023.datum319 hm2) ⟨70736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145440

namespace Row145441
local instance : Fact (Nat.Prime 894409) := ⟨Elkies28.K28Z023.datum322.prime⟩
noncomputable def split : SplitData 894409 where
  t0 := Elkies28.K28Z023.datum322.translatedRoot
  t1 := Elkies28.K28Z023.datum323.translatedRoot
  t2 := Elkies28.K28Z023.datum324.translatedRoot
  exponent := Elkies28.K28Z023.datum322.exponent
  root0 := Elkies28.K28Z023.datum322.root
  root1 := Elkies28.K28Z023.datum323.root
  root2 := Elkies28.K28Z023.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70739, by decide⟩ ⟨70740, by decide⟩ ⟨70741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145441) = [(70739, 2), (70740, 2), (70741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum322 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum323 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum324 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum322 (mem353 Elkies28.K28Z023.datum322 hm0) ⟨70739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum323 (mem353 Elkies28.K28Z023.datum323 hm1) ⟨70740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum324 (mem353 Elkies28.K28Z023.datum324 hm2) ⟨70741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145441

namespace Row145442
local instance : Fact (Nat.Prime 894427) := ⟨Elkies28.K28Z023.datum326.prime⟩
noncomputable def split : SplitData 894427 where
  t0 := Elkies28.K28Z023.datum326.translatedRoot
  t1 := Elkies28.K28Z023.datum327.translatedRoot
  t2 := Elkies28.K28Z023.datum328.translatedRoot
  exponent := Elkies28.K28Z023.datum326.exponent
  root0 := Elkies28.K28Z023.datum326.root
  root1 := Elkies28.K28Z023.datum327.root
  root2 := Elkies28.K28Z023.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70743, by decide⟩ ⟨70744, by decide⟩ ⟨70745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145442) = [(70743, 2), (70744, 2), (70745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum326 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum327 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum328 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum326 (mem353 Elkies28.K28Z023.datum326 hm0) ⟨70743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum327 (mem353 Elkies28.K28Z023.datum327 hm1) ⟨70744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum328 (mem353 Elkies28.K28Z023.datum328 hm2) ⟨70745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145442

namespace Row145443
local instance : Fact (Nat.Prime 894547) := ⟨Elkies28.K28Z023.datum335.prime⟩
noncomputable def split : SplitData 894547 where
  t0 := Elkies28.K28Z023.datum335.translatedRoot
  t1 := Elkies28.K28Z023.datum336.translatedRoot
  t2 := Elkies28.K28Z023.datum337.translatedRoot
  exponent := Elkies28.K28Z023.datum335.exponent
  root0 := Elkies28.K28Z023.datum335.root
  root1 := Elkies28.K28Z023.datum336.root
  root2 := Elkies28.K28Z023.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70752, by decide⟩ ⟨70753, by decide⟩ ⟨70754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145443) = [(70752, 2), (70753, 2), (70754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum335 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum336 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum337 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum335 (mem353 Elkies28.K28Z023.datum335 hm0) ⟨70752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum336 (mem353 Elkies28.K28Z023.datum336 hm1) ⟨70753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum337 (mem353 Elkies28.K28Z023.datum337 hm2) ⟨70754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145443

namespace Row145444
local instance : Fact (Nat.Prime 894589) := ⟨Elkies28.K28Z023.datum340.prime⟩
noncomputable def split : SplitData 894589 where
  t0 := Elkies28.K28Z023.datum340.translatedRoot
  t1 := Elkies28.K28Z023.datum341.translatedRoot
  t2 := Elkies28.K28Z023.datum342.translatedRoot
  exponent := Elkies28.K28Z023.datum340.exponent
  root0 := Elkies28.K28Z023.datum340.root
  root1 := Elkies28.K28Z023.datum341.root
  root2 := Elkies28.K28Z023.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70757, by decide⟩ ⟨70758, by decide⟩ ⟨70759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145444) = [(70757, 2), (70758, 2), (70759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum340 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum341 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum342 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum340 (mem353 Elkies28.K28Z023.datum340 hm0) ⟨70757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum341 (mem353 Elkies28.K28Z023.datum341 hm1) ⟨70758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum342 (mem353 Elkies28.K28Z023.datum342 hm2) ⟨70759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145444

namespace Row145445
local instance : Fact (Nat.Prime 894611) := ⟨Elkies28.K28Z023.datum343.prime⟩
noncomputable def split : SplitData 894611 where
  t0 := Elkies28.K28Z023.datum343.translatedRoot
  t1 := Elkies28.K28Z023.datum344.translatedRoot
  t2 := Elkies28.K28Z023.datum345.translatedRoot
  exponent := Elkies28.K28Z023.datum343.exponent
  root0 := Elkies28.K28Z023.datum343.root
  root1 := Elkies28.K28Z023.datum344.root
  root2 := Elkies28.K28Z023.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70760, by decide⟩ ⟨70761, by decide⟩ ⟨70762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145445) = [(70760, 2), (70761, 2), (70762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum343 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum344 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum345 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum343 (mem353 Elkies28.K28Z023.datum343 hm0) ⟨70760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum344 (mem353 Elkies28.K28Z023.datum344 hm1) ⟨70761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum345 (mem353 Elkies28.K28Z023.datum345 hm2) ⟨70762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145445

namespace Row145446
local instance : Fact (Nat.Prime 894613) := ⟨Elkies28.K28Z023.datum346.prime⟩
noncomputable def split : SplitData 894613 where
  t0 := Elkies28.K28Z023.datum346.translatedRoot
  t1 := Elkies28.K28Z023.datum347.translatedRoot
  t2 := Elkies28.K28Z023.datum348.translatedRoot
  exponent := Elkies28.K28Z023.datum346.exponent
  root0 := Elkies28.K28Z023.datum346.root
  root1 := Elkies28.K28Z023.datum347.root
  root2 := Elkies28.K28Z023.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70763, by decide⟩ ⟨70764, by decide⟩ ⟨70765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145446) = [(70763, 2), (70764, 2), (70765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum346 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum347 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum348 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum346 (mem353 Elkies28.K28Z023.datum346 hm0) ⟨70763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum347 (mem353 Elkies28.K28Z023.datum347 hm1) ⟨70764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum348 (mem353 Elkies28.K28Z023.datum348 hm2) ⟨70765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145446

namespace Row145447
local instance : Fact (Nat.Prime 894749) := ⟨Elkies28.K28Z023.datum352.prime⟩
noncomputable def split : SplitData 894749 where
  t0 := Elkies28.K28Z023.datum352.translatedRoot
  t1 := Elkies28.K28Z023.datum353.translatedRoot
  t2 := Elkies28.K28Z023.datum354.translatedRoot
  exponent := Elkies28.K28Z023.datum352.exponent
  root0 := Elkies28.K28Z023.datum352.root
  root1 := Elkies28.K28Z023.datum353.root
  root2 := Elkies28.K28Z023.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨70769, by decide⟩ ⟨70770, by decide⟩ ⟨70771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145447) = [(70769, 2), (70770, 2), (70771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum352 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum353 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum354 ∈ Elkies28.K28C353.rawData := by simp [Elkies28.K28C353.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum352 (mem353 Elkies28.K28Z023.datum352 hm0) ⟨70769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum353 (mem353 Elkies28.K28Z023.datum353 hm1) ⟨70770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum354 (mem353 Elkies28.K28Z023.datum354 hm2) ⟨70771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145447

def part000 : List (Fin 149155) := [rowFin 145348, rowFin 145349, rowFin 145350, rowFin 145351, rowFin 145352, rowFin 145353, rowFin 145354, rowFin 145355, rowFin 145356, rowFin 145357]

def part001 : List (Fin 149155) := [rowFin 145358, rowFin 145359, rowFin 145360, rowFin 145361, rowFin 145362, rowFin 145363, rowFin 145364, rowFin 145365, rowFin 145366, rowFin 145367]

def part002 : List (Fin 149155) := [rowFin 145368, rowFin 145369, rowFin 145370, rowFin 145371, rowFin 145372, rowFin 145373, rowFin 145374, rowFin 145375, rowFin 145376, rowFin 145377]

def part003 : List (Fin 149155) := [rowFin 145378, rowFin 145379, rowFin 145380, rowFin 145381, rowFin 145382, rowFin 145383, rowFin 145384, rowFin 145385, rowFin 145386, rowFin 145387]

def part004 : List (Fin 149155) := [rowFin 145388, rowFin 145389, rowFin 145390, rowFin 145391, rowFin 145392, rowFin 145393, rowFin 145394, rowFin 145395, rowFin 145396, rowFin 145397]

def part005 : List (Fin 149155) := [rowFin 145398, rowFin 145399, rowFin 145400, rowFin 145401, rowFin 145402, rowFin 145403, rowFin 145404, rowFin 145405, rowFin 145406, rowFin 145407]

def part006 : List (Fin 149155) := [rowFin 145408, rowFin 145409, rowFin 145410, rowFin 145411, rowFin 145412, rowFin 145413, rowFin 145414, rowFin 145415, rowFin 145416, rowFin 145417]

def part007 : List (Fin 149155) := [rowFin 145418, rowFin 145419, rowFin 145420, rowFin 145421, rowFin 145422, rowFin 145423, rowFin 145424, rowFin 145425, rowFin 145426, rowFin 145427]

def part008 : List (Fin 149155) := [rowFin 145428, rowFin 145429, rowFin 145430, rowFin 145431, rowFin 145432, rowFin 145433, rowFin 145434, rowFin 145435, rowFin 145436, rowFin 145437]

def part009 : List (Fin 149155) := [rowFin 145438, rowFin 145439, rowFin 145440, rowFin 145441, rowFin 145442, rowFin 145443, rowFin 145444, rowFin 145445, rowFin 145446, rowFin 145447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145348.done (And.intro Row145349.done (And.intro Row145350.done (And.intro Row145351.done (And.intro Row145352.done (And.intro Row145353.done (And.intro Row145354.done (And.intro Row145355.done (And.intro Row145356.done (Row145357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145358.done (And.intro Row145359.done (And.intro Row145360.done (And.intro Row145361.done (And.intro Row145362.done (And.intro Row145363.done (And.intro Row145364.done (And.intro Row145365.done (And.intro Row145366.done (Row145367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145368.done (And.intro Row145369.done (And.intro Row145370.done (And.intro Row145371.done (And.intro Row145372.done (And.intro Row145373.done (And.intro Row145374.done (And.intro Row145375.done (And.intro Row145376.done (Row145377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145378.done (And.intro Row145379.done (And.intro Row145380.done (And.intro Row145381.done (And.intro Row145382.done (And.intro Row145383.done (And.intro Row145384.done (And.intro Row145385.done (And.intro Row145386.done (Row145387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145388.done (And.intro Row145389.done (And.intro Row145390.done (And.intro Row145391.done (And.intro Row145392.done (And.intro Row145393.done (And.intro Row145394.done (And.intro Row145395.done (And.intro Row145396.done (Row145397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145398.done (And.intro Row145399.done (And.intro Row145400.done (And.intro Row145401.done (And.intro Row145402.done (And.intro Row145403.done (And.intro Row145404.done (And.intro Row145405.done (And.intro Row145406.done (Row145407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145408.done (And.intro Row145409.done (And.intro Row145410.done (And.intro Row145411.done (And.intro Row145412.done (And.intro Row145413.done (And.intro Row145414.done (And.intro Row145415.done (And.intro Row145416.done (Row145417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145418.done (And.intro Row145419.done (And.intro Row145420.done (And.intro Row145421.done (And.intro Row145422.done (And.intro Row145423.done (And.intro Row145424.done (And.intro Row145425.done (And.intro Row145426.done (Row145427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145428.done (And.intro Row145429.done (And.intro Row145430.done (And.intro Row145431.done (And.intro Row145432.done (And.intro Row145433.done (And.intro Row145434.done (And.intro Row145435.done (And.intro Row145436.done (Row145437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145438.done (And.intro Row145439.done (And.intro Row145440.done (And.intro Row145441.done (And.intro Row145442.done (And.intro Row145443.done (And.intro Row145444.done (And.intro Row145445.done (And.intro Row145446.done (Row145447.done)))))))))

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
end Elkies28.ScalarShards.G118
