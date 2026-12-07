import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z010
import roots.K28Z011

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G098
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem291 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C291.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem292 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C292.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem293 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C293.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem294 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C294.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row143348
local instance : Fact (Nat.Prime 725653) := ⟨Elkies28.K28Z010.datum843.prime⟩
noncomputable def split : SplitData 725653 where
  t0 := Elkies28.K28Z010.datum843.translatedRoot
  t1 := Elkies28.K28Z010.datum844.translatedRoot
  t2 := Elkies28.K28Z010.datum845.translatedRoot
  exponent := Elkies28.K28Z010.datum843.exponent
  root0 := Elkies28.K28Z010.datum843.root
  root1 := Elkies28.K28Z010.datum844.root
  root2 := Elkies28.K28Z010.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58260, by decide⟩ ⟨58261, by decide⟩ ⟨58262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143348) = [(58260, 2), (58261, 2), (58262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum843 (mem291 Elkies28.K28Z010.datum843 hm0) ⟨58260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum844 (mem291 Elkies28.K28Z010.datum844 hm1) ⟨58261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum845 (mem291 Elkies28.K28Z010.datum845 hm2) ⟨58262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143348

namespace Row143349
local instance : Fact (Nat.Prime 725723) := ⟨Elkies28.K28Z010.datum847.prime⟩
noncomputable def split : SplitData 725723 where
  t0 := Elkies28.K28Z010.datum847.translatedRoot
  t1 := Elkies28.K28Z010.datum848.translatedRoot
  t2 := Elkies28.K28Z010.datum849.translatedRoot
  exponent := Elkies28.K28Z010.datum847.exponent
  root0 := Elkies28.K28Z010.datum847.root
  root1 := Elkies28.K28Z010.datum848.root
  root2 := Elkies28.K28Z010.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58264, by decide⟩ ⟨58265, by decide⟩ ⟨58266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143349) = [(58264, 2), (58265, 2), (58266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum847 (mem291 Elkies28.K28Z010.datum847 hm0) ⟨58264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum848 (mem291 Elkies28.K28Z010.datum848 hm1) ⟨58265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum849 (mem291 Elkies28.K28Z010.datum849 hm2) ⟨58266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143349

namespace Row143350
local instance : Fact (Nat.Prime 725891) := ⟨Elkies28.K28Z010.datum860.prime⟩
noncomputable def split : SplitData 725891 where
  t0 := Elkies28.K28Z010.datum860.translatedRoot
  t1 := Elkies28.K28Z010.datum861.translatedRoot
  t2 := Elkies28.K28Z010.datum862.translatedRoot
  exponent := Elkies28.K28Z010.datum860.exponent
  root0 := Elkies28.K28Z010.datum860.root
  root1 := Elkies28.K28Z010.datum861.root
  root2 := Elkies28.K28Z010.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58277, by decide⟩ ⟨58278, by decide⟩ ⟨58279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143350) = [(58277, 2), (58278, 2), (58279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum860 (mem291 Elkies28.K28Z010.datum860 hm0) ⟨58277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum861 (mem291 Elkies28.K28Z010.datum861 hm1) ⟨58278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum862 (mem291 Elkies28.K28Z010.datum862 hm2) ⟨58279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143350

namespace Row143351
local instance : Fact (Nat.Prime 726007) := ⟨Elkies28.K28Z010.datum869.prime⟩
noncomputable def split : SplitData 726007 where
  t0 := Elkies28.K28Z010.datum869.translatedRoot
  t1 := Elkies28.K28Z010.datum870.translatedRoot
  t2 := Elkies28.K28Z010.datum871.translatedRoot
  exponent := Elkies28.K28Z010.datum869.exponent
  root0 := Elkies28.K28Z010.datum869.root
  root1 := Elkies28.K28Z010.datum870.root
  root2 := Elkies28.K28Z010.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58286, by decide⟩ ⟨58287, by decide⟩ ⟨58288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143351) = [(58286, 2), (58287, 2), (58288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum869 (mem291 Elkies28.K28Z010.datum869 hm0) ⟨58286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum870 (mem291 Elkies28.K28Z010.datum870 hm1) ⟨58287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum871 (mem291 Elkies28.K28Z010.datum871 hm2) ⟨58288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143351

namespace Row143352
local instance : Fact (Nat.Prime 726091) := ⟨Elkies28.K28Z010.datum874.prime⟩
noncomputable def split : SplitData 726091 where
  t0 := Elkies28.K28Z010.datum874.translatedRoot
  t1 := Elkies28.K28Z010.datum875.translatedRoot
  t2 := Elkies28.K28Z010.datum876.translatedRoot
  exponent := Elkies28.K28Z010.datum874.exponent
  root0 := Elkies28.K28Z010.datum874.root
  root1 := Elkies28.K28Z010.datum875.root
  root2 := Elkies28.K28Z010.datum876.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58291, by decide⟩ ⟨58292, by decide⟩ ⟨58293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143352) = [(58291, 2), (58292, 2), (58293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum874 (mem291 Elkies28.K28Z010.datum874 hm0) ⟨58291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum875 (mem291 Elkies28.K28Z010.datum875 hm1) ⟨58292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum876 (mem291 Elkies28.K28Z010.datum876 hm2) ⟨58293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143352

namespace Row143353
local instance : Fact (Nat.Prime 726149) := ⟨Elkies28.K28Z010.datum878.prime⟩
noncomputable def split : SplitData 726149 where
  t0 := Elkies28.K28Z010.datum878.translatedRoot
  t1 := Elkies28.K28Z010.datum879.translatedRoot
  t2 := Elkies28.K28Z010.datum880.translatedRoot
  exponent := Elkies28.K28Z010.datum878.exponent
  root0 := Elkies28.K28Z010.datum878.root
  root1 := Elkies28.K28Z010.datum879.root
  root2 := Elkies28.K28Z010.datum880.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58295, by decide⟩ ⟨58296, by decide⟩ ⟨58297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143353) = [(58295, 2), (58296, 2), (58297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum878 (mem291 Elkies28.K28Z010.datum878 hm0) ⟨58295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum879 (mem291 Elkies28.K28Z010.datum879 hm1) ⟨58296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum880 (mem291 Elkies28.K28Z010.datum880 hm2) ⟨58297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143353

namespace Row143354
local instance : Fact (Nat.Prime 726289) := ⟨Elkies28.K28Z010.datum884.prime⟩
noncomputable def split : SplitData 726289 where
  t0 := Elkies28.K28Z010.datum884.translatedRoot
  t1 := Elkies28.K28Z010.datum885.translatedRoot
  t2 := Elkies28.K28Z010.datum886.translatedRoot
  exponent := Elkies28.K28Z010.datum884.exponent
  root0 := Elkies28.K28Z010.datum884.root
  root1 := Elkies28.K28Z010.datum885.root
  root2 := Elkies28.K28Z010.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58301, by decide⟩ ⟨58302, by decide⟩ ⟨58303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143354) = [(58301, 2), (58302, 2), (58303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum884 (mem291 Elkies28.K28Z010.datum884 hm0) ⟨58301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum885 (mem291 Elkies28.K28Z010.datum885 hm1) ⟨58302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum886 (mem291 Elkies28.K28Z010.datum886 hm2) ⟨58303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143354

namespace Row143355
local instance : Fact (Nat.Prime 726589) := ⟨Elkies28.K28Z010.datum899.prime⟩
noncomputable def split : SplitData 726589 where
  t0 := Elkies28.K28Z010.datum899.translatedRoot
  t1 := Elkies28.K28Z010.datum900.translatedRoot
  t2 := Elkies28.K28Z010.datum901.translatedRoot
  exponent := Elkies28.K28Z010.datum899.exponent
  root0 := Elkies28.K28Z010.datum899.root
  root1 := Elkies28.K28Z010.datum900.root
  root2 := Elkies28.K28Z010.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58316, by decide⟩ ⟨58317, by decide⟩ ⟨58318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143355) = [(58316, 2), (58317, 2), (58318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum899 (mem291 Elkies28.K28Z010.datum899 hm0) ⟨58316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum900 (mem291 Elkies28.K28Z010.datum900 hm1) ⟨58317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum901 (mem291 Elkies28.K28Z010.datum901 hm2) ⟨58318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143355

namespace Row143356
local instance : Fact (Nat.Prime 726659) := ⟨Elkies28.K28Z010.datum905.prime⟩
noncomputable def split : SplitData 726659 where
  t0 := Elkies28.K28Z010.datum905.translatedRoot
  t1 := Elkies28.K28Z010.datum906.translatedRoot
  t2 := Elkies28.K28Z010.datum907.translatedRoot
  exponent := Elkies28.K28Z010.datum905.exponent
  root0 := Elkies28.K28Z010.datum905.root
  root1 := Elkies28.K28Z010.datum906.root
  root2 := Elkies28.K28Z010.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58322, by decide⟩ ⟨58323, by decide⟩ ⟨58324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143356) = [(58322, 2), (58323, 2), (58324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum905 (mem291 Elkies28.K28Z010.datum905 hm0) ⟨58322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum906 (mem291 Elkies28.K28Z010.datum906 hm1) ⟨58323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum907 (mem291 Elkies28.K28Z010.datum907 hm2) ⟨58324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143356

namespace Row143357
local instance : Fact (Nat.Prime 726679) := ⟨Elkies28.K28Z010.datum908.prime⟩
noncomputable def split : SplitData 726679 where
  t0 := Elkies28.K28Z010.datum908.translatedRoot
  t1 := Elkies28.K28Z010.datum909.translatedRoot
  t2 := Elkies28.K28Z010.datum910.translatedRoot
  exponent := Elkies28.K28Z010.datum908.exponent
  root0 := Elkies28.K28Z010.datum908.root
  root1 := Elkies28.K28Z010.datum909.root
  root2 := Elkies28.K28Z010.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58325, by decide⟩ ⟨58326, by decide⟩ ⟨58327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143357) = [(58325, 2), (58326, 2), (58327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum908 (mem291 Elkies28.K28Z010.datum908 hm0) ⟨58325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum909 (mem291 Elkies28.K28Z010.datum909 hm1) ⟨58326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum910 (mem291 Elkies28.K28Z010.datum910 hm2) ⟨58327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143357

namespace Row143358
local instance : Fact (Nat.Prime 726787) := ⟨Elkies28.K28Z010.datum915.prime⟩
noncomputable def split : SplitData 726787 where
  t0 := Elkies28.K28Z010.datum915.translatedRoot
  t1 := Elkies28.K28Z010.datum916.translatedRoot
  t2 := Elkies28.K28Z010.datum917.translatedRoot
  exponent := Elkies28.K28Z010.datum915.exponent
  root0 := Elkies28.K28Z010.datum915.root
  root1 := Elkies28.K28Z010.datum916.root
  root2 := Elkies28.K28Z010.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58332, by decide⟩ ⟨58333, by decide⟩ ⟨58334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143358) = [(58332, 2), (58333, 2), (58334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum915 (mem291 Elkies28.K28Z010.datum915 hm0) ⟨58332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum916 (mem291 Elkies28.K28Z010.datum916 hm1) ⟨58333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum917 (mem291 Elkies28.K28Z010.datum917 hm2) ⟨58334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143358

namespace Row143359
local instance : Fact (Nat.Prime 726809) := ⟨Elkies28.K28Z010.datum918.prime⟩
noncomputable def split : SplitData 726809 where
  t0 := Elkies28.K28Z010.datum918.translatedRoot
  t1 := Elkies28.K28Z010.datum919.translatedRoot
  t2 := Elkies28.K28Z010.datum920.translatedRoot
  exponent := Elkies28.K28Z010.datum918.exponent
  root0 := Elkies28.K28Z010.datum918.root
  root1 := Elkies28.K28Z010.datum919.root
  root2 := Elkies28.K28Z010.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58335, by decide⟩ ⟨58336, by decide⟩ ⟨58337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143359) = [(58335, 2), (58336, 2), (58337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum918 (mem291 Elkies28.K28Z010.datum918 hm0) ⟨58335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum919 (mem291 Elkies28.K28Z010.datum919 hm1) ⟨58336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum920 (mem291 Elkies28.K28Z010.datum920 hm2) ⟨58337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143359

namespace Row143360
local instance : Fact (Nat.Prime 726811) := ⟨Elkies28.K28Z010.datum921.prime⟩
noncomputable def split : SplitData 726811 where
  t0 := Elkies28.K28Z010.datum921.translatedRoot
  t1 := Elkies28.K28Z010.datum922.translatedRoot
  t2 := Elkies28.K28Z010.datum923.translatedRoot
  exponent := Elkies28.K28Z010.datum921.exponent
  root0 := Elkies28.K28Z010.datum921.root
  root1 := Elkies28.K28Z010.datum922.root
  root2 := Elkies28.K28Z010.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58338, by decide⟩ ⟨58339, by decide⟩ ⟨58340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143360) = [(58338, 2), (58339, 2), (58340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum921 (mem291 Elkies28.K28Z010.datum921 hm0) ⟨58338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum922 (mem291 Elkies28.K28Z010.datum922 hm1) ⟨58339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum923 (mem291 Elkies28.K28Z010.datum923 hm2) ⟨58340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143360

namespace Row143361
local instance : Fact (Nat.Prime 726853) := ⟨Elkies28.K28Z010.datum925.prime⟩
noncomputable def split : SplitData 726853 where
  t0 := Elkies28.K28Z010.datum925.translatedRoot
  t1 := Elkies28.K28Z010.datum926.translatedRoot
  t2 := Elkies28.K28Z010.datum927.translatedRoot
  exponent := Elkies28.K28Z010.datum925.exponent
  root0 := Elkies28.K28Z010.datum925.root
  root1 := Elkies28.K28Z010.datum926.root
  root2 := Elkies28.K28Z010.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58342, by decide⟩ ⟨58343, by decide⟩ ⟨58344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143361) = [(58342, 2), (58343, 2), (58344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum925 (mem291 Elkies28.K28Z010.datum925 hm0) ⟨58342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum926 (mem291 Elkies28.K28Z010.datum926 hm1) ⟨58343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum927 (mem291 Elkies28.K28Z010.datum927 hm2) ⟨58344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143361

namespace Row143362
local instance : Fact (Nat.Prime 726893) := ⟨Elkies28.K28Z010.datum928.prime⟩
noncomputable def split : SplitData 726893 where
  t0 := Elkies28.K28Z010.datum928.translatedRoot
  t1 := Elkies28.K28Z010.datum929.translatedRoot
  t2 := Elkies28.K28Z010.datum930.translatedRoot
  exponent := Elkies28.K28Z010.datum928.exponent
  root0 := Elkies28.K28Z010.datum928.root
  root1 := Elkies28.K28Z010.datum929.root
  root2 := Elkies28.K28Z010.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58345, by decide⟩ ⟨58346, by decide⟩ ⟨58347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143362) = [(58345, 2), (58346, 2), (58347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum928 (mem291 Elkies28.K28Z010.datum928 hm0) ⟨58345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum929 (mem291 Elkies28.K28Z010.datum929 hm1) ⟨58346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum930 (mem291 Elkies28.K28Z010.datum930 hm2) ⟨58347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143362

namespace Row143363
local instance : Fact (Nat.Prime 726983) := ⟨Elkies28.K28Z010.datum935.prime⟩
noncomputable def split : SplitData 726983 where
  t0 := Elkies28.K28Z010.datum935.translatedRoot
  t1 := Elkies28.K28Z010.datum936.translatedRoot
  t2 := Elkies28.K28Z010.datum937.translatedRoot
  exponent := Elkies28.K28Z010.datum935.exponent
  root0 := Elkies28.K28Z010.datum935.root
  root1 := Elkies28.K28Z010.datum936.root
  root2 := Elkies28.K28Z010.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58352, by decide⟩ ⟨58353, by decide⟩ ⟨58354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143363) = [(58352, 2), (58353, 2), (58354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum935 (mem291 Elkies28.K28Z010.datum935 hm0) ⟨58352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum936 (mem291 Elkies28.K28Z010.datum936 hm1) ⟨58353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum937 (mem291 Elkies28.K28Z010.datum937 hm2) ⟨58354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143363

namespace Row143364
local instance : Fact (Nat.Prime 727019) := ⟨Elkies28.K28Z010.datum940.prime⟩
noncomputable def split : SplitData 727019 where
  t0 := Elkies28.K28Z010.datum940.translatedRoot
  t1 := Elkies28.K28Z010.datum941.translatedRoot
  t2 := Elkies28.K28Z010.datum942.translatedRoot
  exponent := Elkies28.K28Z010.datum940.exponent
  root0 := Elkies28.K28Z010.datum940.root
  root1 := Elkies28.K28Z010.datum941.root
  root2 := Elkies28.K28Z010.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58357, by decide⟩ ⟨58358, by decide⟩ ⟨58359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143364) = [(58357, 2), (58358, 2), (58359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum940 (mem291 Elkies28.K28Z010.datum940 hm0) ⟨58357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum941 (mem291 Elkies28.K28Z010.datum941 hm1) ⟨58358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum942 (mem291 Elkies28.K28Z010.datum942 hm2) ⟨58359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143364

namespace Row143365
local instance : Fact (Nat.Prime 727061) := ⟨Elkies28.K28Z010.datum945.prime⟩
noncomputable def split : SplitData 727061 where
  t0 := Elkies28.K28Z010.datum945.translatedRoot
  t1 := Elkies28.K28Z010.datum946.translatedRoot
  t2 := Elkies28.K28Z010.datum947.translatedRoot
  exponent := Elkies28.K28Z010.datum945.exponent
  root0 := Elkies28.K28Z010.datum945.root
  root1 := Elkies28.K28Z010.datum946.root
  root2 := Elkies28.K28Z010.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58362, by decide⟩ ⟨58363, by decide⟩ ⟨58364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143365) = [(58362, 2), (58363, 2), (58364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum945 (mem291 Elkies28.K28Z010.datum945 hm0) ⟨58362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum946 (mem291 Elkies28.K28Z010.datum946 hm1) ⟨58363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum947 (mem291 Elkies28.K28Z010.datum947 hm2) ⟨58364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143365

namespace Row143366
local instance : Fact (Nat.Prime 727289) := ⟨Elkies28.K28Z010.datum959.prime⟩
noncomputable def split : SplitData 727289 where
  t0 := Elkies28.K28Z010.datum959.translatedRoot
  t1 := Elkies28.K28Z010.datum960.translatedRoot
  t2 := Elkies28.K28Z010.datum961.translatedRoot
  exponent := Elkies28.K28Z010.datum959.exponent
  root0 := Elkies28.K28Z010.datum959.root
  root1 := Elkies28.K28Z010.datum960.root
  root2 := Elkies28.K28Z010.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58376, by decide⟩ ⟨58377, by decide⟩ ⟨58378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143366) = [(58376, 2), (58377, 2), (58378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum959 (mem291 Elkies28.K28Z010.datum959 hm0) ⟨58376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum960 (mem291 Elkies28.K28Z010.datum960 hm1) ⟨58377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum961 (mem291 Elkies28.K28Z010.datum961 hm2) ⟨58378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143366

namespace Row143367
local instance : Fact (Nat.Prime 727313) := ⟨Elkies28.K28Z010.datum963.prime⟩
noncomputable def split : SplitData 727313 where
  t0 := Elkies28.K28Z010.datum963.translatedRoot
  t1 := Elkies28.K28Z010.datum964.translatedRoot
  t2 := Elkies28.K28Z010.datum965.translatedRoot
  exponent := Elkies28.K28Z010.datum963.exponent
  root0 := Elkies28.K28Z010.datum963.root
  root1 := Elkies28.K28Z010.datum964.root
  root2 := Elkies28.K28Z010.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58380, by decide⟩ ⟨58381, by decide⟩ ⟨58382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143367) = [(58380, 2), (58381, 2), (58382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum963 (mem291 Elkies28.K28Z010.datum963 hm0) ⟨58380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum964 (mem291 Elkies28.K28Z010.datum964 hm1) ⟨58381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum965 (mem291 Elkies28.K28Z010.datum965 hm2) ⟨58382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143367

namespace Row143368
local instance : Fact (Nat.Prime 727577) := ⟨Elkies28.K28Z010.datum977.prime⟩
noncomputable def split : SplitData 727577 where
  t0 := Elkies28.K28Z010.datum977.translatedRoot
  t1 := Elkies28.K28Z010.datum978.translatedRoot
  t2 := Elkies28.K28Z010.datum979.translatedRoot
  exponent := Elkies28.K28Z010.datum977.exponent
  root0 := Elkies28.K28Z010.datum977.root
  root1 := Elkies28.K28Z010.datum978.root
  root2 := Elkies28.K28Z010.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58394, by decide⟩ ⟨58395, by decide⟩ ⟨58396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143368) = [(58394, 2), (58395, 2), (58396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum977 (mem291 Elkies28.K28Z010.datum977 hm0) ⟨58394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum978 (mem291 Elkies28.K28Z010.datum978 hm1) ⟨58395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum979 (mem291 Elkies28.K28Z010.datum979 hm2) ⟨58396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143368

namespace Row143369
local instance : Fact (Nat.Prime 727717) := ⟨Elkies28.K28Z010.datum984.prime⟩
noncomputable def split : SplitData 727717 where
  t0 := Elkies28.K28Z010.datum984.translatedRoot
  t1 := Elkies28.K28Z010.datum985.translatedRoot
  t2 := Elkies28.K28Z010.datum986.translatedRoot
  exponent := Elkies28.K28Z010.datum984.exponent
  root0 := Elkies28.K28Z010.datum984.root
  root1 := Elkies28.K28Z010.datum985.root
  root2 := Elkies28.K28Z010.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58401, by decide⟩ ⟨58402, by decide⟩ ⟨58403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143369) = [(58401, 2), (58402, 2), (58403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum984 (mem292 Elkies28.K28Z010.datum984 hm0) ⟨58401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum985 (mem292 Elkies28.K28Z010.datum985 hm1) ⟨58402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum986 (mem292 Elkies28.K28Z010.datum986 hm2) ⟨58403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143369

namespace Row143370
local instance : Fact (Nat.Prime 727763) := ⟨Elkies28.K28Z010.datum990.prime⟩
noncomputable def split : SplitData 727763 where
  t0 := Elkies28.K28Z010.datum990.translatedRoot
  t1 := Elkies28.K28Z010.datum991.translatedRoot
  t2 := Elkies28.K28Z010.datum992.translatedRoot
  exponent := Elkies28.K28Z010.datum990.exponent
  root0 := Elkies28.K28Z010.datum990.root
  root1 := Elkies28.K28Z010.datum991.root
  root2 := Elkies28.K28Z010.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58407, by decide⟩ ⟨58408, by decide⟩ ⟨58409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143370) = [(58407, 2), (58408, 2), (58409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum990 (mem292 Elkies28.K28Z010.datum990 hm0) ⟨58407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum991 (mem292 Elkies28.K28Z010.datum991 hm1) ⟨58408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum992 (mem292 Elkies28.K28Z010.datum992 hm2) ⟨58409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143370

namespace Row143371
local instance : Fact (Nat.Prime 727843) := ⟨Elkies28.K28Z010.datum997.prime⟩
noncomputable def split : SplitData 727843 where
  t0 := Elkies28.K28Z010.datum997.translatedRoot
  t1 := Elkies28.K28Z010.datum998.translatedRoot
  t2 := Elkies28.K28Z010.datum999.translatedRoot
  exponent := Elkies28.K28Z010.datum997.exponent
  root0 := Elkies28.K28Z010.datum997.root
  root1 := Elkies28.K28Z010.datum998.root
  root2 := Elkies28.K28Z010.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58414, by decide⟩ ⟨58415, by decide⟩ ⟨58416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143371) = [(58414, 2), (58415, 2), (58416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum997 (mem292 Elkies28.K28Z010.datum997 hm0) ⟨58414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum998 (mem292 Elkies28.K28Z010.datum998 hm1) ⟨58415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum999 (mem292 Elkies28.K28Z010.datum999 hm2) ⟨58416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143371

namespace Row143372
local instance : Fact (Nat.Prime 727877) := ⟨Elkies28.K28Z011.datum001.prime⟩
noncomputable def split : SplitData 727877 where
  t0 := Elkies28.K28Z011.datum001.translatedRoot
  t1 := Elkies28.K28Z011.datum002.translatedRoot
  t2 := Elkies28.K28Z011.datum003.translatedRoot
  exponent := Elkies28.K28Z011.datum001.exponent
  root0 := Elkies28.K28Z011.datum001.root
  root1 := Elkies28.K28Z011.datum002.root
  root2 := Elkies28.K28Z011.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58418, by decide⟩ ⟨58419, by decide⟩ ⟨58420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143372) = [(58418, 2), (58419, 2), (58420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum001 (mem292 Elkies28.K28Z011.datum001 hm0) ⟨58418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum002 (mem292 Elkies28.K28Z011.datum002 hm1) ⟨58419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum003 (mem292 Elkies28.K28Z011.datum003 hm2) ⟨58420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143372

namespace Row143373
local instance : Fact (Nat.Prime 727981) := ⟨Elkies28.K28Z011.datum007.prime⟩
noncomputable def split : SplitData 727981 where
  t0 := Elkies28.K28Z011.datum007.translatedRoot
  t1 := Elkies28.K28Z011.datum008.translatedRoot
  t2 := Elkies28.K28Z011.datum009.translatedRoot
  exponent := Elkies28.K28Z011.datum007.exponent
  root0 := Elkies28.K28Z011.datum007.root
  root1 := Elkies28.K28Z011.datum008.root
  root2 := Elkies28.K28Z011.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58424, by decide⟩ ⟨58425, by decide⟩ ⟨58426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143373) = [(58424, 2), (58425, 2), (58426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum007 (mem292 Elkies28.K28Z011.datum007 hm0) ⟨58424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum008 (mem292 Elkies28.K28Z011.datum008 hm1) ⟨58425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum009 (mem292 Elkies28.K28Z011.datum009 hm2) ⟨58426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143373

namespace Row143374
local instance : Fact (Nat.Prime 728191) := ⟨Elkies28.K28Z011.datum017.prime⟩
noncomputable def split : SplitData 728191 where
  t0 := Elkies28.K28Z011.datum017.translatedRoot
  t1 := Elkies28.K28Z011.datum018.translatedRoot
  t2 := Elkies28.K28Z011.datum019.translatedRoot
  exponent := Elkies28.K28Z011.datum017.exponent
  root0 := Elkies28.K28Z011.datum017.root
  root1 := Elkies28.K28Z011.datum018.root
  root2 := Elkies28.K28Z011.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58434, by decide⟩ ⟨58435, by decide⟩ ⟨58436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143374) = [(58434, 2), (58435, 2), (58436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum017 (mem292 Elkies28.K28Z011.datum017 hm0) ⟨58434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum018 (mem292 Elkies28.K28Z011.datum018 hm1) ⟨58435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum019 (mem292 Elkies28.K28Z011.datum019 hm2) ⟨58436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143374

namespace Row143375
local instance : Fact (Nat.Prime 728207) := ⟨Elkies28.K28Z011.datum020.prime⟩
noncomputable def split : SplitData 728207 where
  t0 := Elkies28.K28Z011.datum020.translatedRoot
  t1 := Elkies28.K28Z011.datum021.translatedRoot
  t2 := Elkies28.K28Z011.datum022.translatedRoot
  exponent := Elkies28.K28Z011.datum020.exponent
  root0 := Elkies28.K28Z011.datum020.root
  root1 := Elkies28.K28Z011.datum021.root
  root2 := Elkies28.K28Z011.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58437, by decide⟩ ⟨58438, by decide⟩ ⟨58439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143375) = [(58437, 2), (58438, 2), (58439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum020 (mem292 Elkies28.K28Z011.datum020 hm0) ⟨58437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum021 (mem292 Elkies28.K28Z011.datum021 hm1) ⟨58438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum022 (mem292 Elkies28.K28Z011.datum022 hm2) ⟨58439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143375

namespace Row143376
local instance : Fact (Nat.Prime 728293) := ⟨Elkies28.K28Z011.datum026.prime⟩
noncomputable def split : SplitData 728293 where
  t0 := Elkies28.K28Z011.datum026.translatedRoot
  t1 := Elkies28.K28Z011.datum027.translatedRoot
  t2 := Elkies28.K28Z011.datum028.translatedRoot
  exponent := Elkies28.K28Z011.datum026.exponent
  root0 := Elkies28.K28Z011.datum026.root
  root1 := Elkies28.K28Z011.datum027.root
  root2 := Elkies28.K28Z011.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58443, by decide⟩ ⟨58444, by decide⟩ ⟨58445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143376) = [(58443, 2), (58444, 2), (58445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum026 (mem292 Elkies28.K28Z011.datum026 hm0) ⟨58443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum027 (mem292 Elkies28.K28Z011.datum027 hm1) ⟨58444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum028 (mem292 Elkies28.K28Z011.datum028 hm2) ⟨58445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143376

namespace Row143377
local instance : Fact (Nat.Prime 728303) := ⟨Elkies28.K28Z011.datum029.prime⟩
noncomputable def split : SplitData 728303 where
  t0 := Elkies28.K28Z011.datum029.translatedRoot
  t1 := Elkies28.K28Z011.datum030.translatedRoot
  t2 := Elkies28.K28Z011.datum031.translatedRoot
  exponent := Elkies28.K28Z011.datum029.exponent
  root0 := Elkies28.K28Z011.datum029.root
  root1 := Elkies28.K28Z011.datum030.root
  root2 := Elkies28.K28Z011.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58446, by decide⟩ ⟨58447, by decide⟩ ⟨58448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143377) = [(58446, 2), (58447, 2), (58448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum029 (mem292 Elkies28.K28Z011.datum029 hm0) ⟨58446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum030 (mem292 Elkies28.K28Z011.datum030 hm1) ⟨58447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum031 (mem292 Elkies28.K28Z011.datum031 hm2) ⟨58448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143377

namespace Row143378
local instance : Fact (Nat.Prime 728627) := ⟨Elkies28.K28Z011.datum044.prime⟩
noncomputable def split : SplitData 728627 where
  t0 := Elkies28.K28Z011.datum044.translatedRoot
  t1 := Elkies28.K28Z011.datum045.translatedRoot
  t2 := Elkies28.K28Z011.datum046.translatedRoot
  exponent := Elkies28.K28Z011.datum044.exponent
  root0 := Elkies28.K28Z011.datum044.root
  root1 := Elkies28.K28Z011.datum045.root
  root2 := Elkies28.K28Z011.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58461, by decide⟩ ⟨58462, by decide⟩ ⟨58463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143378) = [(58461, 2), (58462, 2), (58463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum044 (mem292 Elkies28.K28Z011.datum044 hm0) ⟨58461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum045 (mem292 Elkies28.K28Z011.datum045 hm1) ⟨58462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum046 (mem292 Elkies28.K28Z011.datum046 hm2) ⟨58463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143378

namespace Row143379
local instance : Fact (Nat.Prime 728681) := ⟨Elkies28.K28Z011.datum050.prime⟩
noncomputable def split : SplitData 728681 where
  t0 := Elkies28.K28Z011.datum050.translatedRoot
  t1 := Elkies28.K28Z011.datum051.translatedRoot
  t2 := Elkies28.K28Z011.datum052.translatedRoot
  exponent := Elkies28.K28Z011.datum050.exponent
  root0 := Elkies28.K28Z011.datum050.root
  root1 := Elkies28.K28Z011.datum051.root
  root2 := Elkies28.K28Z011.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58467, by decide⟩ ⟨58468, by decide⟩ ⟨58469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143379) = [(58467, 2), (58468, 2), (58469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum050 (mem292 Elkies28.K28Z011.datum050 hm0) ⟨58467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum051 (mem292 Elkies28.K28Z011.datum051 hm1) ⟨58468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum052 (mem292 Elkies28.K28Z011.datum052 hm2) ⟨58469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143379

namespace Row143380
local instance : Fact (Nat.Prime 728723) := ⟨Elkies28.K28Z011.datum055.prime⟩
noncomputable def split : SplitData 728723 where
  t0 := Elkies28.K28Z011.datum055.translatedRoot
  t1 := Elkies28.K28Z011.datum056.translatedRoot
  t2 := Elkies28.K28Z011.datum057.translatedRoot
  exponent := Elkies28.K28Z011.datum055.exponent
  root0 := Elkies28.K28Z011.datum055.root
  root1 := Elkies28.K28Z011.datum056.root
  root2 := Elkies28.K28Z011.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58472, by decide⟩ ⟨58473, by decide⟩ ⟨58474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143380) = [(58472, 2), (58473, 2), (58474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum055 (mem292 Elkies28.K28Z011.datum055 hm0) ⟨58472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum056 (mem292 Elkies28.K28Z011.datum056 hm1) ⟨58473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum057 (mem292 Elkies28.K28Z011.datum057 hm2) ⟨58474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143380

namespace Row143381
local instance : Fact (Nat.Prime 728731) := ⟨Elkies28.K28Z011.datum059.prime⟩
noncomputable def split : SplitData 728731 where
  t0 := Elkies28.K28Z011.datum059.translatedRoot
  t1 := Elkies28.K28Z011.datum060.translatedRoot
  t2 := Elkies28.K28Z011.datum061.translatedRoot
  exponent := Elkies28.K28Z011.datum059.exponent
  root0 := Elkies28.K28Z011.datum059.root
  root1 := Elkies28.K28Z011.datum060.root
  root2 := Elkies28.K28Z011.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58476, by decide⟩ ⟨58477, by decide⟩ ⟨58478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143381) = [(58476, 2), (58477, 2), (58478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum059 (mem292 Elkies28.K28Z011.datum059 hm0) ⟨58476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum060 (mem292 Elkies28.K28Z011.datum060 hm1) ⟨58477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum061 (mem292 Elkies28.K28Z011.datum061 hm2) ⟨58478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143381

namespace Row143382
local instance : Fact (Nat.Prime 728771) := ⟨Elkies28.K28Z011.datum063.prime⟩
noncomputable def split : SplitData 728771 where
  t0 := Elkies28.K28Z011.datum063.translatedRoot
  t1 := Elkies28.K28Z011.datum064.translatedRoot
  t2 := Elkies28.K28Z011.datum065.translatedRoot
  exponent := Elkies28.K28Z011.datum063.exponent
  root0 := Elkies28.K28Z011.datum063.root
  root1 := Elkies28.K28Z011.datum064.root
  root2 := Elkies28.K28Z011.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58480, by decide⟩ ⟨58481, by decide⟩ ⟨58482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143382) = [(58480, 2), (58481, 2), (58482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum063 (mem292 Elkies28.K28Z011.datum063 hm0) ⟨58480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum064 (mem292 Elkies28.K28Z011.datum064 hm1) ⟨58481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum065 (mem292 Elkies28.K28Z011.datum065 hm2) ⟨58482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143382

namespace Row143383
local instance : Fact (Nat.Prime 728831) := ⟨Elkies28.K28Z011.datum067.prime⟩
noncomputable def split : SplitData 728831 where
  t0 := Elkies28.K28Z011.datum067.translatedRoot
  t1 := Elkies28.K28Z011.datum068.translatedRoot
  t2 := Elkies28.K28Z011.datum069.translatedRoot
  exponent := Elkies28.K28Z011.datum067.exponent
  root0 := Elkies28.K28Z011.datum067.root
  root1 := Elkies28.K28Z011.datum068.root
  root2 := Elkies28.K28Z011.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58484, by decide⟩ ⟨58485, by decide⟩ ⟨58486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143383) = [(58484, 2), (58485, 2), (58486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum067 (mem292 Elkies28.K28Z011.datum067 hm0) ⟨58484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum068 (mem292 Elkies28.K28Z011.datum068 hm1) ⟨58485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum069 (mem292 Elkies28.K28Z011.datum069 hm2) ⟨58486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143383

namespace Row143384
local instance : Fact (Nat.Prime 728839) := ⟨Elkies28.K28Z011.datum071.prime⟩
noncomputable def split : SplitData 728839 where
  t0 := Elkies28.K28Z011.datum071.translatedRoot
  t1 := Elkies28.K28Z011.datum072.translatedRoot
  t2 := Elkies28.K28Z011.datum073.translatedRoot
  exponent := Elkies28.K28Z011.datum071.exponent
  root0 := Elkies28.K28Z011.datum071.root
  root1 := Elkies28.K28Z011.datum072.root
  root2 := Elkies28.K28Z011.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58488, by decide⟩ ⟨58489, by decide⟩ ⟨58490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143384) = [(58488, 2), (58489, 2), (58490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum071 (mem292 Elkies28.K28Z011.datum071 hm0) ⟨58488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum072 (mem292 Elkies28.K28Z011.datum072 hm1) ⟨58489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum073 (mem292 Elkies28.K28Z011.datum073 hm2) ⟨58490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143384

namespace Row143385
local instance : Fact (Nat.Prime 728891) := ⟨Elkies28.K28Z011.datum076.prime⟩
noncomputable def split : SplitData 728891 where
  t0 := Elkies28.K28Z011.datum076.translatedRoot
  t1 := Elkies28.K28Z011.datum077.translatedRoot
  t2 := Elkies28.K28Z011.datum078.translatedRoot
  exponent := Elkies28.K28Z011.datum076.exponent
  root0 := Elkies28.K28Z011.datum076.root
  root1 := Elkies28.K28Z011.datum077.root
  root2 := Elkies28.K28Z011.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58493, by decide⟩ ⟨58494, by decide⟩ ⟨58495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143385) = [(58493, 2), (58494, 2), (58495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum076 (mem292 Elkies28.K28Z011.datum076 hm0) ⟨58493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum077 (mem292 Elkies28.K28Z011.datum077 hm1) ⟨58494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum078 (mem292 Elkies28.K28Z011.datum078 hm2) ⟨58495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143385

namespace Row143386
local instance : Fact (Nat.Prime 728921) := ⟨Elkies28.K28Z011.datum079.prime⟩
noncomputable def split : SplitData 728921 where
  t0 := Elkies28.K28Z011.datum079.translatedRoot
  t1 := Elkies28.K28Z011.datum080.translatedRoot
  t2 := Elkies28.K28Z011.datum081.translatedRoot
  exponent := Elkies28.K28Z011.datum079.exponent
  root0 := Elkies28.K28Z011.datum079.root
  root1 := Elkies28.K28Z011.datum080.root
  root2 := Elkies28.K28Z011.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58496, by decide⟩ ⟨58497, by decide⟩ ⟨58498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143386) = [(58496, 2), (58497, 2), (58498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum079 (mem292 Elkies28.K28Z011.datum079 hm0) ⟨58496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum080 (mem292 Elkies28.K28Z011.datum080 hm1) ⟨58497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum081 (mem292 Elkies28.K28Z011.datum081 hm2) ⟨58498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143386

namespace Row143387
local instance : Fact (Nat.Prime 728993) := ⟨Elkies28.K28Z011.datum086.prime⟩
noncomputable def split : SplitData 728993 where
  t0 := Elkies28.K28Z011.datum086.translatedRoot
  t1 := Elkies28.K28Z011.datum087.translatedRoot
  t2 := Elkies28.K28Z011.datum088.translatedRoot
  exponent := Elkies28.K28Z011.datum086.exponent
  root0 := Elkies28.K28Z011.datum086.root
  root1 := Elkies28.K28Z011.datum087.root
  root2 := Elkies28.K28Z011.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58503, by decide⟩ ⟨58504, by decide⟩ ⟨58505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143387) = [(58503, 2), (58504, 2), (58505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum086 (mem292 Elkies28.K28Z011.datum086 hm0) ⟨58503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum087 (mem292 Elkies28.K28Z011.datum087 hm1) ⟨58504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum088 (mem292 Elkies28.K28Z011.datum088 hm2) ⟨58505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143387

namespace Row143388
local instance : Fact (Nat.Prime 729139) := ⟨Elkies28.K28Z011.datum094.prime⟩
noncomputable def split : SplitData 729139 where
  t0 := Elkies28.K28Z011.datum094.translatedRoot
  t1 := Elkies28.K28Z011.datum095.translatedRoot
  t2 := Elkies28.K28Z011.datum096.translatedRoot
  exponent := Elkies28.K28Z011.datum094.exponent
  root0 := Elkies28.K28Z011.datum094.root
  root1 := Elkies28.K28Z011.datum095.root
  root2 := Elkies28.K28Z011.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58511, by decide⟩ ⟨58512, by decide⟩ ⟨58513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143388) = [(58511, 2), (58512, 2), (58513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum094 (mem292 Elkies28.K28Z011.datum094 hm0) ⟨58511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum095 (mem292 Elkies28.K28Z011.datum095 hm1) ⟨58512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum096 (mem292 Elkies28.K28Z011.datum096 hm2) ⟨58513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143388

namespace Row143389
local instance : Fact (Nat.Prime 729271) := ⟨Elkies28.K28Z011.datum101.prime⟩
noncomputable def split : SplitData 729271 where
  t0 := Elkies28.K28Z011.datum101.translatedRoot
  t1 := Elkies28.K28Z011.datum102.translatedRoot
  t2 := Elkies28.K28Z011.datum103.translatedRoot
  exponent := Elkies28.K28Z011.datum101.exponent
  root0 := Elkies28.K28Z011.datum101.root
  root1 := Elkies28.K28Z011.datum102.root
  root2 := Elkies28.K28Z011.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58518, by decide⟩ ⟨58519, by decide⟩ ⟨58520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143389) = [(58518, 2), (58519, 2), (58520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum101 (mem292 Elkies28.K28Z011.datum101 hm0) ⟨58518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum102 (mem292 Elkies28.K28Z011.datum102 hm1) ⟨58519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum103 (mem292 Elkies28.K28Z011.datum103 hm2) ⟨58520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143389

namespace Row143390
local instance : Fact (Nat.Prime 729329) := ⟨Elkies28.K28Z011.datum105.prime⟩
noncomputable def split : SplitData 729329 where
  t0 := Elkies28.K28Z011.datum105.translatedRoot
  t1 := Elkies28.K28Z011.datum106.translatedRoot
  t2 := Elkies28.K28Z011.datum107.translatedRoot
  exponent := Elkies28.K28Z011.datum105.exponent
  root0 := Elkies28.K28Z011.datum105.root
  root1 := Elkies28.K28Z011.datum106.root
  root2 := Elkies28.K28Z011.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58522, by decide⟩ ⟨58523, by decide⟩ ⟨58524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143390) = [(58522, 2), (58523, 2), (58524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum105 (mem292 Elkies28.K28Z011.datum105 hm0) ⟨58522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum106 (mem292 Elkies28.K28Z011.datum106 hm1) ⟨58523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum107 (mem292 Elkies28.K28Z011.datum107 hm2) ⟨58524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143390

namespace Row143391
local instance : Fact (Nat.Prime 729371) := ⟨Elkies28.K28Z011.datum111.prime⟩
noncomputable def split : SplitData 729371 where
  t0 := Elkies28.K28Z011.datum111.translatedRoot
  t1 := Elkies28.K28Z011.datum112.translatedRoot
  t2 := Elkies28.K28Z011.datum113.translatedRoot
  exponent := Elkies28.K28Z011.datum111.exponent
  root0 := Elkies28.K28Z011.datum111.root
  root1 := Elkies28.K28Z011.datum112.root
  root2 := Elkies28.K28Z011.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58528, by decide⟩ ⟨58529, by decide⟩ ⟨58530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143391) = [(58528, 2), (58529, 2), (58530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum111 (mem292 Elkies28.K28Z011.datum111 hm0) ⟨58528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum112 (mem292 Elkies28.K28Z011.datum112 hm1) ⟨58529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum113 (mem292 Elkies28.K28Z011.datum113 hm2) ⟨58530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143391

namespace Row143392
local instance : Fact (Nat.Prime 729373) := ⟨Elkies28.K28Z011.datum114.prime⟩
noncomputable def split : SplitData 729373 where
  t0 := Elkies28.K28Z011.datum114.translatedRoot
  t1 := Elkies28.K28Z011.datum115.translatedRoot
  t2 := Elkies28.K28Z011.datum116.translatedRoot
  exponent := Elkies28.K28Z011.datum114.exponent
  root0 := Elkies28.K28Z011.datum114.root
  root1 := Elkies28.K28Z011.datum115.root
  root2 := Elkies28.K28Z011.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58531, by decide⟩ ⟨58532, by decide⟩ ⟨58533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143392) = [(58531, 2), (58532, 2), (58533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum114 (mem292 Elkies28.K28Z011.datum114 hm0) ⟨58531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum115 (mem292 Elkies28.K28Z011.datum115 hm1) ⟨58532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum116 (mem292 Elkies28.K28Z011.datum116 hm2) ⟨58533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143392

namespace Row143393
local instance : Fact (Nat.Prime 729473) := ⟨Elkies28.K28Z011.datum122.prime⟩
noncomputable def split : SplitData 729473 where
  t0 := Elkies28.K28Z011.datum122.translatedRoot
  t1 := Elkies28.K28Z011.datum123.translatedRoot
  t2 := Elkies28.K28Z011.datum124.translatedRoot
  exponent := Elkies28.K28Z011.datum122.exponent
  root0 := Elkies28.K28Z011.datum122.root
  root1 := Elkies28.K28Z011.datum123.root
  root2 := Elkies28.K28Z011.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58539, by decide⟩ ⟨58540, by decide⟩ ⟨58541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143393) = [(58539, 2), (58540, 2), (58541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum122 (mem292 Elkies28.K28Z011.datum122 hm0) ⟨58539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum123 (mem292 Elkies28.K28Z011.datum123 hm1) ⟨58540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum124 (mem292 Elkies28.K28Z011.datum124 hm2) ⟨58541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143393

namespace Row143394
local instance : Fact (Nat.Prime 729493) := ⟨Elkies28.K28Z011.datum125.prime⟩
noncomputable def split : SplitData 729493 where
  t0 := Elkies28.K28Z011.datum125.translatedRoot
  t1 := Elkies28.K28Z011.datum126.translatedRoot
  t2 := Elkies28.K28Z011.datum127.translatedRoot
  exponent := Elkies28.K28Z011.datum125.exponent
  root0 := Elkies28.K28Z011.datum125.root
  root1 := Elkies28.K28Z011.datum126.root
  root2 := Elkies28.K28Z011.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58542, by decide⟩ ⟨58543, by decide⟩ ⟨58544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143394) = [(58542, 2), (58543, 2), (58544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum125 (mem292 Elkies28.K28Z011.datum125 hm0) ⟨58542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum126 (mem292 Elkies28.K28Z011.datum126 hm1) ⟨58543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum127 (mem292 Elkies28.K28Z011.datum127 hm2) ⟨58544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143394

namespace Row143395
local instance : Fact (Nat.Prime 729587) := ⟨Elkies28.K28Z011.datum134.prime⟩
noncomputable def split : SplitData 729587 where
  t0 := Elkies28.K28Z011.datum134.translatedRoot
  t1 := Elkies28.K28Z011.datum135.translatedRoot
  t2 := Elkies28.K28Z011.datum136.translatedRoot
  exponent := Elkies28.K28Z011.datum134.exponent
  root0 := Elkies28.K28Z011.datum134.root
  root1 := Elkies28.K28Z011.datum135.root
  root2 := Elkies28.K28Z011.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58551, by decide⟩ ⟨58552, by decide⟩ ⟨58553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143395) = [(58551, 2), (58552, 2), (58553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum134 (mem292 Elkies28.K28Z011.datum134 hm0) ⟨58551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum135 (mem292 Elkies28.K28Z011.datum135 hm1) ⟨58552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum136 (mem292 Elkies28.K28Z011.datum136 hm2) ⟨58553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143395

namespace Row143396
local instance : Fact (Nat.Prime 729607) := ⟨Elkies28.K28Z011.datum138.prime⟩
noncomputable def split : SplitData 729607 where
  t0 := Elkies28.K28Z011.datum138.translatedRoot
  t1 := Elkies28.K28Z011.datum139.translatedRoot
  t2 := Elkies28.K28Z011.datum140.translatedRoot
  exponent := Elkies28.K28Z011.datum138.exponent
  root0 := Elkies28.K28Z011.datum138.root
  root1 := Elkies28.K28Z011.datum139.root
  root2 := Elkies28.K28Z011.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58555, by decide⟩ ⟨58556, by decide⟩ ⟨58557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143396) = [(58555, 2), (58556, 2), (58557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum138 (mem292 Elkies28.K28Z011.datum138 hm0) ⟨58555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum139 (mem292 Elkies28.K28Z011.datum139 hm1) ⟨58556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum140 (mem292 Elkies28.K28Z011.datum140 hm2) ⟨58557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143396

namespace Row143397
local instance : Fact (Nat.Prime 729649) := ⟨Elkies28.K28Z011.datum144.prime⟩
noncomputable def split : SplitData 729649 where
  t0 := Elkies28.K28Z011.datum144.translatedRoot
  t1 := Elkies28.K28Z011.datum145.translatedRoot
  t2 := Elkies28.K28Z011.datum146.translatedRoot
  exponent := Elkies28.K28Z011.datum144.exponent
  root0 := Elkies28.K28Z011.datum144.root
  root1 := Elkies28.K28Z011.datum145.root
  root2 := Elkies28.K28Z011.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58561, by decide⟩ ⟨58562, by decide⟩ ⟨58563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143397) = [(58561, 2), (58562, 2), (58563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum144 (mem292 Elkies28.K28Z011.datum144 hm0) ⟨58561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum145 (mem292 Elkies28.K28Z011.datum145 hm1) ⟨58562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum146 (mem292 Elkies28.K28Z011.datum146 hm2) ⟨58563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143397

namespace Row143398
local instance : Fact (Nat.Prime 729713) := ⟨Elkies28.K28Z011.datum149.prime⟩
noncomputable def split : SplitData 729713 where
  t0 := Elkies28.K28Z011.datum149.translatedRoot
  t1 := Elkies28.K28Z011.datum150.translatedRoot
  t2 := Elkies28.K28Z011.datum151.translatedRoot
  exponent := Elkies28.K28Z011.datum149.exponent
  root0 := Elkies28.K28Z011.datum149.root
  root1 := Elkies28.K28Z011.datum150.root
  root2 := Elkies28.K28Z011.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58566, by decide⟩ ⟨58567, by decide⟩ ⟨58568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143398) = [(58566, 2), (58567, 2), (58568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum149 (mem292 Elkies28.K28Z011.datum149 hm0) ⟨58566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum150 (mem292 Elkies28.K28Z011.datum150 hm1) ⟨58567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum151 (mem292 Elkies28.K28Z011.datum151 hm2) ⟨58568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143398

namespace Row143399
local instance : Fact (Nat.Prime 729851) := ⟨Elkies28.K28Z011.datum156.prime⟩
noncomputable def split : SplitData 729851 where
  t0 := Elkies28.K28Z011.datum156.translatedRoot
  t1 := Elkies28.K28Z011.datum157.translatedRoot
  t2 := Elkies28.K28Z011.datum158.translatedRoot
  exponent := Elkies28.K28Z011.datum156.exponent
  root0 := Elkies28.K28Z011.datum156.root
  root1 := Elkies28.K28Z011.datum157.root
  root2 := Elkies28.K28Z011.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58573, by decide⟩ ⟨58574, by decide⟩ ⟨58575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143399) = [(58573, 2), (58574, 2), (58575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ Elkies28.K28C292.rawData := by simp [Elkies28.K28C292.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum156 (mem292 Elkies28.K28Z011.datum156 hm0) ⟨58573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum157 (mem292 Elkies28.K28Z011.datum157 hm1) ⟨58574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum158 (mem292 Elkies28.K28Z011.datum158 hm2) ⟨58575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143399

namespace Row143400
local instance : Fact (Nat.Prime 730589) := ⟨Elkies28.K28Z011.datum184.prime⟩
noncomputable def split : SplitData 730589 where
  t0 := Elkies28.K28Z011.datum184.translatedRoot
  t1 := Elkies28.K28Z011.datum185.translatedRoot
  t2 := Elkies28.K28Z011.datum186.translatedRoot
  exponent := Elkies28.K28Z011.datum184.exponent
  root0 := Elkies28.K28Z011.datum184.root
  root1 := Elkies28.K28Z011.datum185.root
  root2 := Elkies28.K28Z011.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58601, by decide⟩ ⟨58602, by decide⟩ ⟨58603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143400) = [(58601, 2), (58602, 2), (58603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum184 (mem293 Elkies28.K28Z011.datum184 hm0) ⟨58601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum185 (mem293 Elkies28.K28Z011.datum185 hm1) ⟨58602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum186 (mem293 Elkies28.K28Z011.datum186 hm2) ⟨58603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143400

namespace Row143401
local instance : Fact (Nat.Prime 730603) := ⟨Elkies28.K28Z011.datum188.prime⟩
noncomputable def split : SplitData 730603 where
  t0 := Elkies28.K28Z011.datum188.translatedRoot
  t1 := Elkies28.K28Z011.datum189.translatedRoot
  t2 := Elkies28.K28Z011.datum190.translatedRoot
  exponent := Elkies28.K28Z011.datum188.exponent
  root0 := Elkies28.K28Z011.datum188.root
  root1 := Elkies28.K28Z011.datum189.root
  root2 := Elkies28.K28Z011.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58605, by decide⟩ ⟨58606, by decide⟩ ⟨58607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143401) = [(58605, 2), (58606, 2), (58607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum188 (mem293 Elkies28.K28Z011.datum188 hm0) ⟨58605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum189 (mem293 Elkies28.K28Z011.datum189 hm1) ⟨58606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum190 (mem293 Elkies28.K28Z011.datum190 hm2) ⟨58607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143401

namespace Row143402
local instance : Fact (Nat.Prime 730633) := ⟨Elkies28.K28Z011.datum191.prime⟩
noncomputable def split : SplitData 730633 where
  t0 := Elkies28.K28Z011.datum191.translatedRoot
  t1 := Elkies28.K28Z011.datum192.translatedRoot
  t2 := Elkies28.K28Z011.datum193.translatedRoot
  exponent := Elkies28.K28Z011.datum191.exponent
  root0 := Elkies28.K28Z011.datum191.root
  root1 := Elkies28.K28Z011.datum192.root
  root2 := Elkies28.K28Z011.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58608, by decide⟩ ⟨58609, by decide⟩ ⟨58610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143402) = [(58608, 2), (58609, 2), (58610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum191 (mem293 Elkies28.K28Z011.datum191 hm0) ⟨58608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum192 (mem293 Elkies28.K28Z011.datum192 hm1) ⟨58609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum193 (mem293 Elkies28.K28Z011.datum193 hm2) ⟨58610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143402

namespace Row143403
local instance : Fact (Nat.Prime 730727) := ⟨Elkies28.K28Z011.datum197.prime⟩
noncomputable def split : SplitData 730727 where
  t0 := Elkies28.K28Z011.datum197.translatedRoot
  t1 := Elkies28.K28Z011.datum198.translatedRoot
  t2 := Elkies28.K28Z011.datum199.translatedRoot
  exponent := Elkies28.K28Z011.datum197.exponent
  root0 := Elkies28.K28Z011.datum197.root
  root1 := Elkies28.K28Z011.datum198.root
  root2 := Elkies28.K28Z011.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58614, by decide⟩ ⟨58615, by decide⟩ ⟨58616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143403) = [(58614, 2), (58615, 2), (58616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum197 (mem293 Elkies28.K28Z011.datum197 hm0) ⟨58614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum198 (mem293 Elkies28.K28Z011.datum198 hm1) ⟨58615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum199 (mem293 Elkies28.K28Z011.datum199 hm2) ⟨58616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143403

namespace Row143404
local instance : Fact (Nat.Prime 730777) := ⟨Elkies28.K28Z011.datum202.prime⟩
noncomputable def split : SplitData 730777 where
  t0 := Elkies28.K28Z011.datum202.translatedRoot
  t1 := Elkies28.K28Z011.datum203.translatedRoot
  t2 := Elkies28.K28Z011.datum204.translatedRoot
  exponent := Elkies28.K28Z011.datum202.exponent
  root0 := Elkies28.K28Z011.datum202.root
  root1 := Elkies28.K28Z011.datum203.root
  root2 := Elkies28.K28Z011.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58619, by decide⟩ ⟨58620, by decide⟩ ⟨58621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143404) = [(58619, 2), (58620, 2), (58621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum202 (mem293 Elkies28.K28Z011.datum202 hm0) ⟨58619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum203 (mem293 Elkies28.K28Z011.datum203 hm1) ⟨58620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum204 (mem293 Elkies28.K28Z011.datum204 hm2) ⟨58621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143404

namespace Row143405
local instance : Fact (Nat.Prime 730783) := ⟨Elkies28.K28Z011.datum205.prime⟩
noncomputable def split : SplitData 730783 where
  t0 := Elkies28.K28Z011.datum205.translatedRoot
  t1 := Elkies28.K28Z011.datum206.translatedRoot
  t2 := Elkies28.K28Z011.datum207.translatedRoot
  exponent := Elkies28.K28Z011.datum205.exponent
  root0 := Elkies28.K28Z011.datum205.root
  root1 := Elkies28.K28Z011.datum206.root
  root2 := Elkies28.K28Z011.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58622, by decide⟩ ⟨58623, by decide⟩ ⟨58624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143405) = [(58622, 2), (58623, 2), (58624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum205 (mem293 Elkies28.K28Z011.datum205 hm0) ⟨58622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum206 (mem293 Elkies28.K28Z011.datum206 hm1) ⟨58623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum207 (mem293 Elkies28.K28Z011.datum207 hm2) ⟨58624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143405

namespace Row143406
local instance : Fact (Nat.Prime 730889) := ⟨Elkies28.K28Z011.datum212.prime⟩
noncomputable def split : SplitData 730889 where
  t0 := Elkies28.K28Z011.datum212.translatedRoot
  t1 := Elkies28.K28Z011.datum213.translatedRoot
  t2 := Elkies28.K28Z011.datum214.translatedRoot
  exponent := Elkies28.K28Z011.datum212.exponent
  root0 := Elkies28.K28Z011.datum212.root
  root1 := Elkies28.K28Z011.datum213.root
  root2 := Elkies28.K28Z011.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58629, by decide⟩ ⟨58630, by decide⟩ ⟨58631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143406) = [(58629, 2), (58630, 2), (58631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum212 (mem293 Elkies28.K28Z011.datum212 hm0) ⟨58629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum213 (mem293 Elkies28.K28Z011.datum213 hm1) ⟨58630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum214 (mem293 Elkies28.K28Z011.datum214 hm2) ⟨58631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143406

namespace Row143407
local instance : Fact (Nat.Prime 730913) := ⟨Elkies28.K28Z011.datum217.prime⟩
noncomputable def split : SplitData 730913 where
  t0 := Elkies28.K28Z011.datum217.translatedRoot
  t1 := Elkies28.K28Z011.datum218.translatedRoot
  t2 := Elkies28.K28Z011.datum219.translatedRoot
  exponent := Elkies28.K28Z011.datum217.exponent
  root0 := Elkies28.K28Z011.datum217.root
  root1 := Elkies28.K28Z011.datum218.root
  root2 := Elkies28.K28Z011.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58634, by decide⟩ ⟨58635, by decide⟩ ⟨58636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143407) = [(58634, 2), (58635, 2), (58636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum217 (mem293 Elkies28.K28Z011.datum217 hm0) ⟨58634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum218 (mem293 Elkies28.K28Z011.datum218 hm1) ⟨58635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum219 (mem293 Elkies28.K28Z011.datum219 hm2) ⟨58636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143407

namespace Row143408
local instance : Fact (Nat.Prime 730973) := ⟨Elkies28.K28Z011.datum222.prime⟩
noncomputable def split : SplitData 730973 where
  t0 := Elkies28.K28Z011.datum222.translatedRoot
  t1 := Elkies28.K28Z011.datum223.translatedRoot
  t2 := Elkies28.K28Z011.datum224.translatedRoot
  exponent := Elkies28.K28Z011.datum222.exponent
  root0 := Elkies28.K28Z011.datum222.root
  root1 := Elkies28.K28Z011.datum223.root
  root2 := Elkies28.K28Z011.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58639, by decide⟩ ⟨58640, by decide⟩ ⟨58641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143408) = [(58639, 2), (58640, 2), (58641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum222 (mem293 Elkies28.K28Z011.datum222 hm0) ⟨58639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum223 (mem293 Elkies28.K28Z011.datum223 hm1) ⟨58640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum224 (mem293 Elkies28.K28Z011.datum224 hm2) ⟨58641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143408

namespace Row143409
local instance : Fact (Nat.Prime 731033) := ⟨Elkies28.K28Z011.datum226.prime⟩
noncomputable def split : SplitData 731033 where
  t0 := Elkies28.K28Z011.datum226.translatedRoot
  t1 := Elkies28.K28Z011.datum227.translatedRoot
  t2 := Elkies28.K28Z011.datum228.translatedRoot
  exponent := Elkies28.K28Z011.datum226.exponent
  root0 := Elkies28.K28Z011.datum226.root
  root1 := Elkies28.K28Z011.datum227.root
  root2 := Elkies28.K28Z011.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58643, by decide⟩ ⟨58644, by decide⟩ ⟨58645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143409) = [(58643, 2), (58644, 2), (58645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum226 (mem293 Elkies28.K28Z011.datum226 hm0) ⟨58643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum227 (mem293 Elkies28.K28Z011.datum227 hm1) ⟨58644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum228 (mem293 Elkies28.K28Z011.datum228 hm2) ⟨58645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143409

namespace Row143410
local instance : Fact (Nat.Prime 731041) := ⟨Elkies28.K28Z011.datum229.prime⟩
noncomputable def split : SplitData 731041 where
  t0 := Elkies28.K28Z011.datum229.translatedRoot
  t1 := Elkies28.K28Z011.datum230.translatedRoot
  t2 := Elkies28.K28Z011.datum231.translatedRoot
  exponent := Elkies28.K28Z011.datum229.exponent
  root0 := Elkies28.K28Z011.datum229.root
  root1 := Elkies28.K28Z011.datum230.root
  root2 := Elkies28.K28Z011.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58646, by decide⟩ ⟨58647, by decide⟩ ⟨58648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143410) = [(58646, 2), (58647, 2), (58648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum229 (mem293 Elkies28.K28Z011.datum229 hm0) ⟨58646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum230 (mem293 Elkies28.K28Z011.datum230 hm1) ⟨58647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum231 (mem293 Elkies28.K28Z011.datum231 hm2) ⟨58648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143410

namespace Row143411
local instance : Fact (Nat.Prime 731047) := ⟨Elkies28.K28Z011.datum232.prime⟩
noncomputable def split : SplitData 731047 where
  t0 := Elkies28.K28Z011.datum232.translatedRoot
  t1 := Elkies28.K28Z011.datum233.translatedRoot
  t2 := Elkies28.K28Z011.datum234.translatedRoot
  exponent := Elkies28.K28Z011.datum232.exponent
  root0 := Elkies28.K28Z011.datum232.root
  root1 := Elkies28.K28Z011.datum233.root
  root2 := Elkies28.K28Z011.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58649, by decide⟩ ⟨58650, by decide⟩ ⟨58651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143411) = [(58649, 2), (58650, 2), (58651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum232 (mem293 Elkies28.K28Z011.datum232 hm0) ⟨58649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum233 (mem293 Elkies28.K28Z011.datum233 hm1) ⟨58650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum234 (mem293 Elkies28.K28Z011.datum234 hm2) ⟨58651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143411

namespace Row143412
local instance : Fact (Nat.Prime 731057) := ⟨Elkies28.K28Z011.datum236.prime⟩
noncomputable def split : SplitData 731057 where
  t0 := Elkies28.K28Z011.datum236.translatedRoot
  t1 := Elkies28.K28Z011.datum237.translatedRoot
  t2 := Elkies28.K28Z011.datum238.translatedRoot
  exponent := Elkies28.K28Z011.datum236.exponent
  root0 := Elkies28.K28Z011.datum236.root
  root1 := Elkies28.K28Z011.datum237.root
  root2 := Elkies28.K28Z011.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58653, by decide⟩ ⟨58654, by decide⟩ ⟨58655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143412) = [(58653, 2), (58654, 2), (58655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum236 (mem293 Elkies28.K28Z011.datum236 hm0) ⟨58653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum237 (mem293 Elkies28.K28Z011.datum237 hm1) ⟨58654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum238 (mem293 Elkies28.K28Z011.datum238 hm2) ⟨58655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143412

namespace Row143413
local instance : Fact (Nat.Prime 731117) := ⟨Elkies28.K28Z011.datum239.prime⟩
noncomputable def split : SplitData 731117 where
  t0 := Elkies28.K28Z011.datum239.translatedRoot
  t1 := Elkies28.K28Z011.datum240.translatedRoot
  t2 := Elkies28.K28Z011.datum241.translatedRoot
  exponent := Elkies28.K28Z011.datum239.exponent
  root0 := Elkies28.K28Z011.datum239.root
  root1 := Elkies28.K28Z011.datum240.root
  root2 := Elkies28.K28Z011.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58656, by decide⟩ ⟨58657, by decide⟩ ⟨58658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143413) = [(58656, 2), (58657, 2), (58658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum239 (mem293 Elkies28.K28Z011.datum239 hm0) ⟨58656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum240 (mem293 Elkies28.K28Z011.datum240 hm1) ⟨58657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum241 (mem293 Elkies28.K28Z011.datum241 hm2) ⟨58658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143413

namespace Row143414
local instance : Fact (Nat.Prime 731219) := ⟨Elkies28.K28Z011.datum245.prime⟩
noncomputable def split : SplitData 731219 where
  t0 := Elkies28.K28Z011.datum245.translatedRoot
  t1 := Elkies28.K28Z011.datum246.translatedRoot
  t2 := Elkies28.K28Z011.datum247.translatedRoot
  exponent := Elkies28.K28Z011.datum245.exponent
  root0 := Elkies28.K28Z011.datum245.root
  root1 := Elkies28.K28Z011.datum246.root
  root2 := Elkies28.K28Z011.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58662, by decide⟩ ⟨58663, by decide⟩ ⟨58664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143414) = [(58662, 2), (58663, 2), (58664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum245 (mem293 Elkies28.K28Z011.datum245 hm0) ⟨58662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum246 (mem293 Elkies28.K28Z011.datum246 hm1) ⟨58663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum247 (mem293 Elkies28.K28Z011.datum247 hm2) ⟨58664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143414

namespace Row143415
local instance : Fact (Nat.Prime 731257) := ⟨Elkies28.K28Z011.datum250.prime⟩
noncomputable def split : SplitData 731257 where
  t0 := Elkies28.K28Z011.datum250.translatedRoot
  t1 := Elkies28.K28Z011.datum251.translatedRoot
  t2 := Elkies28.K28Z011.datum252.translatedRoot
  exponent := Elkies28.K28Z011.datum250.exponent
  root0 := Elkies28.K28Z011.datum250.root
  root1 := Elkies28.K28Z011.datum251.root
  root2 := Elkies28.K28Z011.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58667, by decide⟩ ⟨58668, by decide⟩ ⟨58669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143415) = [(58667, 2), (58668, 2), (58669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum250 (mem293 Elkies28.K28Z011.datum250 hm0) ⟨58667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum251 (mem293 Elkies28.K28Z011.datum251 hm1) ⟨58668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum252 (mem293 Elkies28.K28Z011.datum252 hm2) ⟨58669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143415

namespace Row143416
local instance : Fact (Nat.Prime 731389) := ⟨Elkies28.K28Z011.datum259.prime⟩
noncomputable def split : SplitData 731389 where
  t0 := Elkies28.K28Z011.datum259.translatedRoot
  t1 := Elkies28.K28Z011.datum260.translatedRoot
  t2 := Elkies28.K28Z011.datum261.translatedRoot
  exponent := Elkies28.K28Z011.datum259.exponent
  root0 := Elkies28.K28Z011.datum259.root
  root1 := Elkies28.K28Z011.datum260.root
  root2 := Elkies28.K28Z011.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58676, by decide⟩ ⟨58677, by decide⟩ ⟨58678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143416) = [(58676, 2), (58677, 2), (58678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum259 (mem293 Elkies28.K28Z011.datum259 hm0) ⟨58676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum260 (mem293 Elkies28.K28Z011.datum260 hm1) ⟨58677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum261 (mem293 Elkies28.K28Z011.datum261 hm2) ⟨58678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143416

namespace Row143417
local instance : Fact (Nat.Prime 731413) := ⟨Elkies28.K28Z011.datum262.prime⟩
noncomputable def split : SplitData 731413 where
  t0 := Elkies28.K28Z011.datum262.translatedRoot
  t1 := Elkies28.K28Z011.datum263.translatedRoot
  t2 := Elkies28.K28Z011.datum264.translatedRoot
  exponent := Elkies28.K28Z011.datum262.exponent
  root0 := Elkies28.K28Z011.datum262.root
  root1 := Elkies28.K28Z011.datum263.root
  root2 := Elkies28.K28Z011.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58679, by decide⟩ ⟨58680, by decide⟩ ⟨58681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143417) = [(58679, 2), (58680, 2), (58681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum262 (mem293 Elkies28.K28Z011.datum262 hm0) ⟨58679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum263 (mem293 Elkies28.K28Z011.datum263 hm1) ⟨58680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum264 (mem293 Elkies28.K28Z011.datum264 hm2) ⟨58681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143417

namespace Row143418
local instance : Fact (Nat.Prime 731509) := ⟨Elkies28.K28Z011.datum269.prime⟩
noncomputable def split : SplitData 731509 where
  t0 := Elkies28.K28Z011.datum269.translatedRoot
  t1 := Elkies28.K28Z011.datum270.translatedRoot
  t2 := Elkies28.K28Z011.datum271.translatedRoot
  exponent := Elkies28.K28Z011.datum269.exponent
  root0 := Elkies28.K28Z011.datum269.root
  root1 := Elkies28.K28Z011.datum270.root
  root2 := Elkies28.K28Z011.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58686, by decide⟩ ⟨58687, by decide⟩ ⟨58688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143418) = [(58686, 2), (58687, 2), (58688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum269 (mem293 Elkies28.K28Z011.datum269 hm0) ⟨58686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum270 (mem293 Elkies28.K28Z011.datum270 hm1) ⟨58687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum271 (mem293 Elkies28.K28Z011.datum271 hm2) ⟨58688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143418

namespace Row143419
local instance : Fact (Nat.Prime 731683) := ⟨Elkies28.K28Z011.datum279.prime⟩
noncomputable def split : SplitData 731683 where
  t0 := Elkies28.K28Z011.datum279.translatedRoot
  t1 := Elkies28.K28Z011.datum280.translatedRoot
  t2 := Elkies28.K28Z011.datum281.translatedRoot
  exponent := Elkies28.K28Z011.datum279.exponent
  root0 := Elkies28.K28Z011.datum279.root
  root1 := Elkies28.K28Z011.datum280.root
  root2 := Elkies28.K28Z011.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58696, by decide⟩ ⟨58697, by decide⟩ ⟨58698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143419) = [(58696, 2), (58697, 2), (58698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum279 (mem293 Elkies28.K28Z011.datum279 hm0) ⟨58696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum280 (mem293 Elkies28.K28Z011.datum280 hm1) ⟨58697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum281 (mem293 Elkies28.K28Z011.datum281 hm2) ⟨58698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143419

namespace Row143420
local instance : Fact (Nat.Prime 731807) := ⟨Elkies28.K28Z011.datum288.prime⟩
noncomputable def split : SplitData 731807 where
  t0 := Elkies28.K28Z011.datum288.translatedRoot
  t1 := Elkies28.K28Z011.datum289.translatedRoot
  t2 := Elkies28.K28Z011.datum290.translatedRoot
  exponent := Elkies28.K28Z011.datum288.exponent
  root0 := Elkies28.K28Z011.datum288.root
  root1 := Elkies28.K28Z011.datum289.root
  root2 := Elkies28.K28Z011.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58705, by decide⟩ ⟨58706, by decide⟩ ⟨58707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143420) = [(58705, 2), (58706, 2), (58707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum288 (mem293 Elkies28.K28Z011.datum288 hm0) ⟨58705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum289 (mem293 Elkies28.K28Z011.datum289 hm1) ⟨58706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum290 (mem293 Elkies28.K28Z011.datum290 hm2) ⟨58707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143420

namespace Row143421
local instance : Fact (Nat.Prime 731893) := ⟨Elkies28.K28Z011.datum295.prime⟩
noncomputable def split : SplitData 731893 where
  t0 := Elkies28.K28Z011.datum295.translatedRoot
  t1 := Elkies28.K28Z011.datum296.translatedRoot
  t2 := Elkies28.K28Z011.datum297.translatedRoot
  exponent := Elkies28.K28Z011.datum295.exponent
  root0 := Elkies28.K28Z011.datum295.root
  root1 := Elkies28.K28Z011.datum296.root
  root2 := Elkies28.K28Z011.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58712, by decide⟩ ⟨58713, by decide⟩ ⟨58714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143421) = [(58712, 2), (58713, 2), (58714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum295 (mem293 Elkies28.K28Z011.datum295 hm0) ⟨58712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum296 (mem293 Elkies28.K28Z011.datum296 hm1) ⟨58713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum297 (mem293 Elkies28.K28Z011.datum297 hm2) ⟨58714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143421

namespace Row143422
local instance : Fact (Nat.Prime 731909) := ⟨Elkies28.K28Z011.datum298.prime⟩
noncomputable def split : SplitData 731909 where
  t0 := Elkies28.K28Z011.datum298.translatedRoot
  t1 := Elkies28.K28Z011.datum299.translatedRoot
  t2 := Elkies28.K28Z011.datum300.translatedRoot
  exponent := Elkies28.K28Z011.datum298.exponent
  root0 := Elkies28.K28Z011.datum298.root
  root1 := Elkies28.K28Z011.datum299.root
  root2 := Elkies28.K28Z011.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58715, by decide⟩ ⟨58716, by decide⟩ ⟨58717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143422) = [(58715, 2), (58716, 2), (58717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum298 (mem293 Elkies28.K28Z011.datum298 hm0) ⟨58715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum299 (mem293 Elkies28.K28Z011.datum299 hm1) ⟨58716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum300 (mem293 Elkies28.K28Z011.datum300 hm2) ⟨58717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143422

namespace Row143423
local instance : Fact (Nat.Prime 731911) := ⟨Elkies28.K28Z011.datum301.prime⟩
noncomputable def split : SplitData 731911 where
  t0 := Elkies28.K28Z011.datum301.translatedRoot
  t1 := Elkies28.K28Z011.datum302.translatedRoot
  t2 := Elkies28.K28Z011.datum303.translatedRoot
  exponent := Elkies28.K28Z011.datum301.exponent
  root0 := Elkies28.K28Z011.datum301.root
  root1 := Elkies28.K28Z011.datum302.root
  root2 := Elkies28.K28Z011.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58718, by decide⟩ ⟨58719, by decide⟩ ⟨58720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143423) = [(58718, 2), (58719, 2), (58720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum301 (mem293 Elkies28.K28Z011.datum301 hm0) ⟨58718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum302 (mem293 Elkies28.K28Z011.datum302 hm1) ⟨58719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum303 (mem293 Elkies28.K28Z011.datum303 hm2) ⟨58720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143423

namespace Row143424
local instance : Fact (Nat.Prime 732023) := ⟨Elkies28.K28Z011.datum307.prime⟩
noncomputable def split : SplitData 732023 where
  t0 := Elkies28.K28Z011.datum307.translatedRoot
  t1 := Elkies28.K28Z011.datum308.translatedRoot
  t2 := Elkies28.K28Z011.datum309.translatedRoot
  exponent := Elkies28.K28Z011.datum307.exponent
  root0 := Elkies28.K28Z011.datum307.root
  root1 := Elkies28.K28Z011.datum308.root
  root2 := Elkies28.K28Z011.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58724, by decide⟩ ⟨58725, by decide⟩ ⟨58726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143424) = [(58724, 2), (58725, 2), (58726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum307 (mem293 Elkies28.K28Z011.datum307 hm0) ⟨58724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum308 (mem293 Elkies28.K28Z011.datum308 hm1) ⟨58725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum309 (mem293 Elkies28.K28Z011.datum309 hm2) ⟨58726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143424

namespace Row143425
local instance : Fact (Nat.Prime 732079) := ⟨Elkies28.K28Z011.datum312.prime⟩
noncomputable def split : SplitData 732079 where
  t0 := Elkies28.K28Z011.datum312.translatedRoot
  t1 := Elkies28.K28Z011.datum313.translatedRoot
  t2 := Elkies28.K28Z011.datum314.translatedRoot
  exponent := Elkies28.K28Z011.datum312.exponent
  root0 := Elkies28.K28Z011.datum312.root
  root1 := Elkies28.K28Z011.datum313.root
  root2 := Elkies28.K28Z011.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58729, by decide⟩ ⟨58730, by decide⟩ ⟨58731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143425) = [(58729, 2), (58730, 2), (58731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum312 (mem293 Elkies28.K28Z011.datum312 hm0) ⟨58729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum313 (mem293 Elkies28.K28Z011.datum313 hm1) ⟨58730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum314 (mem293 Elkies28.K28Z011.datum314 hm2) ⟨58731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143425

namespace Row143426
local instance : Fact (Nat.Prime 732191) := ⟨Elkies28.K28Z011.datum320.prime⟩
noncomputable def split : SplitData 732191 where
  t0 := Elkies28.K28Z011.datum320.translatedRoot
  t1 := Elkies28.K28Z011.datum321.translatedRoot
  t2 := Elkies28.K28Z011.datum322.translatedRoot
  exponent := Elkies28.K28Z011.datum320.exponent
  root0 := Elkies28.K28Z011.datum320.root
  root1 := Elkies28.K28Z011.datum321.root
  root2 := Elkies28.K28Z011.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58737, by decide⟩ ⟨58738, by decide⟩ ⟨58739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143426) = [(58737, 2), (58738, 2), (58739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum320 (mem293 Elkies28.K28Z011.datum320 hm0) ⟨58737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum321 (mem293 Elkies28.K28Z011.datum321 hm1) ⟨58738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum322 (mem293 Elkies28.K28Z011.datum322 hm2) ⟨58739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143426

namespace Row143427
local instance : Fact (Nat.Prime 732217) := ⟨Elkies28.K28Z011.datum325.prime⟩
noncomputable def split : SplitData 732217 where
  t0 := Elkies28.K28Z011.datum325.translatedRoot
  t1 := Elkies28.K28Z011.datum326.translatedRoot
  t2 := Elkies28.K28Z011.datum327.translatedRoot
  exponent := Elkies28.K28Z011.datum325.exponent
  root0 := Elkies28.K28Z011.datum325.root
  root1 := Elkies28.K28Z011.datum326.root
  root2 := Elkies28.K28Z011.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58742, by decide⟩ ⟨58743, by decide⟩ ⟨58744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143427) = [(58742, 2), (58743, 2), (58744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum325 (mem293 Elkies28.K28Z011.datum325 hm0) ⟨58742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum326 (mem293 Elkies28.K28Z011.datum326 hm1) ⟨58743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum327 (mem293 Elkies28.K28Z011.datum327 hm2) ⟨58744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143427

namespace Row143428
local instance : Fact (Nat.Prime 732283) := ⟨Elkies28.K28Z011.datum330.prime⟩
noncomputable def split : SplitData 732283 where
  t0 := Elkies28.K28Z011.datum330.translatedRoot
  t1 := Elkies28.K28Z011.datum331.translatedRoot
  t2 := Elkies28.K28Z011.datum332.translatedRoot
  exponent := Elkies28.K28Z011.datum330.exponent
  root0 := Elkies28.K28Z011.datum330.root
  root1 := Elkies28.K28Z011.datum331.root
  root2 := Elkies28.K28Z011.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58747, by decide⟩ ⟨58748, by decide⟩ ⟨58749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143428) = [(58747, 2), (58748, 2), (58749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum330 (mem293 Elkies28.K28Z011.datum330 hm0) ⟨58747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum331 (mem293 Elkies28.K28Z011.datum331 hm1) ⟨58748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum332 (mem293 Elkies28.K28Z011.datum332 hm2) ⟨58749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143428

namespace Row143429
local instance : Fact (Nat.Prime 732373) := ⟨Elkies28.K28Z011.datum338.prime⟩
noncomputable def split : SplitData 732373 where
  t0 := Elkies28.K28Z011.datum338.translatedRoot
  t1 := Elkies28.K28Z011.datum339.translatedRoot
  t2 := Elkies28.K28Z011.datum340.translatedRoot
  exponent := Elkies28.K28Z011.datum338.exponent
  root0 := Elkies28.K28Z011.datum338.root
  root1 := Elkies28.K28Z011.datum339.root
  root2 := Elkies28.K28Z011.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58755, by decide⟩ ⟨58756, by decide⟩ ⟨58757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143429) = [(58755, 2), (58756, 2), (58757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum338 (mem293 Elkies28.K28Z011.datum338 hm0) ⟨58755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum339 (mem293 Elkies28.K28Z011.datum339 hm1) ⟨58756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum340 (mem293 Elkies28.K28Z011.datum340 hm2) ⟨58757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143429

namespace Row143430
local instance : Fact (Nat.Prime 732601) := ⟨Elkies28.K28Z011.datum348.prime⟩
noncomputable def split : SplitData 732601 where
  t0 := Elkies28.K28Z011.datum348.translatedRoot
  t1 := Elkies28.K28Z011.datum349.translatedRoot
  t2 := Elkies28.K28Z011.datum350.translatedRoot
  exponent := Elkies28.K28Z011.datum348.exponent
  root0 := Elkies28.K28Z011.datum348.root
  root1 := Elkies28.K28Z011.datum349.root
  root2 := Elkies28.K28Z011.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58765, by decide⟩ ⟨58766, by decide⟩ ⟨58767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143430) = [(58765, 2), (58766, 2), (58767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum348 (mem293 Elkies28.K28Z011.datum348 hm0) ⟨58765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum349 (mem293 Elkies28.K28Z011.datum349 hm1) ⟨58766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum350 (mem293 Elkies28.K28Z011.datum350 hm2) ⟨58767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143430

namespace Row143431
local instance : Fact (Nat.Prime 732631) := ⟨Elkies28.K28Z011.datum352.prime⟩
noncomputable def split : SplitData 732631 where
  t0 := Elkies28.K28Z011.datum352.translatedRoot
  t1 := Elkies28.K28Z011.datum353.translatedRoot
  t2 := Elkies28.K28Z011.datum354.translatedRoot
  exponent := Elkies28.K28Z011.datum352.exponent
  root0 := Elkies28.K28Z011.datum352.root
  root1 := Elkies28.K28Z011.datum353.root
  root2 := Elkies28.K28Z011.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58769, by decide⟩ ⟨58770, by decide⟩ ⟨58771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143431) = [(58769, 2), (58770, 2), (58771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum352 (mem293 Elkies28.K28Z011.datum352 hm0) ⟨58769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum353 (mem293 Elkies28.K28Z011.datum353 hm1) ⟨58770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum354 (mem293 Elkies28.K28Z011.datum354 hm2) ⟨58771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143431

namespace Row143432
local instance : Fact (Nat.Prime 732653) := ⟨Elkies28.K28Z011.datum355.prime⟩
noncomputable def split : SplitData 732653 where
  t0 := Elkies28.K28Z011.datum355.translatedRoot
  t1 := Elkies28.K28Z011.datum356.translatedRoot
  t2 := Elkies28.K28Z011.datum357.translatedRoot
  exponent := Elkies28.K28Z011.datum355.exponent
  root0 := Elkies28.K28Z011.datum355.root
  root1 := Elkies28.K28Z011.datum356.root
  root2 := Elkies28.K28Z011.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58772, by decide⟩ ⟨58773, by decide⟩ ⟨58774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143432) = [(58772, 2), (58773, 2), (58774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum355 (mem293 Elkies28.K28Z011.datum355 hm0) ⟨58772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum356 (mem293 Elkies28.K28Z011.datum356 hm1) ⟨58773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum357 (mem293 Elkies28.K28Z011.datum357 hm2) ⟨58774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143432

namespace Row143433
local instance : Fact (Nat.Prime 732673) := ⟨Elkies28.K28Z011.datum358.prime⟩
noncomputable def split : SplitData 732673 where
  t0 := Elkies28.K28Z011.datum358.translatedRoot
  t1 := Elkies28.K28Z011.datum359.translatedRoot
  t2 := Elkies28.K28Z011.datum360.translatedRoot
  exponent := Elkies28.K28Z011.datum358.exponent
  root0 := Elkies28.K28Z011.datum358.root
  root1 := Elkies28.K28Z011.datum359.root
  root2 := Elkies28.K28Z011.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58775, by decide⟩ ⟨58776, by decide⟩ ⟨58777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143433) = [(58775, 2), (58776, 2), (58777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum358 (mem293 Elkies28.K28Z011.datum358 hm0) ⟨58775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum359 (mem293 Elkies28.K28Z011.datum359 hm1) ⟨58776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum360 (mem293 Elkies28.K28Z011.datum360 hm2) ⟨58777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143433

namespace Row143434
local instance : Fact (Nat.Prime 732703) := ⟨Elkies28.K28Z011.datum362.prime⟩
noncomputable def split : SplitData 732703 where
  t0 := Elkies28.K28Z011.datum362.translatedRoot
  t1 := Elkies28.K28Z011.datum363.translatedRoot
  t2 := Elkies28.K28Z011.datum364.translatedRoot
  exponent := Elkies28.K28Z011.datum362.exponent
  root0 := Elkies28.K28Z011.datum362.root
  root1 := Elkies28.K28Z011.datum363.root
  root2 := Elkies28.K28Z011.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58779, by decide⟩ ⟨58780, by decide⟩ ⟨58781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143434) = [(58779, 2), (58780, 2), (58781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum362 (mem293 Elkies28.K28Z011.datum362 hm0) ⟨58779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum363 (mem293 Elkies28.K28Z011.datum363 hm1) ⟨58780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum364 (mem293 Elkies28.K28Z011.datum364 hm2) ⟨58781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143434

namespace Row143435
local instance : Fact (Nat.Prime 732749) := ⟨Elkies28.K28Z011.datum366.prime⟩
noncomputable def split : SplitData 732749 where
  t0 := Elkies28.K28Z011.datum366.translatedRoot
  t1 := Elkies28.K28Z011.datum367.translatedRoot
  t2 := Elkies28.K28Z011.datum368.translatedRoot
  exponent := Elkies28.K28Z011.datum366.exponent
  root0 := Elkies28.K28Z011.datum366.root
  root1 := Elkies28.K28Z011.datum367.root
  root2 := Elkies28.K28Z011.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58783, by decide⟩ ⟨58784, by decide⟩ ⟨58785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143435) = [(58783, 2), (58784, 2), (58785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum366 (mem293 Elkies28.K28Z011.datum366 hm0) ⟨58783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum367 (mem293 Elkies28.K28Z011.datum367 hm1) ⟨58784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum368 (mem293 Elkies28.K28Z011.datum368 hm2) ⟨58785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143435

namespace Row143436
local instance : Fact (Nat.Prime 732833) := ⟨Elkies28.K28Z011.datum372.prime⟩
noncomputable def split : SplitData 732833 where
  t0 := Elkies28.K28Z011.datum372.translatedRoot
  t1 := Elkies28.K28Z011.datum373.translatedRoot
  t2 := Elkies28.K28Z011.datum374.translatedRoot
  exponent := Elkies28.K28Z011.datum372.exponent
  root0 := Elkies28.K28Z011.datum372.root
  root1 := Elkies28.K28Z011.datum373.root
  root2 := Elkies28.K28Z011.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58789, by decide⟩ ⟨58790, by decide⟩ ⟨58791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143436) = [(58789, 2), (58790, 2), (58791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum372 (mem293 Elkies28.K28Z011.datum372 hm0) ⟨58789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum373 (mem293 Elkies28.K28Z011.datum373 hm1) ⟨58790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum374 (mem293 Elkies28.K28Z011.datum374 hm2) ⟨58791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143436

namespace Row143437
local instance : Fact (Nat.Prime 732863) := ⟨Elkies28.K28Z011.datum375.prime⟩
noncomputable def split : SplitData 732863 where
  t0 := Elkies28.K28Z011.datum375.translatedRoot
  t1 := Elkies28.K28Z011.datum376.translatedRoot
  t2 := Elkies28.K28Z011.datum377.translatedRoot
  exponent := Elkies28.K28Z011.datum375.exponent
  root0 := Elkies28.K28Z011.datum375.root
  root1 := Elkies28.K28Z011.datum376.root
  root2 := Elkies28.K28Z011.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58792, by decide⟩ ⟨58793, by decide⟩ ⟨58794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143437) = [(58792, 2), (58793, 2), (58794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum375 (mem293 Elkies28.K28Z011.datum375 hm0) ⟨58792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum376 (mem293 Elkies28.K28Z011.datum376 hm1) ⟨58793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum377 (mem293 Elkies28.K28Z011.datum377 hm2) ⟨58794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143437

namespace Row143438
local instance : Fact (Nat.Prime 732911) := ⟨Elkies28.K28Z011.datum379.prime⟩
noncomputable def split : SplitData 732911 where
  t0 := Elkies28.K28Z011.datum379.translatedRoot
  t1 := Elkies28.K28Z011.datum380.translatedRoot
  t2 := Elkies28.K28Z011.datum381.translatedRoot
  exponent := Elkies28.K28Z011.datum379.exponent
  root0 := Elkies28.K28Z011.datum379.root
  root1 := Elkies28.K28Z011.datum380.root
  root2 := Elkies28.K28Z011.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58796, by decide⟩ ⟨58797, by decide⟩ ⟨58798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143438) = [(58796, 2), (58797, 2), (58798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum379 (mem293 Elkies28.K28Z011.datum379 hm0) ⟨58796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum380 (mem293 Elkies28.K28Z011.datum380 hm1) ⟨58797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum381 (mem293 Elkies28.K28Z011.datum381 hm2) ⟨58798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143438

namespace Row143439
local instance : Fact (Nat.Prime 732923) := ⟨Elkies28.K28Z011.datum382.prime⟩
noncomputable def split : SplitData 732923 where
  t0 := Elkies28.K28Z011.datum382.translatedRoot
  t1 := Elkies28.K28Z011.datum383.translatedRoot
  t2 := Elkies28.K28Z011.datum384.translatedRoot
  exponent := Elkies28.K28Z011.datum382.exponent
  root0 := Elkies28.K28Z011.datum382.root
  root1 := Elkies28.K28Z011.datum383.root
  root2 := Elkies28.K28Z011.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58799, by decide⟩ ⟨58800, by decide⟩ ⟨58801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143439) = [(58799, 2), (58800, 2), (58801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ Elkies28.K28C293.rawData := by simp [Elkies28.K28C293.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum382 (mem293 Elkies28.K28Z011.datum382 hm0) ⟨58799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum383 (mem294 Elkies28.K28Z011.datum383 hm1) ⟨58800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum384 (mem294 Elkies28.K28Z011.datum384 hm2) ⟨58801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143439

namespace Row143440
local instance : Fact (Nat.Prime 733097) := ⟨Elkies28.K28Z011.datum390.prime⟩
noncomputable def split : SplitData 733097 where
  t0 := Elkies28.K28Z011.datum390.translatedRoot
  t1 := Elkies28.K28Z011.datum391.translatedRoot
  t2 := Elkies28.K28Z011.datum392.translatedRoot
  exponent := Elkies28.K28Z011.datum390.exponent
  root0 := Elkies28.K28Z011.datum390.root
  root1 := Elkies28.K28Z011.datum391.root
  root2 := Elkies28.K28Z011.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58807, by decide⟩ ⟨58808, by decide⟩ ⟨58809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143440) = [(58807, 2), (58808, 2), (58809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum390 (mem294 Elkies28.K28Z011.datum390 hm0) ⟨58807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum391 (mem294 Elkies28.K28Z011.datum391 hm1) ⟨58808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum392 (mem294 Elkies28.K28Z011.datum392 hm2) ⟨58809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143440

namespace Row143441
local instance : Fact (Nat.Prime 733141) := ⟨Elkies28.K28Z011.datum397.prime⟩
noncomputable def split : SplitData 733141 where
  t0 := Elkies28.K28Z011.datum397.translatedRoot
  t1 := Elkies28.K28Z011.datum398.translatedRoot
  t2 := Elkies28.K28Z011.datum399.translatedRoot
  exponent := Elkies28.K28Z011.datum397.exponent
  root0 := Elkies28.K28Z011.datum397.root
  root1 := Elkies28.K28Z011.datum398.root
  root2 := Elkies28.K28Z011.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58814, by decide⟩ ⟨58815, by decide⟩ ⟨58816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143441) = [(58814, 2), (58815, 2), (58816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum397 (mem294 Elkies28.K28Z011.datum397 hm0) ⟨58814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum398 (mem294 Elkies28.K28Z011.datum398 hm1) ⟨58815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum399 (mem294 Elkies28.K28Z011.datum399 hm2) ⟨58816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143441

namespace Row143442
local instance : Fact (Nat.Prime 733169) := ⟨Elkies28.K28Z011.datum402.prime⟩
noncomputable def split : SplitData 733169 where
  t0 := Elkies28.K28Z011.datum402.translatedRoot
  t1 := Elkies28.K28Z011.datum403.translatedRoot
  t2 := Elkies28.K28Z011.datum404.translatedRoot
  exponent := Elkies28.K28Z011.datum402.exponent
  root0 := Elkies28.K28Z011.datum402.root
  root1 := Elkies28.K28Z011.datum403.root
  root2 := Elkies28.K28Z011.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58819, by decide⟩ ⟨58820, by decide⟩ ⟨58821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143442) = [(58819, 2), (58820, 2), (58821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum402 (mem294 Elkies28.K28Z011.datum402 hm0) ⟨58819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum403 (mem294 Elkies28.K28Z011.datum403 hm1) ⟨58820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum404 (mem294 Elkies28.K28Z011.datum404 hm2) ⟨58821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143442

namespace Row143443
local instance : Fact (Nat.Prime 733339) := ⟨Elkies28.K28Z011.datum413.prime⟩
noncomputable def split : SplitData 733339 where
  t0 := Elkies28.K28Z011.datum413.translatedRoot
  t1 := Elkies28.K28Z011.datum414.translatedRoot
  t2 := Elkies28.K28Z011.datum415.translatedRoot
  exponent := Elkies28.K28Z011.datum413.exponent
  root0 := Elkies28.K28Z011.datum413.root
  root1 := Elkies28.K28Z011.datum414.root
  root2 := Elkies28.K28Z011.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58830, by decide⟩ ⟨58831, by decide⟩ ⟨58832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143443) = [(58830, 2), (58831, 2), (58832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum413 (mem294 Elkies28.K28Z011.datum413 hm0) ⟨58830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum414 (mem294 Elkies28.K28Z011.datum414 hm1) ⟨58831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum415 (mem294 Elkies28.K28Z011.datum415 hm2) ⟨58832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143443

namespace Row143444
local instance : Fact (Nat.Prime 733409) := ⟨Elkies28.K28Z011.datum420.prime⟩
noncomputable def split : SplitData 733409 where
  t0 := Elkies28.K28Z011.datum420.translatedRoot
  t1 := Elkies28.K28Z011.datum421.translatedRoot
  t2 := Elkies28.K28Z011.datum422.translatedRoot
  exponent := Elkies28.K28Z011.datum420.exponent
  root0 := Elkies28.K28Z011.datum420.root
  root1 := Elkies28.K28Z011.datum421.root
  root2 := Elkies28.K28Z011.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58837, by decide⟩ ⟨58838, by decide⟩ ⟨58839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143444) = [(58837, 2), (58838, 2), (58839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum420 (mem294 Elkies28.K28Z011.datum420 hm0) ⟨58837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum421 (mem294 Elkies28.K28Z011.datum421 hm1) ⟨58838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum422 (mem294 Elkies28.K28Z011.datum422 hm2) ⟨58839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143444

namespace Row143445
local instance : Fact (Nat.Prime 733519) := ⟨Elkies28.K28Z011.datum426.prime⟩
noncomputable def split : SplitData 733519 where
  t0 := Elkies28.K28Z011.datum426.translatedRoot
  t1 := Elkies28.K28Z011.datum427.translatedRoot
  t2 := Elkies28.K28Z011.datum428.translatedRoot
  exponent := Elkies28.K28Z011.datum426.exponent
  root0 := Elkies28.K28Z011.datum426.root
  root1 := Elkies28.K28Z011.datum427.root
  root2 := Elkies28.K28Z011.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58843, by decide⟩ ⟨58844, by decide⟩ ⟨58845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143445) = [(58843, 2), (58844, 2), (58845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum426 (mem294 Elkies28.K28Z011.datum426 hm0) ⟨58843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum427 (mem294 Elkies28.K28Z011.datum427 hm1) ⟨58844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum428 (mem294 Elkies28.K28Z011.datum428 hm2) ⟨58845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143445

namespace Row143446
local instance : Fact (Nat.Prime 733561) := ⟨Elkies28.K28Z011.datum429.prime⟩
noncomputable def split : SplitData 733561 where
  t0 := Elkies28.K28Z011.datum429.translatedRoot
  t1 := Elkies28.K28Z011.datum430.translatedRoot
  t2 := Elkies28.K28Z011.datum431.translatedRoot
  exponent := Elkies28.K28Z011.datum429.exponent
  root0 := Elkies28.K28Z011.datum429.root
  root1 := Elkies28.K28Z011.datum430.root
  root2 := Elkies28.K28Z011.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58846, by decide⟩ ⟨58847, by decide⟩ ⟨58848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143446) = [(58846, 2), (58847, 2), (58848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum429 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum430 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum431 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum429 (mem294 Elkies28.K28Z011.datum429 hm0) ⟨58846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum430 (mem294 Elkies28.K28Z011.datum430 hm1) ⟨58847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum431 (mem294 Elkies28.K28Z011.datum431 hm2) ⟨58848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143446

namespace Row143447
local instance : Fact (Nat.Prime 733619) := ⟨Elkies28.K28Z011.datum433.prime⟩
noncomputable def split : SplitData 733619 where
  t0 := Elkies28.K28Z011.datum433.translatedRoot
  t1 := Elkies28.K28Z011.datum434.translatedRoot
  t2 := Elkies28.K28Z011.datum435.translatedRoot
  exponent := Elkies28.K28Z011.datum433.exponent
  root0 := Elkies28.K28Z011.datum433.root
  root1 := Elkies28.K28Z011.datum434.root
  root2 := Elkies28.K28Z011.datum435.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58850, by decide⟩ ⟨58851, by decide⟩ ⟨58852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143447) = [(58850, 2), (58851, 2), (58852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum433 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum434 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum435 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum433 (mem294 Elkies28.K28Z011.datum433 hm0) ⟨58850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum434 (mem294 Elkies28.K28Z011.datum434 hm1) ⟨58851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum435 (mem294 Elkies28.K28Z011.datum435 hm2) ⟨58852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143447

def part000 : List (Fin 149155) := [rowFin 143348, rowFin 143349, rowFin 143350, rowFin 143351, rowFin 143352, rowFin 143353, rowFin 143354, rowFin 143355, rowFin 143356, rowFin 143357]

def part001 : List (Fin 149155) := [rowFin 143358, rowFin 143359, rowFin 143360, rowFin 143361, rowFin 143362, rowFin 143363, rowFin 143364, rowFin 143365, rowFin 143366, rowFin 143367]

def part002 : List (Fin 149155) := [rowFin 143368, rowFin 143369, rowFin 143370, rowFin 143371, rowFin 143372, rowFin 143373, rowFin 143374, rowFin 143375, rowFin 143376, rowFin 143377]

def part003 : List (Fin 149155) := [rowFin 143378, rowFin 143379, rowFin 143380, rowFin 143381, rowFin 143382, rowFin 143383, rowFin 143384, rowFin 143385, rowFin 143386, rowFin 143387]

def part004 : List (Fin 149155) := [rowFin 143388, rowFin 143389, rowFin 143390, rowFin 143391, rowFin 143392, rowFin 143393, rowFin 143394, rowFin 143395, rowFin 143396, rowFin 143397]

def part005 : List (Fin 149155) := [rowFin 143398, rowFin 143399, rowFin 143400, rowFin 143401, rowFin 143402, rowFin 143403, rowFin 143404, rowFin 143405, rowFin 143406, rowFin 143407]

def part006 : List (Fin 149155) := [rowFin 143408, rowFin 143409, rowFin 143410, rowFin 143411, rowFin 143412, rowFin 143413, rowFin 143414, rowFin 143415, rowFin 143416, rowFin 143417]

def part007 : List (Fin 149155) := [rowFin 143418, rowFin 143419, rowFin 143420, rowFin 143421, rowFin 143422, rowFin 143423, rowFin 143424, rowFin 143425, rowFin 143426, rowFin 143427]

def part008 : List (Fin 149155) := [rowFin 143428, rowFin 143429, rowFin 143430, rowFin 143431, rowFin 143432, rowFin 143433, rowFin 143434, rowFin 143435, rowFin 143436, rowFin 143437]

def part009 : List (Fin 149155) := [rowFin 143438, rowFin 143439, rowFin 143440, rowFin 143441, rowFin 143442, rowFin 143443, rowFin 143444, rowFin 143445, rowFin 143446, rowFin 143447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143348.done (And.intro Row143349.done (And.intro Row143350.done (And.intro Row143351.done (And.intro Row143352.done (And.intro Row143353.done (And.intro Row143354.done (And.intro Row143355.done (And.intro Row143356.done (Row143357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143358.done (And.intro Row143359.done (And.intro Row143360.done (And.intro Row143361.done (And.intro Row143362.done (And.intro Row143363.done (And.intro Row143364.done (And.intro Row143365.done (And.intro Row143366.done (Row143367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143368.done (And.intro Row143369.done (And.intro Row143370.done (And.intro Row143371.done (And.intro Row143372.done (And.intro Row143373.done (And.intro Row143374.done (And.intro Row143375.done (And.intro Row143376.done (Row143377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143378.done (And.intro Row143379.done (And.intro Row143380.done (And.intro Row143381.done (And.intro Row143382.done (And.intro Row143383.done (And.intro Row143384.done (And.intro Row143385.done (And.intro Row143386.done (Row143387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143388.done (And.intro Row143389.done (And.intro Row143390.done (And.intro Row143391.done (And.intro Row143392.done (And.intro Row143393.done (And.intro Row143394.done (And.intro Row143395.done (And.intro Row143396.done (Row143397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143398.done (And.intro Row143399.done (And.intro Row143400.done (And.intro Row143401.done (And.intro Row143402.done (And.intro Row143403.done (And.intro Row143404.done (And.intro Row143405.done (And.intro Row143406.done (Row143407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143408.done (And.intro Row143409.done (And.intro Row143410.done (And.intro Row143411.done (And.intro Row143412.done (And.intro Row143413.done (And.intro Row143414.done (And.intro Row143415.done (And.intro Row143416.done (Row143417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143418.done (And.intro Row143419.done (And.intro Row143420.done (And.intro Row143421.done (And.intro Row143422.done (And.intro Row143423.done (And.intro Row143424.done (And.intro Row143425.done (And.intro Row143426.done (Row143427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143428.done (And.intro Row143429.done (And.intro Row143430.done (And.intro Row143431.done (And.intro Row143432.done (And.intro Row143433.done (And.intro Row143434.done (And.intro Row143435.done (And.intro Row143436.done (Row143437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143438.done (And.intro Row143439.done (And.intro Row143440.done (And.intro Row143441.done (And.intro Row143442.done (And.intro Row143443.done (And.intro Row143444.done (And.intro Row143445.done (And.intro Row143446.done (Row143447.done)))))))))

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
end Elkies28.ScalarShards.G098
