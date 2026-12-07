import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z002
import roots.K28Z003

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G085
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem251 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C251.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem252 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C252.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem253 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C253.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem254 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C254.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))

namespace Row142048
local instance : Fact (Nat.Prime 617363) := ⟨Elkies28.K28Z002.datum897.prime⟩
noncomputable def split : SplitData 617363 where
  t0 := Elkies28.K28Z002.datum897.translatedRoot
  t1 := Elkies28.K28Z002.datum898.translatedRoot
  t2 := Elkies28.K28Z002.datum899.translatedRoot
  exponent := Elkies28.K28Z002.datum897.exponent
  root0 := Elkies28.K28Z002.datum897.root
  root1 := Elkies28.K28Z002.datum898.root
  root2 := Elkies28.K28Z002.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50314, by decide⟩ ⟨50315, by decide⟩ ⟨50316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142048) = [(50314, 2), (50315, 2), (50316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum897 (mem251 Elkies28.K28Z002.datum897 hm0) ⟨50314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum898 (mem251 Elkies28.K28Z002.datum898 hm1) ⟨50315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum899 (mem251 Elkies28.K28Z002.datum899 hm2) ⟨50316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142048

namespace Row142049
local instance : Fact (Nat.Prime 617369) := ⟨Elkies28.K28Z002.datum900.prime⟩
noncomputable def split : SplitData 617369 where
  t0 := Elkies28.K28Z002.datum900.translatedRoot
  t1 := Elkies28.K28Z002.datum901.translatedRoot
  t2 := Elkies28.K28Z002.datum902.translatedRoot
  exponent := Elkies28.K28Z002.datum900.exponent
  root0 := Elkies28.K28Z002.datum900.root
  root1 := Elkies28.K28Z002.datum901.root
  root2 := Elkies28.K28Z002.datum902.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50317, by decide⟩ ⟨50318, by decide⟩ ⟨50319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142049) = [(50317, 2), (50318, 2), (50319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum900 (mem251 Elkies28.K28Z002.datum900 hm0) ⟨50317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum901 (mem251 Elkies28.K28Z002.datum901 hm1) ⟨50318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum902 (mem251 Elkies28.K28Z002.datum902 hm2) ⟨50319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142049

namespace Row142050
local instance : Fact (Nat.Prime 617411) := ⟨Elkies28.K28Z002.datum905.prime⟩
noncomputable def split : SplitData 617411 where
  t0 := Elkies28.K28Z002.datum905.translatedRoot
  t1 := Elkies28.K28Z002.datum906.translatedRoot
  t2 := Elkies28.K28Z002.datum907.translatedRoot
  exponent := Elkies28.K28Z002.datum905.exponent
  root0 := Elkies28.K28Z002.datum905.root
  root1 := Elkies28.K28Z002.datum906.root
  root2 := Elkies28.K28Z002.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50322, by decide⟩ ⟨50323, by decide⟩ ⟨50324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142050) = [(50322, 2), (50323, 2), (50324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum905 (mem251 Elkies28.K28Z002.datum905 hm0) ⟨50322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum906 (mem251 Elkies28.K28Z002.datum906 hm1) ⟨50323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum907 (mem251 Elkies28.K28Z002.datum907 hm2) ⟨50324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142050

namespace Row142051
local instance : Fact (Nat.Prime 617531) := ⟨Elkies28.K28Z002.datum913.prime⟩
noncomputable def split : SplitData 617531 where
  t0 := Elkies28.K28Z002.datum913.translatedRoot
  t1 := Elkies28.K28Z002.datum914.translatedRoot
  t2 := Elkies28.K28Z002.datum915.translatedRoot
  exponent := Elkies28.K28Z002.datum913.exponent
  root0 := Elkies28.K28Z002.datum913.root
  root1 := Elkies28.K28Z002.datum914.root
  root2 := Elkies28.K28Z002.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50330, by decide⟩ ⟨50331, by decide⟩ ⟨50332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142051) = [(50330, 2), (50331, 2), (50332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum913 (mem251 Elkies28.K28Z002.datum913 hm0) ⟨50330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum914 (mem251 Elkies28.K28Z002.datum914 hm1) ⟨50331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum915 (mem251 Elkies28.K28Z002.datum915 hm2) ⟨50332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142051

namespace Row142052
local instance : Fact (Nat.Prime 617677) := ⟨Elkies28.K28Z002.datum920.prime⟩
noncomputable def split : SplitData 617677 where
  t0 := Elkies28.K28Z002.datum920.translatedRoot
  t1 := Elkies28.K28Z002.datum921.translatedRoot
  t2 := Elkies28.K28Z002.datum922.translatedRoot
  exponent := Elkies28.K28Z002.datum920.exponent
  root0 := Elkies28.K28Z002.datum920.root
  root1 := Elkies28.K28Z002.datum921.root
  root2 := Elkies28.K28Z002.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50337, by decide⟩ ⟨50338, by decide⟩ ⟨50339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142052) = [(50337, 2), (50338, 2), (50339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum920 (mem251 Elkies28.K28Z002.datum920 hm0) ⟨50337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum921 (mem251 Elkies28.K28Z002.datum921 hm1) ⟨50338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum922 (mem251 Elkies28.K28Z002.datum922 hm2) ⟨50339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142052

namespace Row142053
local instance : Fact (Nat.Prime 617681) := ⟨Elkies28.K28Z002.datum923.prime⟩
noncomputable def split : SplitData 617681 where
  t0 := Elkies28.K28Z002.datum923.translatedRoot
  t1 := Elkies28.K28Z002.datum924.translatedRoot
  t2 := Elkies28.K28Z002.datum925.translatedRoot
  exponent := Elkies28.K28Z002.datum923.exponent
  root0 := Elkies28.K28Z002.datum923.root
  root1 := Elkies28.K28Z002.datum924.root
  root2 := Elkies28.K28Z002.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50340, by decide⟩ ⟨50341, by decide⟩ ⟨50342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142053) = [(50340, 2), (50341, 2), (50342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum923 (mem251 Elkies28.K28Z002.datum923 hm0) ⟨50340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum924 (mem251 Elkies28.K28Z002.datum924 hm1) ⟨50341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum925 (mem251 Elkies28.K28Z002.datum925 hm2) ⟨50342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142053

namespace Row142054
local instance : Fact (Nat.Prime 617699) := ⟨Elkies28.K28Z002.datum928.prime⟩
noncomputable def split : SplitData 617699 where
  t0 := Elkies28.K28Z002.datum928.translatedRoot
  t1 := Elkies28.K28Z002.datum929.translatedRoot
  t2 := Elkies28.K28Z002.datum930.translatedRoot
  exponent := Elkies28.K28Z002.datum928.exponent
  root0 := Elkies28.K28Z002.datum928.root
  root1 := Elkies28.K28Z002.datum929.root
  root2 := Elkies28.K28Z002.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50345, by decide⟩ ⟨50346, by decide⟩ ⟨50347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142054) = [(50345, 2), (50346, 2), (50347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum928 (mem251 Elkies28.K28Z002.datum928 hm0) ⟨50345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum929 (mem251 Elkies28.K28Z002.datum929 hm1) ⟨50346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum930 (mem251 Elkies28.K28Z002.datum930 hm2) ⟨50347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142054

namespace Row142055
local instance : Fact (Nat.Prime 617843) := ⟨Elkies28.K28Z002.datum940.prime⟩
noncomputable def split : SplitData 617843 where
  t0 := Elkies28.K28Z002.datum940.translatedRoot
  t1 := Elkies28.K28Z002.datum941.translatedRoot
  t2 := Elkies28.K28Z002.datum942.translatedRoot
  exponent := Elkies28.K28Z002.datum940.exponent
  root0 := Elkies28.K28Z002.datum940.root
  root1 := Elkies28.K28Z002.datum941.root
  root2 := Elkies28.K28Z002.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50357, by decide⟩ ⟨50358, by decide⟩ ⟨50359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142055) = [(50357, 2), (50358, 2), (50359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum940 (mem251 Elkies28.K28Z002.datum940 hm0) ⟨50357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum941 (mem251 Elkies28.K28Z002.datum941 hm1) ⟨50358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum942 (mem251 Elkies28.K28Z002.datum942 hm2) ⟨50359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142055

namespace Row142056
local instance : Fact (Nat.Prime 617873) := ⟨Elkies28.K28Z002.datum944.prime⟩
noncomputable def split : SplitData 617873 where
  t0 := Elkies28.K28Z002.datum944.translatedRoot
  t1 := Elkies28.K28Z002.datum945.translatedRoot
  t2 := Elkies28.K28Z002.datum946.translatedRoot
  exponent := Elkies28.K28Z002.datum944.exponent
  root0 := Elkies28.K28Z002.datum944.root
  root1 := Elkies28.K28Z002.datum945.root
  root2 := Elkies28.K28Z002.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50361, by decide⟩ ⟨50362, by decide⟩ ⟨50363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142056) = [(50361, 2), (50362, 2), (50363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum944 (mem251 Elkies28.K28Z002.datum944 hm0) ⟨50361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum945 (mem251 Elkies28.K28Z002.datum945 hm1) ⟨50362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum946 (mem251 Elkies28.K28Z002.datum946 hm2) ⟨50363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142056

namespace Row142057
local instance : Fact (Nat.Prime 617959) := ⟨Elkies28.K28Z002.datum951.prime⟩
noncomputable def split : SplitData 617959 where
  t0 := Elkies28.K28Z002.datum951.translatedRoot
  t1 := Elkies28.K28Z002.datum952.translatedRoot
  t2 := Elkies28.K28Z002.datum953.translatedRoot
  exponent := Elkies28.K28Z002.datum951.exponent
  root0 := Elkies28.K28Z002.datum951.root
  root1 := Elkies28.K28Z002.datum952.root
  root2 := Elkies28.K28Z002.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50368, by decide⟩ ⟨50369, by decide⟩ ⟨50370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142057) = [(50368, 2), (50369, 2), (50370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum951 (mem251 Elkies28.K28Z002.datum951 hm0) ⟨50368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum952 (mem251 Elkies28.K28Z002.datum952 hm1) ⟨50369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum953 (mem251 Elkies28.K28Z002.datum953 hm2) ⟨50370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142057

namespace Row142058
local instance : Fact (Nat.Prime 618029) := ⟨Elkies28.K28Z002.datum957.prime⟩
noncomputable def split : SplitData 618029 where
  t0 := Elkies28.K28Z002.datum957.translatedRoot
  t1 := Elkies28.K28Z002.datum958.translatedRoot
  t2 := Elkies28.K28Z002.datum959.translatedRoot
  exponent := Elkies28.K28Z002.datum957.exponent
  root0 := Elkies28.K28Z002.datum957.root
  root1 := Elkies28.K28Z002.datum958.root
  root2 := Elkies28.K28Z002.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50374, by decide⟩ ⟨50375, by decide⟩ ⟨50376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142058) = [(50374, 2), (50375, 2), (50376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum957 (mem251 Elkies28.K28Z002.datum957 hm0) ⟨50374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum958 (mem251 Elkies28.K28Z002.datum958 hm1) ⟨50375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum959 (mem251 Elkies28.K28Z002.datum959 hm2) ⟨50376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142058

namespace Row142059
local instance : Fact (Nat.Prime 618031) := ⟨Elkies28.K28Z002.datum960.prime⟩
noncomputable def split : SplitData 618031 where
  t0 := Elkies28.K28Z002.datum960.translatedRoot
  t1 := Elkies28.K28Z002.datum961.translatedRoot
  t2 := Elkies28.K28Z002.datum962.translatedRoot
  exponent := Elkies28.K28Z002.datum960.exponent
  root0 := Elkies28.K28Z002.datum960.root
  root1 := Elkies28.K28Z002.datum961.root
  root2 := Elkies28.K28Z002.datum962.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50377, by decide⟩ ⟨50378, by decide⟩ ⟨50379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142059) = [(50377, 2), (50378, 2), (50379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum960 (mem251 Elkies28.K28Z002.datum960 hm0) ⟨50377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum961 (mem251 Elkies28.K28Z002.datum961 hm1) ⟨50378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum962 (mem251 Elkies28.K28Z002.datum962 hm2) ⟨50379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142059

namespace Row142060
local instance : Fact (Nat.Prime 618119) := ⟨Elkies28.K28Z002.datum964.prime⟩
noncomputable def split : SplitData 618119 where
  t0 := Elkies28.K28Z002.datum964.translatedRoot
  t1 := Elkies28.K28Z002.datum965.translatedRoot
  t2 := Elkies28.K28Z002.datum966.translatedRoot
  exponent := Elkies28.K28Z002.datum964.exponent
  root0 := Elkies28.K28Z002.datum964.root
  root1 := Elkies28.K28Z002.datum965.root
  root2 := Elkies28.K28Z002.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50381, by decide⟩ ⟨50382, by decide⟩ ⟨50383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142060) = [(50381, 2), (50382, 2), (50383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum964 (mem251 Elkies28.K28Z002.datum964 hm0) ⟨50381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum965 (mem251 Elkies28.K28Z002.datum965 hm1) ⟨50382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum966 (mem251 Elkies28.K28Z002.datum966 hm2) ⟨50383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142060

namespace Row142061
local instance : Fact (Nat.Prime 618253) := ⟨Elkies28.K28Z002.datum971.prime⟩
noncomputable def split : SplitData 618253 where
  t0 := Elkies28.K28Z002.datum971.translatedRoot
  t1 := Elkies28.K28Z002.datum972.translatedRoot
  t2 := Elkies28.K28Z002.datum973.translatedRoot
  exponent := Elkies28.K28Z002.datum971.exponent
  root0 := Elkies28.K28Z002.datum971.root
  root1 := Elkies28.K28Z002.datum972.root
  root2 := Elkies28.K28Z002.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50388, by decide⟩ ⟨50389, by decide⟩ ⟨50390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142061) = [(50388, 2), (50389, 2), (50390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum971 (mem251 Elkies28.K28Z002.datum971 hm0) ⟨50388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum972 (mem251 Elkies28.K28Z002.datum972 hm1) ⟨50389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum973 (mem251 Elkies28.K28Z002.datum973 hm2) ⟨50390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142061

namespace Row142062
local instance : Fact (Nat.Prime 618271) := ⟨Elkies28.K28Z002.datum975.prime⟩
noncomputable def split : SplitData 618271 where
  t0 := Elkies28.K28Z002.datum975.translatedRoot
  t1 := Elkies28.K28Z002.datum976.translatedRoot
  t2 := Elkies28.K28Z002.datum977.translatedRoot
  exponent := Elkies28.K28Z002.datum975.exponent
  root0 := Elkies28.K28Z002.datum975.root
  root1 := Elkies28.K28Z002.datum976.root
  root2 := Elkies28.K28Z002.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50392, by decide⟩ ⟨50393, by decide⟩ ⟨50394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142062) = [(50392, 2), (50393, 2), (50394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum975 (mem251 Elkies28.K28Z002.datum975 hm0) ⟨50392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum976 (mem251 Elkies28.K28Z002.datum976 hm1) ⟨50393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum977 (mem251 Elkies28.K28Z002.datum977 hm2) ⟨50394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142062

namespace Row142063
local instance : Fact (Nat.Prime 618407) := ⟨Elkies28.K28Z002.datum982.prime⟩
noncomputable def split : SplitData 618407 where
  t0 := Elkies28.K28Z002.datum982.translatedRoot
  t1 := Elkies28.K28Z002.datum983.translatedRoot
  t2 := Elkies28.K28Z002.datum984.translatedRoot
  exponent := Elkies28.K28Z002.datum982.exponent
  root0 := Elkies28.K28Z002.datum982.root
  root1 := Elkies28.K28Z002.datum983.root
  root2 := Elkies28.K28Z002.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50399, by decide⟩ ⟨50400, by decide⟩ ⟨50401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142063) = [(50399, 2), (50400, 2), (50401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum982 (mem251 Elkies28.K28Z002.datum982 hm0) ⟨50399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum983 (mem252 Elkies28.K28Z002.datum983 hm1) ⟨50400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum984 (mem252 Elkies28.K28Z002.datum984 hm2) ⟨50401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142063

namespace Row142064
local instance : Fact (Nat.Prime 618421) := ⟨Elkies28.K28Z002.datum986.prime⟩
noncomputable def split : SplitData 618421 where
  t0 := Elkies28.K28Z002.datum986.translatedRoot
  t1 := Elkies28.K28Z002.datum987.translatedRoot
  t2 := Elkies28.K28Z002.datum988.translatedRoot
  exponent := Elkies28.K28Z002.datum986.exponent
  root0 := Elkies28.K28Z002.datum986.root
  root1 := Elkies28.K28Z002.datum987.root
  root2 := Elkies28.K28Z002.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50403, by decide⟩ ⟨50404, by decide⟩ ⟨50405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142064) = [(50403, 2), (50404, 2), (50405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum986 (mem252 Elkies28.K28Z002.datum986 hm0) ⟨50403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum987 (mem252 Elkies28.K28Z002.datum987 hm1) ⟨50404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum988 (mem252 Elkies28.K28Z002.datum988 hm2) ⟨50405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142064

namespace Row142065
local instance : Fact (Nat.Prime 618437) := ⟨Elkies28.K28Z002.datum989.prime⟩
noncomputable def split : SplitData 618437 where
  t0 := Elkies28.K28Z002.datum989.translatedRoot
  t1 := Elkies28.K28Z002.datum990.translatedRoot
  t2 := Elkies28.K28Z002.datum991.translatedRoot
  exponent := Elkies28.K28Z002.datum989.exponent
  root0 := Elkies28.K28Z002.datum989.root
  root1 := Elkies28.K28Z002.datum990.root
  root2 := Elkies28.K28Z002.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50406, by decide⟩ ⟨50407, by decide⟩ ⟨50408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142065) = [(50406, 2), (50407, 2), (50408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum989 (mem252 Elkies28.K28Z002.datum989 hm0) ⟨50406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum990 (mem252 Elkies28.K28Z002.datum990 hm1) ⟨50407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum991 (mem252 Elkies28.K28Z002.datum991 hm2) ⟨50408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142065

namespace Row142066
local instance : Fact (Nat.Prime 618547) := ⟨Elkies28.K28Z002.datum993.prime⟩
noncomputable def split : SplitData 618547 where
  t0 := Elkies28.K28Z002.datum993.translatedRoot
  t1 := Elkies28.K28Z002.datum994.translatedRoot
  t2 := Elkies28.K28Z002.datum995.translatedRoot
  exponent := Elkies28.K28Z002.datum993.exponent
  root0 := Elkies28.K28Z002.datum993.root
  root1 := Elkies28.K28Z002.datum994.root
  root2 := Elkies28.K28Z002.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50410, by decide⟩ ⟨50411, by decide⟩ ⟨50412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142066) = [(50410, 2), (50411, 2), (50412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum993 (mem252 Elkies28.K28Z002.datum993 hm0) ⟨50410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum994 (mem252 Elkies28.K28Z002.datum994 hm1) ⟨50411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum995 (mem252 Elkies28.K28Z002.datum995 hm2) ⟨50412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142066

namespace Row142067
local instance : Fact (Nat.Prime 618581) := ⟨Elkies28.K28Z002.datum998.prime⟩
noncomputable def split : SplitData 618581 where
  t0 := Elkies28.K28Z002.datum998.translatedRoot
  t1 := Elkies28.K28Z002.datum999.translatedRoot
  t2 := Elkies28.K28Z003.datum000.translatedRoot
  exponent := Elkies28.K28Z002.datum998.exponent
  root0 := Elkies28.K28Z002.datum998.root
  root1 := Elkies28.K28Z002.datum999.root
  root2 := Elkies28.K28Z003.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50415, by decide⟩ ⟨50416, by decide⟩ ⟨50417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142067) = [(50415, 2), (50416, 2), (50417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum998 (mem252 Elkies28.K28Z002.datum998 hm0) ⟨50415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum999 (mem252 Elkies28.K28Z002.datum999 hm1) ⟨50416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum000 (mem252 Elkies28.K28Z003.datum000 hm2) ⟨50417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142067

namespace Row142068
local instance : Fact (Nat.Prime 618833) := ⟨Elkies28.K28Z003.datum005.prime⟩
noncomputable def split : SplitData 618833 where
  t0 := Elkies28.K28Z003.datum005.translatedRoot
  t1 := Elkies28.K28Z003.datum006.translatedRoot
  t2 := Elkies28.K28Z003.datum007.translatedRoot
  exponent := Elkies28.K28Z003.datum005.exponent
  root0 := Elkies28.K28Z003.datum005.root
  root1 := Elkies28.K28Z003.datum006.root
  root2 := Elkies28.K28Z003.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50422, by decide⟩ ⟨50423, by decide⟩ ⟨50424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142068) = [(50422, 2), (50423, 2), (50424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum005 (mem252 Elkies28.K28Z003.datum005 hm0) ⟨50422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum006 (mem252 Elkies28.K28Z003.datum006 hm1) ⟨50423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum007 (mem252 Elkies28.K28Z003.datum007 hm2) ⟨50424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142068

namespace Row142069
local instance : Fact (Nat.Prime 618941) := ⟨Elkies28.K28Z003.datum014.prime⟩
noncomputable def split : SplitData 618941 where
  t0 := Elkies28.K28Z003.datum014.translatedRoot
  t1 := Elkies28.K28Z003.datum015.translatedRoot
  t2 := Elkies28.K28Z003.datum016.translatedRoot
  exponent := Elkies28.K28Z003.datum014.exponent
  root0 := Elkies28.K28Z003.datum014.root
  root1 := Elkies28.K28Z003.datum015.root
  root2 := Elkies28.K28Z003.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50431, by decide⟩ ⟨50432, by decide⟩ ⟨50433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142069) = [(50431, 2), (50432, 2), (50433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum014 (mem252 Elkies28.K28Z003.datum014 hm0) ⟨50431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum015 (mem252 Elkies28.K28Z003.datum015 hm1) ⟨50432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum016 (mem252 Elkies28.K28Z003.datum016 hm2) ⟨50433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142069

namespace Row142070
local instance : Fact (Nat.Prime 619139) := ⟨Elkies28.K28Z003.datum028.prime⟩
noncomputable def split : SplitData 619139 where
  t0 := Elkies28.K28Z003.datum028.translatedRoot
  t1 := Elkies28.K28Z003.datum029.translatedRoot
  t2 := Elkies28.K28Z003.datum030.translatedRoot
  exponent := Elkies28.K28Z003.datum028.exponent
  root0 := Elkies28.K28Z003.datum028.root
  root1 := Elkies28.K28Z003.datum029.root
  root2 := Elkies28.K28Z003.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50445, by decide⟩ ⟨50446, by decide⟩ ⟨50447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142070) = [(50445, 2), (50446, 2), (50447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum028 (mem252 Elkies28.K28Z003.datum028 hm0) ⟨50445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum029 (mem252 Elkies28.K28Z003.datum029 hm1) ⟨50446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum030 (mem252 Elkies28.K28Z003.datum030 hm2) ⟨50447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142070

namespace Row142071
local instance : Fact (Nat.Prime 619187) := ⟨Elkies28.K28Z003.datum033.prime⟩
noncomputable def split : SplitData 619187 where
  t0 := Elkies28.K28Z003.datum033.translatedRoot
  t1 := Elkies28.K28Z003.datum034.translatedRoot
  t2 := Elkies28.K28Z003.datum035.translatedRoot
  exponent := Elkies28.K28Z003.datum033.exponent
  root0 := Elkies28.K28Z003.datum033.root
  root1 := Elkies28.K28Z003.datum034.root
  root2 := Elkies28.K28Z003.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50450, by decide⟩ ⟨50451, by decide⟩ ⟨50452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142071) = [(50450, 2), (50451, 2), (50452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum033 (mem252 Elkies28.K28Z003.datum033 hm0) ⟨50450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum034 (mem252 Elkies28.K28Z003.datum034 hm1) ⟨50451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum035 (mem252 Elkies28.K28Z003.datum035 hm2) ⟨50452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142071

namespace Row142072
local instance : Fact (Nat.Prime 619207) := ⟨Elkies28.K28Z003.datum037.prime⟩
noncomputable def split : SplitData 619207 where
  t0 := Elkies28.K28Z003.datum037.translatedRoot
  t1 := Elkies28.K28Z003.datum038.translatedRoot
  t2 := Elkies28.K28Z003.datum039.translatedRoot
  exponent := Elkies28.K28Z003.datum037.exponent
  root0 := Elkies28.K28Z003.datum037.root
  root1 := Elkies28.K28Z003.datum038.root
  root2 := Elkies28.K28Z003.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50454, by decide⟩ ⟨50455, by decide⟩ ⟨50456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142072) = [(50454, 2), (50455, 2), (50456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum037 (mem252 Elkies28.K28Z003.datum037 hm0) ⟨50454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum038 (mem252 Elkies28.K28Z003.datum038 hm1) ⟨50455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum039 (mem252 Elkies28.K28Z003.datum039 hm2) ⟨50456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142072

namespace Row142073
local instance : Fact (Nat.Prime 619273) := ⟨Elkies28.K28Z003.datum042.prime⟩
noncomputable def split : SplitData 619273 where
  t0 := Elkies28.K28Z003.datum042.translatedRoot
  t1 := Elkies28.K28Z003.datum043.translatedRoot
  t2 := Elkies28.K28Z003.datum044.translatedRoot
  exponent := Elkies28.K28Z003.datum042.exponent
  root0 := Elkies28.K28Z003.datum042.root
  root1 := Elkies28.K28Z003.datum043.root
  root2 := Elkies28.K28Z003.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50459, by decide⟩ ⟨50460, by decide⟩ ⟨50461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142073) = [(50459, 2), (50460, 2), (50461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum042 (mem252 Elkies28.K28Z003.datum042 hm0) ⟨50459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum043 (mem252 Elkies28.K28Z003.datum043 hm1) ⟨50460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum044 (mem252 Elkies28.K28Z003.datum044 hm2) ⟨50461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142073

namespace Row142074
local instance : Fact (Nat.Prime 619313) := ⟨Elkies28.K28Z003.datum048.prime⟩
noncomputable def split : SplitData 619313 where
  t0 := Elkies28.K28Z003.datum048.translatedRoot
  t1 := Elkies28.K28Z003.datum049.translatedRoot
  t2 := Elkies28.K28Z003.datum050.translatedRoot
  exponent := Elkies28.K28Z003.datum048.exponent
  root0 := Elkies28.K28Z003.datum048.root
  root1 := Elkies28.K28Z003.datum049.root
  root2 := Elkies28.K28Z003.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50465, by decide⟩ ⟨50466, by decide⟩ ⟨50467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142074) = [(50465, 2), (50466, 2), (50467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum048 (mem252 Elkies28.K28Z003.datum048 hm0) ⟨50465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum049 (mem252 Elkies28.K28Z003.datum049 hm1) ⟨50466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum050 (mem252 Elkies28.K28Z003.datum050 hm2) ⟨50467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142074

namespace Row142075
local instance : Fact (Nat.Prime 619573) := ⟨Elkies28.K28Z003.datum058.prime⟩
noncomputable def split : SplitData 619573 where
  t0 := Elkies28.K28Z003.datum058.translatedRoot
  t1 := Elkies28.K28Z003.datum059.translatedRoot
  t2 := Elkies28.K28Z003.datum060.translatedRoot
  exponent := Elkies28.K28Z003.datum058.exponent
  root0 := Elkies28.K28Z003.datum058.root
  root1 := Elkies28.K28Z003.datum059.root
  root2 := Elkies28.K28Z003.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50475, by decide⟩ ⟨50476, by decide⟩ ⟨50477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142075) = [(50475, 2), (50476, 2), (50477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum058 (mem252 Elkies28.K28Z003.datum058 hm0) ⟨50475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum059 (mem252 Elkies28.K28Z003.datum059 hm1) ⟨50476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum060 (mem252 Elkies28.K28Z003.datum060 hm2) ⟨50477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142075

namespace Row142076
local instance : Fact (Nat.Prime 619687) := ⟨Elkies28.K28Z003.datum066.prime⟩
noncomputable def split : SplitData 619687 where
  t0 := Elkies28.K28Z003.datum066.translatedRoot
  t1 := Elkies28.K28Z003.datum067.translatedRoot
  t2 := Elkies28.K28Z003.datum068.translatedRoot
  exponent := Elkies28.K28Z003.datum066.exponent
  root0 := Elkies28.K28Z003.datum066.root
  root1 := Elkies28.K28Z003.datum067.root
  root2 := Elkies28.K28Z003.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50483, by decide⟩ ⟨50484, by decide⟩ ⟨50485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142076) = [(50483, 2), (50484, 2), (50485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum066 (mem252 Elkies28.K28Z003.datum066 hm0) ⟨50483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum067 (mem252 Elkies28.K28Z003.datum067 hm1) ⟨50484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum068 (mem252 Elkies28.K28Z003.datum068 hm2) ⟨50485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142076

namespace Row142077
local instance : Fact (Nat.Prime 619693) := ⟨Elkies28.K28Z003.datum069.prime⟩
noncomputable def split : SplitData 619693 where
  t0 := Elkies28.K28Z003.datum069.translatedRoot
  t1 := Elkies28.K28Z003.datum070.translatedRoot
  t2 := Elkies28.K28Z003.datum071.translatedRoot
  exponent := Elkies28.K28Z003.datum069.exponent
  root0 := Elkies28.K28Z003.datum069.root
  root1 := Elkies28.K28Z003.datum070.root
  root2 := Elkies28.K28Z003.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50486, by decide⟩ ⟨50487, by decide⟩ ⟨50488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142077) = [(50486, 2), (50487, 2), (50488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum069 (mem252 Elkies28.K28Z003.datum069 hm0) ⟨50486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum070 (mem252 Elkies28.K28Z003.datum070 hm1) ⟨50487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum071 (mem252 Elkies28.K28Z003.datum071 hm2) ⟨50488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142077

namespace Row142078
local instance : Fact (Nat.Prime 619739) := ⟨Elkies28.K28Z003.datum072.prime⟩
noncomputable def split : SplitData 619739 where
  t0 := Elkies28.K28Z003.datum072.translatedRoot
  t1 := Elkies28.K28Z003.datum073.translatedRoot
  t2 := Elkies28.K28Z003.datum074.translatedRoot
  exponent := Elkies28.K28Z003.datum072.exponent
  root0 := Elkies28.K28Z003.datum072.root
  root1 := Elkies28.K28Z003.datum073.root
  root2 := Elkies28.K28Z003.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50489, by decide⟩ ⟨50490, by decide⟩ ⟨50491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142078) = [(50489, 2), (50490, 2), (50491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum072 (mem252 Elkies28.K28Z003.datum072 hm0) ⟨50489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum073 (mem252 Elkies28.K28Z003.datum073 hm1) ⟨50490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum074 (mem252 Elkies28.K28Z003.datum074 hm2) ⟨50491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142078

namespace Row142079
local instance : Fact (Nat.Prime 619813) := ⟨Elkies28.K28Z003.datum081.prime⟩
noncomputable def split : SplitData 619813 where
  t0 := Elkies28.K28Z003.datum081.translatedRoot
  t1 := Elkies28.K28Z003.datum082.translatedRoot
  t2 := Elkies28.K28Z003.datum083.translatedRoot
  exponent := Elkies28.K28Z003.datum081.exponent
  root0 := Elkies28.K28Z003.datum081.root
  root1 := Elkies28.K28Z003.datum082.root
  root2 := Elkies28.K28Z003.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50498, by decide⟩ ⟨50499, by decide⟩ ⟨50500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142079) = [(50498, 2), (50499, 2), (50500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum081 (mem252 Elkies28.K28Z003.datum081 hm0) ⟨50498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum082 (mem252 Elkies28.K28Z003.datum082 hm1) ⟨50499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum083 (mem252 Elkies28.K28Z003.datum083 hm2) ⟨50500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142079

namespace Row142080
local instance : Fact (Nat.Prime 619819) := ⟨Elkies28.K28Z003.datum084.prime⟩
noncomputable def split : SplitData 619819 where
  t0 := Elkies28.K28Z003.datum084.translatedRoot
  t1 := Elkies28.K28Z003.datum085.translatedRoot
  t2 := Elkies28.K28Z003.datum086.translatedRoot
  exponent := Elkies28.K28Z003.datum084.exponent
  root0 := Elkies28.K28Z003.datum084.root
  root1 := Elkies28.K28Z003.datum085.root
  root2 := Elkies28.K28Z003.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50501, by decide⟩ ⟨50502, by decide⟩ ⟨50503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142080) = [(50501, 2), (50502, 2), (50503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum084 (mem252 Elkies28.K28Z003.datum084 hm0) ⟨50501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum085 (mem252 Elkies28.K28Z003.datum085 hm1) ⟨50502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum086 (mem252 Elkies28.K28Z003.datum086 hm2) ⟨50503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142080

namespace Row142081
local instance : Fact (Nat.Prime 619967) := ⟨Elkies28.K28Z003.datum091.prime⟩
noncomputable def split : SplitData 619967 where
  t0 := Elkies28.K28Z003.datum091.translatedRoot
  t1 := Elkies28.K28Z003.datum092.translatedRoot
  t2 := Elkies28.K28Z003.datum093.translatedRoot
  exponent := Elkies28.K28Z003.datum091.exponent
  root0 := Elkies28.K28Z003.datum091.root
  root1 := Elkies28.K28Z003.datum092.root
  root2 := Elkies28.K28Z003.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50508, by decide⟩ ⟨50509, by decide⟩ ⟨50510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142081) = [(50508, 2), (50509, 2), (50510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum091 (mem252 Elkies28.K28Z003.datum091 hm0) ⟨50508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum092 (mem252 Elkies28.K28Z003.datum092 hm1) ⟨50509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum093 (mem252 Elkies28.K28Z003.datum093 hm2) ⟨50510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142081

namespace Row142082
local instance : Fact (Nat.Prime 619987) := ⟨Elkies28.K28Z003.datum095.prime⟩
noncomputable def split : SplitData 619987 where
  t0 := Elkies28.K28Z003.datum095.translatedRoot
  t1 := Elkies28.K28Z003.datum096.translatedRoot
  t2 := Elkies28.K28Z003.datum097.translatedRoot
  exponent := Elkies28.K28Z003.datum095.exponent
  root0 := Elkies28.K28Z003.datum095.root
  root1 := Elkies28.K28Z003.datum096.root
  root2 := Elkies28.K28Z003.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50512, by decide⟩ ⟨50513, by decide⟩ ⟨50514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142082) = [(50512, 2), (50513, 2), (50514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum095 (mem252 Elkies28.K28Z003.datum095 hm0) ⟨50512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum096 (mem252 Elkies28.K28Z003.datum096 hm1) ⟨50513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum097 (mem252 Elkies28.K28Z003.datum097 hm2) ⟨50514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142082

namespace Row142083
local instance : Fact (Nat.Prime 620171) := ⟨Elkies28.K28Z003.datum102.prime⟩
noncomputable def split : SplitData 620171 where
  t0 := Elkies28.K28Z003.datum102.translatedRoot
  t1 := Elkies28.K28Z003.datum103.translatedRoot
  t2 := Elkies28.K28Z003.datum104.translatedRoot
  exponent := Elkies28.K28Z003.datum102.exponent
  root0 := Elkies28.K28Z003.datum102.root
  root1 := Elkies28.K28Z003.datum103.root
  root2 := Elkies28.K28Z003.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50519, by decide⟩ ⟨50520, by decide⟩ ⟨50521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142083) = [(50519, 2), (50520, 2), (50521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum102 (mem252 Elkies28.K28Z003.datum102 hm0) ⟨50519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum103 (mem252 Elkies28.K28Z003.datum103 hm1) ⟨50520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum104 (mem252 Elkies28.K28Z003.datum104 hm2) ⟨50521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142083

namespace Row142084
local instance : Fact (Nat.Prime 620317) := ⟨Elkies28.K28Z003.datum111.prime⟩
noncomputable def split : SplitData 620317 where
  t0 := Elkies28.K28Z003.datum111.translatedRoot
  t1 := Elkies28.K28Z003.datum112.translatedRoot
  t2 := Elkies28.K28Z003.datum113.translatedRoot
  exponent := Elkies28.K28Z003.datum111.exponent
  root0 := Elkies28.K28Z003.datum111.root
  root1 := Elkies28.K28Z003.datum112.root
  root2 := Elkies28.K28Z003.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50528, by decide⟩ ⟨50529, by decide⟩ ⟨50530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142084) = [(50528, 2), (50529, 2), (50530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum111 (mem252 Elkies28.K28Z003.datum111 hm0) ⟨50528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum112 (mem252 Elkies28.K28Z003.datum112 hm1) ⟨50529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum113 (mem252 Elkies28.K28Z003.datum113 hm2) ⟨50530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142084

namespace Row142085
local instance : Fact (Nat.Prime 620461) := ⟨Elkies28.K28Z003.datum120.prime⟩
noncomputable def split : SplitData 620461 where
  t0 := Elkies28.K28Z003.datum120.translatedRoot
  t1 := Elkies28.K28Z003.datum121.translatedRoot
  t2 := Elkies28.K28Z003.datum122.translatedRoot
  exponent := Elkies28.K28Z003.datum120.exponent
  root0 := Elkies28.K28Z003.datum120.root
  root1 := Elkies28.K28Z003.datum121.root
  root2 := Elkies28.K28Z003.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50537, by decide⟩ ⟨50538, by decide⟩ ⟨50539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142085) = [(50537, 2), (50538, 2), (50539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum120 (mem252 Elkies28.K28Z003.datum120 hm0) ⟨50537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum121 (mem252 Elkies28.K28Z003.datum121 hm1) ⟨50538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum122 (mem252 Elkies28.K28Z003.datum122 hm2) ⟨50539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142085

namespace Row142086
local instance : Fact (Nat.Prime 620639) := ⟨Elkies28.K28Z003.datum131.prime⟩
noncomputable def split : SplitData 620639 where
  t0 := Elkies28.K28Z003.datum131.translatedRoot
  t1 := Elkies28.K28Z003.datum132.translatedRoot
  t2 := Elkies28.K28Z003.datum133.translatedRoot
  exponent := Elkies28.K28Z003.datum131.exponent
  root0 := Elkies28.K28Z003.datum131.root
  root1 := Elkies28.K28Z003.datum132.root
  root2 := Elkies28.K28Z003.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50548, by decide⟩ ⟨50549, by decide⟩ ⟨50550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142086) = [(50548, 2), (50549, 2), (50550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum131 (mem252 Elkies28.K28Z003.datum131 hm0) ⟨50548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum132 (mem252 Elkies28.K28Z003.datum132 hm1) ⟨50549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum133 (mem252 Elkies28.K28Z003.datum133 hm2) ⟨50550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142086

namespace Row142087
local instance : Fact (Nat.Prime 620689) := ⟨Elkies28.K28Z003.datum137.prime⟩
noncomputable def split : SplitData 620689 where
  t0 := Elkies28.K28Z003.datum137.translatedRoot
  t1 := Elkies28.K28Z003.datum138.translatedRoot
  t2 := Elkies28.K28Z003.datum139.translatedRoot
  exponent := Elkies28.K28Z003.datum137.exponent
  root0 := Elkies28.K28Z003.datum137.root
  root1 := Elkies28.K28Z003.datum138.root
  root2 := Elkies28.K28Z003.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50554, by decide⟩ ⟨50555, by decide⟩ ⟨50556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142087) = [(50554, 2), (50555, 2), (50556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum137 (mem252 Elkies28.K28Z003.datum137 hm0) ⟨50554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum138 (mem252 Elkies28.K28Z003.datum138 hm1) ⟨50555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum139 (mem252 Elkies28.K28Z003.datum139 hm2) ⟨50556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142087

namespace Row142088
local instance : Fact (Nat.Prime 620771) := ⟨Elkies28.K28Z003.datum143.prime⟩
noncomputable def split : SplitData 620771 where
  t0 := Elkies28.K28Z003.datum143.translatedRoot
  t1 := Elkies28.K28Z003.datum144.translatedRoot
  t2 := Elkies28.K28Z003.datum145.translatedRoot
  exponent := Elkies28.K28Z003.datum143.exponent
  root0 := Elkies28.K28Z003.datum143.root
  root1 := Elkies28.K28Z003.datum144.root
  root2 := Elkies28.K28Z003.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50560, by decide⟩ ⟨50561, by decide⟩ ⟨50562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142088) = [(50560, 2), (50561, 2), (50562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum143 (mem252 Elkies28.K28Z003.datum143 hm0) ⟨50560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum144 (mem252 Elkies28.K28Z003.datum144 hm1) ⟨50561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum145 (mem252 Elkies28.K28Z003.datum145 hm2) ⟨50562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142088

namespace Row142089
local instance : Fact (Nat.Prime 621083) := ⟨Elkies28.K28Z003.datum158.prime⟩
noncomputable def split : SplitData 621083 where
  t0 := Elkies28.K28Z003.datum158.translatedRoot
  t1 := Elkies28.K28Z003.datum159.translatedRoot
  t2 := Elkies28.K28Z003.datum160.translatedRoot
  exponent := Elkies28.K28Z003.datum158.exponent
  root0 := Elkies28.K28Z003.datum158.root
  root1 := Elkies28.K28Z003.datum159.root
  root2 := Elkies28.K28Z003.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50575, by decide⟩ ⟨50576, by decide⟩ ⟨50577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142089) = [(50575, 2), (50576, 2), (50577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum158 (mem252 Elkies28.K28Z003.datum158 hm0) ⟨50575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum159 (mem252 Elkies28.K28Z003.datum159 hm1) ⟨50576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum160 (mem252 Elkies28.K28Z003.datum160 hm2) ⟨50577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142089

namespace Row142090
local instance : Fact (Nat.Prime 621227) := ⟨Elkies28.K28Z003.datum165.prime⟩
noncomputable def split : SplitData 621227 where
  t0 := Elkies28.K28Z003.datum165.translatedRoot
  t1 := Elkies28.K28Z003.datum166.translatedRoot
  t2 := Elkies28.K28Z003.datum167.translatedRoot
  exponent := Elkies28.K28Z003.datum165.exponent
  root0 := Elkies28.K28Z003.datum165.root
  root1 := Elkies28.K28Z003.datum166.root
  root2 := Elkies28.K28Z003.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50582, by decide⟩ ⟨50583, by decide⟩ ⟨50584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142090) = [(50582, 2), (50583, 2), (50584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum165 (mem252 Elkies28.K28Z003.datum165 hm0) ⟨50582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum166 (mem252 Elkies28.K28Z003.datum166 hm1) ⟨50583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum167 (mem252 Elkies28.K28Z003.datum167 hm2) ⟨50584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142090

namespace Row142091
local instance : Fact (Nat.Prime 621239) := ⟨Elkies28.K28Z003.datum168.prime⟩
noncomputable def split : SplitData 621239 where
  t0 := Elkies28.K28Z003.datum168.translatedRoot
  t1 := Elkies28.K28Z003.datum169.translatedRoot
  t2 := Elkies28.K28Z003.datum170.translatedRoot
  exponent := Elkies28.K28Z003.datum168.exponent
  root0 := Elkies28.K28Z003.datum168.root
  root1 := Elkies28.K28Z003.datum169.root
  root2 := Elkies28.K28Z003.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50585, by decide⟩ ⟨50586, by decide⟩ ⟨50587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142091) = [(50585, 2), (50586, 2), (50587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ Elkies28.K28C252.rawData := by simp [Elkies28.K28C252.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum168 (mem252 Elkies28.K28Z003.datum168 hm0) ⟨50585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum169 (mem252 Elkies28.K28Z003.datum169 hm1) ⟨50586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum170 (mem252 Elkies28.K28Z003.datum170 hm2) ⟨50587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142091

namespace Row142092
local instance : Fact (Nat.Prime 621611) := ⟨Elkies28.K28Z003.datum187.prime⟩
noncomputable def split : SplitData 621611 where
  t0 := Elkies28.K28Z003.datum187.translatedRoot
  t1 := Elkies28.K28Z003.datum188.translatedRoot
  t2 := Elkies28.K28Z003.datum189.translatedRoot
  exponent := Elkies28.K28Z003.datum187.exponent
  root0 := Elkies28.K28Z003.datum187.root
  root1 := Elkies28.K28Z003.datum188.root
  root2 := Elkies28.K28Z003.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50604, by decide⟩ ⟨50605, by decide⟩ ⟨50606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142092) = [(50604, 2), (50605, 2), (50606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum187 (mem253 Elkies28.K28Z003.datum187 hm0) ⟨50604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum188 (mem253 Elkies28.K28Z003.datum188 hm1) ⟨50605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum189 (mem253 Elkies28.K28Z003.datum189 hm2) ⟨50606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142092

namespace Row142093
local instance : Fact (Nat.Prime 621617) := ⟨Elkies28.K28Z003.datum190.prime⟩
noncomputable def split : SplitData 621617 where
  t0 := Elkies28.K28Z003.datum190.translatedRoot
  t1 := Elkies28.K28Z003.datum191.translatedRoot
  t2 := Elkies28.K28Z003.datum192.translatedRoot
  exponent := Elkies28.K28Z003.datum190.exponent
  root0 := Elkies28.K28Z003.datum190.root
  root1 := Elkies28.K28Z003.datum191.root
  root2 := Elkies28.K28Z003.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50607, by decide⟩ ⟨50608, by decide⟩ ⟨50609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142093) = [(50607, 2), (50608, 2), (50609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum190 (mem253 Elkies28.K28Z003.datum190 hm0) ⟨50607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum191 (mem253 Elkies28.K28Z003.datum191 hm1) ⟨50608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum192 (mem253 Elkies28.K28Z003.datum192 hm2) ⟨50609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142093

namespace Row142094
local instance : Fact (Nat.Prime 621641) := ⟨Elkies28.K28Z003.datum195.prime⟩
noncomputable def split : SplitData 621641 where
  t0 := Elkies28.K28Z003.datum195.translatedRoot
  t1 := Elkies28.K28Z003.datum196.translatedRoot
  t2 := Elkies28.K28Z003.datum197.translatedRoot
  exponent := Elkies28.K28Z003.datum195.exponent
  root0 := Elkies28.K28Z003.datum195.root
  root1 := Elkies28.K28Z003.datum196.root
  root2 := Elkies28.K28Z003.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50612, by decide⟩ ⟨50613, by decide⟩ ⟨50614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142094) = [(50612, 2), (50613, 2), (50614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum195 (mem253 Elkies28.K28Z003.datum195 hm0) ⟨50612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum196 (mem253 Elkies28.K28Z003.datum196 hm1) ⟨50613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum197 (mem253 Elkies28.K28Z003.datum197 hm2) ⟨50614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142094

namespace Row142095
local instance : Fact (Nat.Prime 621923) := ⟨Elkies28.K28Z003.datum210.prime⟩
noncomputable def split : SplitData 621923 where
  t0 := Elkies28.K28Z003.datum210.translatedRoot
  t1 := Elkies28.K28Z003.datum211.translatedRoot
  t2 := Elkies28.K28Z003.datum212.translatedRoot
  exponent := Elkies28.K28Z003.datum210.exponent
  root0 := Elkies28.K28Z003.datum210.root
  root1 := Elkies28.K28Z003.datum211.root
  root2 := Elkies28.K28Z003.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50627, by decide⟩ ⟨50628, by decide⟩ ⟨50629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142095) = [(50627, 2), (50628, 2), (50629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum210 (mem253 Elkies28.K28Z003.datum210 hm0) ⟨50627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum211 (mem253 Elkies28.K28Z003.datum211 hm1) ⟨50628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum212 (mem253 Elkies28.K28Z003.datum212 hm2) ⟨50629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142095

namespace Row142096
local instance : Fact (Nat.Prime 621983) := ⟨Elkies28.K28Z003.datum214.prime⟩
noncomputable def split : SplitData 621983 where
  t0 := Elkies28.K28Z003.datum214.translatedRoot
  t1 := Elkies28.K28Z003.datum215.translatedRoot
  t2 := Elkies28.K28Z003.datum216.translatedRoot
  exponent := Elkies28.K28Z003.datum214.exponent
  root0 := Elkies28.K28Z003.datum214.root
  root1 := Elkies28.K28Z003.datum215.root
  root2 := Elkies28.K28Z003.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50631, by decide⟩ ⟨50632, by decide⟩ ⟨50633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142096) = [(50631, 2), (50632, 2), (50633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum214 (mem253 Elkies28.K28Z003.datum214 hm0) ⟨50631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum215 (mem253 Elkies28.K28Z003.datum215 hm1) ⟨50632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum216 (mem253 Elkies28.K28Z003.datum216 hm2) ⟨50633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142096

namespace Row142097
local instance : Fact (Nat.Prime 622051) := ⟨Elkies28.K28Z003.datum220.prime⟩
noncomputable def split : SplitData 622051 where
  t0 := Elkies28.K28Z003.datum220.translatedRoot
  t1 := Elkies28.K28Z003.datum221.translatedRoot
  t2 := Elkies28.K28Z003.datum222.translatedRoot
  exponent := Elkies28.K28Z003.datum220.exponent
  root0 := Elkies28.K28Z003.datum220.root
  root1 := Elkies28.K28Z003.datum221.root
  root2 := Elkies28.K28Z003.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50637, by decide⟩ ⟨50638, by decide⟩ ⟨50639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142097) = [(50637, 2), (50638, 2), (50639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum220 (mem253 Elkies28.K28Z003.datum220 hm0) ⟨50637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum221 (mem253 Elkies28.K28Z003.datum221 hm1) ⟨50638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum222 (mem253 Elkies28.K28Z003.datum222 hm2) ⟨50639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142097

namespace Row142098
local instance : Fact (Nat.Prime 622091) := ⟨Elkies28.K28Z003.datum225.prime⟩
noncomputable def split : SplitData 622091 where
  t0 := Elkies28.K28Z003.datum225.translatedRoot
  t1 := Elkies28.K28Z003.datum226.translatedRoot
  t2 := Elkies28.K28Z003.datum227.translatedRoot
  exponent := Elkies28.K28Z003.datum225.exponent
  root0 := Elkies28.K28Z003.datum225.root
  root1 := Elkies28.K28Z003.datum226.root
  root2 := Elkies28.K28Z003.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50642, by decide⟩ ⟨50643, by decide⟩ ⟨50644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142098) = [(50642, 2), (50643, 2), (50644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum225 (mem253 Elkies28.K28Z003.datum225 hm0) ⟨50642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum226 (mem253 Elkies28.K28Z003.datum226 hm1) ⟨50643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum227 (mem253 Elkies28.K28Z003.datum227 hm2) ⟨50644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142098

namespace Row142099
local instance : Fact (Nat.Prime 622103) := ⟨Elkies28.K28Z003.datum228.prime⟩
noncomputable def split : SplitData 622103 where
  t0 := Elkies28.K28Z003.datum228.translatedRoot
  t1 := Elkies28.K28Z003.datum229.translatedRoot
  t2 := Elkies28.K28Z003.datum230.translatedRoot
  exponent := Elkies28.K28Z003.datum228.exponent
  root0 := Elkies28.K28Z003.datum228.root
  root1 := Elkies28.K28Z003.datum229.root
  root2 := Elkies28.K28Z003.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50645, by decide⟩ ⟨50646, by decide⟩ ⟨50647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142099) = [(50645, 2), (50646, 2), (50647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum228 (mem253 Elkies28.K28Z003.datum228 hm0) ⟨50645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum229 (mem253 Elkies28.K28Z003.datum229 hm1) ⟨50646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum230 (mem253 Elkies28.K28Z003.datum230 hm2) ⟨50647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142099

namespace Row142100
local instance : Fact (Nat.Prime 622133) := ⟨Elkies28.K28Z003.datum233.prime⟩
noncomputable def split : SplitData 622133 where
  t0 := Elkies28.K28Z003.datum233.translatedRoot
  t1 := Elkies28.K28Z003.datum234.translatedRoot
  t2 := Elkies28.K28Z003.datum235.translatedRoot
  exponent := Elkies28.K28Z003.datum233.exponent
  root0 := Elkies28.K28Z003.datum233.root
  root1 := Elkies28.K28Z003.datum234.root
  root2 := Elkies28.K28Z003.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50650, by decide⟩ ⟨50651, by decide⟩ ⟨50652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142100) = [(50650, 2), (50651, 2), (50652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum233 (mem253 Elkies28.K28Z003.datum233 hm0) ⟨50650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum234 (mem253 Elkies28.K28Z003.datum234 hm1) ⟨50651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum235 (mem253 Elkies28.K28Z003.datum235 hm2) ⟨50652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142100

namespace Row142101
local instance : Fact (Nat.Prime 622313) := ⟨Elkies28.K28Z003.datum240.prime⟩
noncomputable def split : SplitData 622313 where
  t0 := Elkies28.K28Z003.datum240.translatedRoot
  t1 := Elkies28.K28Z003.datum241.translatedRoot
  t2 := Elkies28.K28Z003.datum242.translatedRoot
  exponent := Elkies28.K28Z003.datum240.exponent
  root0 := Elkies28.K28Z003.datum240.root
  root1 := Elkies28.K28Z003.datum241.root
  root2 := Elkies28.K28Z003.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50657, by decide⟩ ⟨50658, by decide⟩ ⟨50659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142101) = [(50657, 2), (50658, 2), (50659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum240 (mem253 Elkies28.K28Z003.datum240 hm0) ⟨50657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum241 (mem253 Elkies28.K28Z003.datum241 hm1) ⟨50658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum242 (mem253 Elkies28.K28Z003.datum242 hm2) ⟨50659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142101

namespace Row142102
local instance : Fact (Nat.Prime 622367) := ⟨Elkies28.K28Z003.datum246.prime⟩
noncomputable def split : SplitData 622367 where
  t0 := Elkies28.K28Z003.datum246.translatedRoot
  t1 := Elkies28.K28Z003.datum247.translatedRoot
  t2 := Elkies28.K28Z003.datum248.translatedRoot
  exponent := Elkies28.K28Z003.datum246.exponent
  root0 := Elkies28.K28Z003.datum246.root
  root1 := Elkies28.K28Z003.datum247.root
  root2 := Elkies28.K28Z003.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50663, by decide⟩ ⟨50664, by decide⟩ ⟨50665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142102) = [(50663, 2), (50664, 2), (50665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum246 (mem253 Elkies28.K28Z003.datum246 hm0) ⟨50663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum247 (mem253 Elkies28.K28Z003.datum247 hm1) ⟨50664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum248 (mem253 Elkies28.K28Z003.datum248 hm2) ⟨50665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142102

namespace Row142103
local instance : Fact (Nat.Prime 622397) := ⟨Elkies28.K28Z003.datum249.prime⟩
noncomputable def split : SplitData 622397 where
  t0 := Elkies28.K28Z003.datum249.translatedRoot
  t1 := Elkies28.K28Z003.datum250.translatedRoot
  t2 := Elkies28.K28Z003.datum251.translatedRoot
  exponent := Elkies28.K28Z003.datum249.exponent
  root0 := Elkies28.K28Z003.datum249.root
  root1 := Elkies28.K28Z003.datum250.root
  root2 := Elkies28.K28Z003.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50666, by decide⟩ ⟨50667, by decide⟩ ⟨50668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142103) = [(50666, 2), (50667, 2), (50668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum249 (mem253 Elkies28.K28Z003.datum249 hm0) ⟨50666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum250 (mem253 Elkies28.K28Z003.datum250 hm1) ⟨50667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum251 (mem253 Elkies28.K28Z003.datum251 hm2) ⟨50668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142103

namespace Row142104
local instance : Fact (Nat.Prime 622481) := ⟨Elkies28.K28Z003.datum253.prime⟩
noncomputable def split : SplitData 622481 where
  t0 := Elkies28.K28Z003.datum253.translatedRoot
  t1 := Elkies28.K28Z003.datum254.translatedRoot
  t2 := Elkies28.K28Z003.datum255.translatedRoot
  exponent := Elkies28.K28Z003.datum253.exponent
  root0 := Elkies28.K28Z003.datum253.root
  root1 := Elkies28.K28Z003.datum254.root
  root2 := Elkies28.K28Z003.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50670, by decide⟩ ⟨50671, by decide⟩ ⟨50672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142104) = [(50670, 2), (50671, 2), (50672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum253 (mem253 Elkies28.K28Z003.datum253 hm0) ⟨50670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum254 (mem253 Elkies28.K28Z003.datum254 hm1) ⟨50671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum255 (mem253 Elkies28.K28Z003.datum255 hm2) ⟨50672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142104

namespace Row142105
local instance : Fact (Nat.Prime 622547) := ⟨Elkies28.K28Z003.datum261.prime⟩
noncomputable def split : SplitData 622547 where
  t0 := Elkies28.K28Z003.datum261.translatedRoot
  t1 := Elkies28.K28Z003.datum262.translatedRoot
  t2 := Elkies28.K28Z003.datum263.translatedRoot
  exponent := Elkies28.K28Z003.datum261.exponent
  root0 := Elkies28.K28Z003.datum261.root
  root1 := Elkies28.K28Z003.datum262.root
  root2 := Elkies28.K28Z003.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50678, by decide⟩ ⟨50679, by decide⟩ ⟨50680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142105) = [(50678, 2), (50679, 2), (50680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum261 (mem253 Elkies28.K28Z003.datum261 hm0) ⟨50678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum262 (mem253 Elkies28.K28Z003.datum262 hm1) ⟨50679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum263 (mem253 Elkies28.K28Z003.datum263 hm2) ⟨50680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142105

namespace Row142106
local instance : Fact (Nat.Prime 622607) := ⟨Elkies28.K28Z003.datum267.prime⟩
noncomputable def split : SplitData 622607 where
  t0 := Elkies28.K28Z003.datum267.translatedRoot
  t1 := Elkies28.K28Z003.datum268.translatedRoot
  t2 := Elkies28.K28Z003.datum269.translatedRoot
  exponent := Elkies28.K28Z003.datum267.exponent
  root0 := Elkies28.K28Z003.datum267.root
  root1 := Elkies28.K28Z003.datum268.root
  root2 := Elkies28.K28Z003.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50684, by decide⟩ ⟨50685, by decide⟩ ⟨50686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142106) = [(50684, 2), (50685, 2), (50686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum267 (mem253 Elkies28.K28Z003.datum267 hm0) ⟨50684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum268 (mem253 Elkies28.K28Z003.datum268 hm1) ⟨50685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum269 (mem253 Elkies28.K28Z003.datum269 hm2) ⟨50686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142106

namespace Row142107
local instance : Fact (Nat.Prime 622669) := ⟨Elkies28.K28Z003.datum274.prime⟩
noncomputable def split : SplitData 622669 where
  t0 := Elkies28.K28Z003.datum274.translatedRoot
  t1 := Elkies28.K28Z003.datum275.translatedRoot
  t2 := Elkies28.K28Z003.datum276.translatedRoot
  exponent := Elkies28.K28Z003.datum274.exponent
  root0 := Elkies28.K28Z003.datum274.root
  root1 := Elkies28.K28Z003.datum275.root
  root2 := Elkies28.K28Z003.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50691, by decide⟩ ⟨50692, by decide⟩ ⟨50693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142107) = [(50691, 2), (50692, 2), (50693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum274 (mem253 Elkies28.K28Z003.datum274 hm0) ⟨50691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum275 (mem253 Elkies28.K28Z003.datum275 hm1) ⟨50692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum276 (mem253 Elkies28.K28Z003.datum276 hm2) ⟨50693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142107

namespace Row142108
local instance : Fact (Nat.Prime 622751) := ⟨Elkies28.K28Z003.datum278.prime⟩
noncomputable def split : SplitData 622751 where
  t0 := Elkies28.K28Z003.datum278.translatedRoot
  t1 := Elkies28.K28Z003.datum279.translatedRoot
  t2 := Elkies28.K28Z003.datum280.translatedRoot
  exponent := Elkies28.K28Z003.datum278.exponent
  root0 := Elkies28.K28Z003.datum278.root
  root1 := Elkies28.K28Z003.datum279.root
  root2 := Elkies28.K28Z003.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50695, by decide⟩ ⟨50696, by decide⟩ ⟨50697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142108) = [(50695, 2), (50696, 2), (50697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum278 (mem253 Elkies28.K28Z003.datum278 hm0) ⟨50695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum279 (mem253 Elkies28.K28Z003.datum279 hm1) ⟨50696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum280 (mem253 Elkies28.K28Z003.datum280 hm2) ⟨50697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142108

namespace Row142109
local instance : Fact (Nat.Prime 622861) := ⟨Elkies28.K28Z003.datum285.prime⟩
noncomputable def split : SplitData 622861 where
  t0 := Elkies28.K28Z003.datum285.translatedRoot
  t1 := Elkies28.K28Z003.datum286.translatedRoot
  t2 := Elkies28.K28Z003.datum287.translatedRoot
  exponent := Elkies28.K28Z003.datum285.exponent
  root0 := Elkies28.K28Z003.datum285.root
  root1 := Elkies28.K28Z003.datum286.root
  root2 := Elkies28.K28Z003.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50702, by decide⟩ ⟨50703, by decide⟩ ⟨50704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142109) = [(50702, 2), (50703, 2), (50704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum285 (mem253 Elkies28.K28Z003.datum285 hm0) ⟨50702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum286 (mem253 Elkies28.K28Z003.datum286 hm1) ⟨50703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum287 (mem253 Elkies28.K28Z003.datum287 hm2) ⟨50704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142109

namespace Row142110
local instance : Fact (Nat.Prime 623041) := ⟨Elkies28.K28Z003.datum293.prime⟩
noncomputable def split : SplitData 623041 where
  t0 := Elkies28.K28Z003.datum293.translatedRoot
  t1 := Elkies28.K28Z003.datum294.translatedRoot
  t2 := Elkies28.K28Z003.datum295.translatedRoot
  exponent := Elkies28.K28Z003.datum293.exponent
  root0 := Elkies28.K28Z003.datum293.root
  root1 := Elkies28.K28Z003.datum294.root
  root2 := Elkies28.K28Z003.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50710, by decide⟩ ⟨50711, by decide⟩ ⟨50712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142110) = [(50710, 2), (50711, 2), (50712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum293 (mem253 Elkies28.K28Z003.datum293 hm0) ⟨50710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum294 (mem253 Elkies28.K28Z003.datum294 hm1) ⟨50711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum295 (mem253 Elkies28.K28Z003.datum295 hm2) ⟨50712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142110

namespace Row142111
local instance : Fact (Nat.Prime 623261) := ⟨Elkies28.K28Z003.datum299.prime⟩
noncomputable def split : SplitData 623261 where
  t0 := Elkies28.K28Z003.datum299.translatedRoot
  t1 := Elkies28.K28Z003.datum300.translatedRoot
  t2 := Elkies28.K28Z003.datum301.translatedRoot
  exponent := Elkies28.K28Z003.datum299.exponent
  root0 := Elkies28.K28Z003.datum299.root
  root1 := Elkies28.K28Z003.datum300.root
  root2 := Elkies28.K28Z003.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50716, by decide⟩ ⟨50717, by decide⟩ ⟨50718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142111) = [(50716, 2), (50717, 2), (50718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum299 (mem253 Elkies28.K28Z003.datum299 hm0) ⟨50716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum300 (mem253 Elkies28.K28Z003.datum300 hm1) ⟨50717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum301 (mem253 Elkies28.K28Z003.datum301 hm2) ⟨50718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142111

namespace Row142112
local instance : Fact (Nat.Prime 623269) := ⟨Elkies28.K28Z003.datum302.prime⟩
noncomputable def split : SplitData 623269 where
  t0 := Elkies28.K28Z003.datum302.translatedRoot
  t1 := Elkies28.K28Z003.datum303.translatedRoot
  t2 := Elkies28.K28Z003.datum304.translatedRoot
  exponent := Elkies28.K28Z003.datum302.exponent
  root0 := Elkies28.K28Z003.datum302.root
  root1 := Elkies28.K28Z003.datum303.root
  root2 := Elkies28.K28Z003.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50719, by decide⟩ ⟨50720, by decide⟩ ⟨50721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142112) = [(50719, 2), (50720, 2), (50721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum302 (mem253 Elkies28.K28Z003.datum302 hm0) ⟨50719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum303 (mem253 Elkies28.K28Z003.datum303 hm1) ⟨50720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum304 (mem253 Elkies28.K28Z003.datum304 hm2) ⟨50721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142112

namespace Row142113
local instance : Fact (Nat.Prime 623281) := ⟨Elkies28.K28Z003.datum305.prime⟩
noncomputable def split : SplitData 623281 where
  t0 := Elkies28.K28Z003.datum305.translatedRoot
  t1 := Elkies28.K28Z003.datum306.translatedRoot
  t2 := Elkies28.K28Z003.datum307.translatedRoot
  exponent := Elkies28.K28Z003.datum305.exponent
  root0 := Elkies28.K28Z003.datum305.root
  root1 := Elkies28.K28Z003.datum306.root
  root2 := Elkies28.K28Z003.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50722, by decide⟩ ⟨50723, by decide⟩ ⟨50724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142113) = [(50722, 2), (50723, 2), (50724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum305 (mem253 Elkies28.K28Z003.datum305 hm0) ⟨50722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum306 (mem253 Elkies28.K28Z003.datum306 hm1) ⟨50723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum307 (mem253 Elkies28.K28Z003.datum307 hm2) ⟨50724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142113

namespace Row142114
local instance : Fact (Nat.Prime 623351) := ⟨Elkies28.K28Z003.datum313.prime⟩
noncomputable def split : SplitData 623351 where
  t0 := Elkies28.K28Z003.datum313.translatedRoot
  t1 := Elkies28.K28Z003.datum314.translatedRoot
  t2 := Elkies28.K28Z003.datum315.translatedRoot
  exponent := Elkies28.K28Z003.datum313.exponent
  root0 := Elkies28.K28Z003.datum313.root
  root1 := Elkies28.K28Z003.datum314.root
  root2 := Elkies28.K28Z003.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50730, by decide⟩ ⟨50731, by decide⟩ ⟨50732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142114) = [(50730, 2), (50731, 2), (50732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum313 (mem253 Elkies28.K28Z003.datum313 hm0) ⟨50730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum314 (mem253 Elkies28.K28Z003.datum314 hm1) ⟨50731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum315 (mem253 Elkies28.K28Z003.datum315 hm2) ⟨50732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142114

namespace Row142115
local instance : Fact (Nat.Prime 623353) := ⟨Elkies28.K28Z003.datum316.prime⟩
noncomputable def split : SplitData 623353 where
  t0 := Elkies28.K28Z003.datum316.translatedRoot
  t1 := Elkies28.K28Z003.datum317.translatedRoot
  t2 := Elkies28.K28Z003.datum318.translatedRoot
  exponent := Elkies28.K28Z003.datum316.exponent
  root0 := Elkies28.K28Z003.datum316.root
  root1 := Elkies28.K28Z003.datum317.root
  root2 := Elkies28.K28Z003.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50733, by decide⟩ ⟨50734, by decide⟩ ⟨50735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142115) = [(50733, 2), (50734, 2), (50735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum316 (mem253 Elkies28.K28Z003.datum316 hm0) ⟨50733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum317 (mem253 Elkies28.K28Z003.datum317 hm1) ⟨50734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum318 (mem253 Elkies28.K28Z003.datum318 hm2) ⟨50735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142115

namespace Row142116
local instance : Fact (Nat.Prime 623393) := ⟨Elkies28.K28Z003.datum320.prime⟩
noncomputable def split : SplitData 623393 where
  t0 := Elkies28.K28Z003.datum320.translatedRoot
  t1 := Elkies28.K28Z003.datum321.translatedRoot
  t2 := Elkies28.K28Z003.datum322.translatedRoot
  exponent := Elkies28.K28Z003.datum320.exponent
  root0 := Elkies28.K28Z003.datum320.root
  root1 := Elkies28.K28Z003.datum321.root
  root2 := Elkies28.K28Z003.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50737, by decide⟩ ⟨50738, by decide⟩ ⟨50739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142116) = [(50737, 2), (50738, 2), (50739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum320 (mem253 Elkies28.K28Z003.datum320 hm0) ⟨50737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum321 (mem253 Elkies28.K28Z003.datum321 hm1) ⟨50738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum322 (mem253 Elkies28.K28Z003.datum322 hm2) ⟨50739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142116

namespace Row142117
local instance : Fact (Nat.Prime 623521) := ⟨Elkies28.K28Z003.datum327.prime⟩
noncomputable def split : SplitData 623521 where
  t0 := Elkies28.K28Z003.datum327.translatedRoot
  t1 := Elkies28.K28Z003.datum328.translatedRoot
  t2 := Elkies28.K28Z003.datum329.translatedRoot
  exponent := Elkies28.K28Z003.datum327.exponent
  root0 := Elkies28.K28Z003.datum327.root
  root1 := Elkies28.K28Z003.datum328.root
  root2 := Elkies28.K28Z003.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50744, by decide⟩ ⟨50745, by decide⟩ ⟨50746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142117) = [(50744, 2), (50745, 2), (50746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum327 (mem253 Elkies28.K28Z003.datum327 hm0) ⟨50744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum328 (mem253 Elkies28.K28Z003.datum328 hm1) ⟨50745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum329 (mem253 Elkies28.K28Z003.datum329 hm2) ⟨50746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142117

namespace Row142118
local instance : Fact (Nat.Prime 623537) := ⟨Elkies28.K28Z003.datum330.prime⟩
noncomputable def split : SplitData 623537 where
  t0 := Elkies28.K28Z003.datum330.translatedRoot
  t1 := Elkies28.K28Z003.datum331.translatedRoot
  t2 := Elkies28.K28Z003.datum332.translatedRoot
  exponent := Elkies28.K28Z003.datum330.exponent
  root0 := Elkies28.K28Z003.datum330.root
  root1 := Elkies28.K28Z003.datum331.root
  root2 := Elkies28.K28Z003.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50747, by decide⟩ ⟨50748, by decide⟩ ⟨50749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142118) = [(50747, 2), (50748, 2), (50749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum330 (mem253 Elkies28.K28Z003.datum330 hm0) ⟨50747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum331 (mem253 Elkies28.K28Z003.datum331 hm1) ⟨50748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum332 (mem253 Elkies28.K28Z003.datum332 hm2) ⟨50749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142118

namespace Row142119
local instance : Fact (Nat.Prime 623591) := ⟨Elkies28.K28Z003.datum334.prime⟩
noncomputable def split : SplitData 623591 where
  t0 := Elkies28.K28Z003.datum334.translatedRoot
  t1 := Elkies28.K28Z003.datum335.translatedRoot
  t2 := Elkies28.K28Z003.datum336.translatedRoot
  exponent := Elkies28.K28Z003.datum334.exponent
  root0 := Elkies28.K28Z003.datum334.root
  root1 := Elkies28.K28Z003.datum335.root
  root2 := Elkies28.K28Z003.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50751, by decide⟩ ⟨50752, by decide⟩ ⟨50753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142119) = [(50751, 2), (50752, 2), (50753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum334 (mem253 Elkies28.K28Z003.datum334 hm0) ⟨50751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum335 (mem253 Elkies28.K28Z003.datum335 hm1) ⟨50752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum336 (mem253 Elkies28.K28Z003.datum336 hm2) ⟨50753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142119

namespace Row142120
local instance : Fact (Nat.Prime 623617) := ⟨Elkies28.K28Z003.datum337.prime⟩
noncomputable def split : SplitData 623617 where
  t0 := Elkies28.K28Z003.datum337.translatedRoot
  t1 := Elkies28.K28Z003.datum338.translatedRoot
  t2 := Elkies28.K28Z003.datum339.translatedRoot
  exponent := Elkies28.K28Z003.datum337.exponent
  root0 := Elkies28.K28Z003.datum337.root
  root1 := Elkies28.K28Z003.datum338.root
  root2 := Elkies28.K28Z003.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50754, by decide⟩ ⟨50755, by decide⟩ ⟨50756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142120) = [(50754, 2), (50755, 2), (50756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum337 (mem253 Elkies28.K28Z003.datum337 hm0) ⟨50754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum338 (mem253 Elkies28.K28Z003.datum338 hm1) ⟨50755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum339 (mem253 Elkies28.K28Z003.datum339 hm2) ⟨50756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142120

namespace Row142121
local instance : Fact (Nat.Prime 623677) := ⟨Elkies28.K28Z003.datum343.prime⟩
noncomputable def split : SplitData 623677 where
  t0 := Elkies28.K28Z003.datum343.translatedRoot
  t1 := Elkies28.K28Z003.datum344.translatedRoot
  t2 := Elkies28.K28Z003.datum345.translatedRoot
  exponent := Elkies28.K28Z003.datum343.exponent
  root0 := Elkies28.K28Z003.datum343.root
  root1 := Elkies28.K28Z003.datum344.root
  root2 := Elkies28.K28Z003.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50760, by decide⟩ ⟨50761, by decide⟩ ⟨50762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142121) = [(50760, 2), (50761, 2), (50762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum343 (mem253 Elkies28.K28Z003.datum343 hm0) ⟨50760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum344 (mem253 Elkies28.K28Z003.datum344 hm1) ⟨50761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum345 (mem253 Elkies28.K28Z003.datum345 hm2) ⟨50762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142121

namespace Row142122
local instance : Fact (Nat.Prime 623839) := ⟨Elkies28.K28Z003.datum353.prime⟩
noncomputable def split : SplitData 623839 where
  t0 := Elkies28.K28Z003.datum353.translatedRoot
  t1 := Elkies28.K28Z003.datum354.translatedRoot
  t2 := Elkies28.K28Z003.datum355.translatedRoot
  exponent := Elkies28.K28Z003.datum353.exponent
  root0 := Elkies28.K28Z003.datum353.root
  root1 := Elkies28.K28Z003.datum354.root
  root2 := Elkies28.K28Z003.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50770, by decide⟩ ⟨50771, by decide⟩ ⟨50772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142122) = [(50770, 2), (50771, 2), (50772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum353 (mem253 Elkies28.K28Z003.datum353 hm0) ⟨50770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum354 (mem253 Elkies28.K28Z003.datum354 hm1) ⟨50771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum355 (mem253 Elkies28.K28Z003.datum355 hm2) ⟨50772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142122

namespace Row142123
local instance : Fact (Nat.Prime 623957) := ⟨Elkies28.K28Z003.datum362.prime⟩
noncomputable def split : SplitData 623957 where
  t0 := Elkies28.K28Z003.datum362.translatedRoot
  t1 := Elkies28.K28Z003.datum363.translatedRoot
  t2 := Elkies28.K28Z003.datum364.translatedRoot
  exponent := Elkies28.K28Z003.datum362.exponent
  root0 := Elkies28.K28Z003.datum362.root
  root1 := Elkies28.K28Z003.datum363.root
  root2 := Elkies28.K28Z003.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50779, by decide⟩ ⟨50780, by decide⟩ ⟨50781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142123) = [(50779, 2), (50780, 2), (50781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum362 (mem253 Elkies28.K28Z003.datum362 hm0) ⟨50779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum363 (mem253 Elkies28.K28Z003.datum363 hm1) ⟨50780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum364 (mem253 Elkies28.K28Z003.datum364 hm2) ⟨50781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142123

namespace Row142124
local instance : Fact (Nat.Prime 623977) := ⟨Elkies28.K28Z003.datum366.prime⟩
noncomputable def split : SplitData 623977 where
  t0 := Elkies28.K28Z003.datum366.translatedRoot
  t1 := Elkies28.K28Z003.datum367.translatedRoot
  t2 := Elkies28.K28Z003.datum368.translatedRoot
  exponent := Elkies28.K28Z003.datum366.exponent
  root0 := Elkies28.K28Z003.datum366.root
  root1 := Elkies28.K28Z003.datum367.root
  root2 := Elkies28.K28Z003.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50783, by decide⟩ ⟨50784, by decide⟩ ⟨50785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142124) = [(50783, 2), (50784, 2), (50785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum366 (mem253 Elkies28.K28Z003.datum366 hm0) ⟨50783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum367 (mem253 Elkies28.K28Z003.datum367 hm1) ⟨50784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum368 (mem253 Elkies28.K28Z003.datum368 hm2) ⟨50785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142124

namespace Row142125
local instance : Fact (Nat.Prime 623989) := ⟨Elkies28.K28Z003.datum370.prime⟩
noncomputable def split : SplitData 623989 where
  t0 := Elkies28.K28Z003.datum370.translatedRoot
  t1 := Elkies28.K28Z003.datum371.translatedRoot
  t2 := Elkies28.K28Z003.datum372.translatedRoot
  exponent := Elkies28.K28Z003.datum370.exponent
  root0 := Elkies28.K28Z003.datum370.root
  root1 := Elkies28.K28Z003.datum371.root
  root2 := Elkies28.K28Z003.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50787, by decide⟩ ⟨50788, by decide⟩ ⟨50789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142125) = [(50787, 2), (50788, 2), (50789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum370 (mem253 Elkies28.K28Z003.datum370 hm0) ⟨50787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum371 (mem253 Elkies28.K28Z003.datum371 hm1) ⟨50788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum372 (mem253 Elkies28.K28Z003.datum372 hm2) ⟨50789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142125

namespace Row142126
local instance : Fact (Nat.Prime 624037) := ⟨Elkies28.K28Z003.datum375.prime⟩
noncomputable def split : SplitData 624037 where
  t0 := Elkies28.K28Z003.datum375.translatedRoot
  t1 := Elkies28.K28Z003.datum376.translatedRoot
  t2 := Elkies28.K28Z003.datum377.translatedRoot
  exponent := Elkies28.K28Z003.datum375.exponent
  root0 := Elkies28.K28Z003.datum375.root
  root1 := Elkies28.K28Z003.datum376.root
  root2 := Elkies28.K28Z003.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50792, by decide⟩ ⟨50793, by decide⟩ ⟨50794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142126) = [(50792, 2), (50793, 2), (50794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ Elkies28.K28C253.rawData := by simp [Elkies28.K28C253.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum375 (mem253 Elkies28.K28Z003.datum375 hm0) ⟨50792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum376 (mem253 Elkies28.K28Z003.datum376 hm1) ⟨50793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum377 (mem253 Elkies28.K28Z003.datum377 hm2) ⟨50794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142126

namespace Row142127
local instance : Fact (Nat.Prime 624139) := ⟨Elkies28.K28Z003.datum383.prime⟩
noncomputable def split : SplitData 624139 where
  t0 := Elkies28.K28Z003.datum383.translatedRoot
  t1 := Elkies28.K28Z003.datum384.translatedRoot
  t2 := Elkies28.K28Z003.datum385.translatedRoot
  exponent := Elkies28.K28Z003.datum383.exponent
  root0 := Elkies28.K28Z003.datum383.root
  root1 := Elkies28.K28Z003.datum384.root
  root2 := Elkies28.K28Z003.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50800, by decide⟩ ⟨50801, by decide⟩ ⟨50802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142127) = [(50800, 2), (50801, 2), (50802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum383 (mem254 Elkies28.K28Z003.datum383 hm0) ⟨50800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum384 (mem254 Elkies28.K28Z003.datum384 hm1) ⟨50801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum385 (mem254 Elkies28.K28Z003.datum385 hm2) ⟨50802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142127

namespace Row142128
local instance : Fact (Nat.Prime 624149) := ⟨Elkies28.K28Z003.datum386.prime⟩
noncomputable def split : SplitData 624149 where
  t0 := Elkies28.K28Z003.datum386.translatedRoot
  t1 := Elkies28.K28Z003.datum387.translatedRoot
  t2 := Elkies28.K28Z003.datum388.translatedRoot
  exponent := Elkies28.K28Z003.datum386.exponent
  root0 := Elkies28.K28Z003.datum386.root
  root1 := Elkies28.K28Z003.datum387.root
  root2 := Elkies28.K28Z003.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50803, by decide⟩ ⟨50804, by decide⟩ ⟨50805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142128) = [(50803, 2), (50804, 2), (50805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum386 (mem254 Elkies28.K28Z003.datum386 hm0) ⟨50803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum387 (mem254 Elkies28.K28Z003.datum387 hm1) ⟨50804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum388 (mem254 Elkies28.K28Z003.datum388 hm2) ⟨50805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142128

namespace Row142129
local instance : Fact (Nat.Prime 624391) := ⟨Elkies28.K28Z003.datum399.prime⟩
noncomputable def split : SplitData 624391 where
  t0 := Elkies28.K28Z003.datum399.translatedRoot
  t1 := Elkies28.K28Z003.datum400.translatedRoot
  t2 := Elkies28.K28Z003.datum401.translatedRoot
  exponent := Elkies28.K28Z003.datum399.exponent
  root0 := Elkies28.K28Z003.datum399.root
  root1 := Elkies28.K28Z003.datum400.root
  root2 := Elkies28.K28Z003.datum401.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50816, by decide⟩ ⟨50817, by decide⟩ ⟨50818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142129) = [(50816, 2), (50817, 2), (50818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum399 (mem254 Elkies28.K28Z003.datum399 hm0) ⟨50816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum400 (mem254 Elkies28.K28Z003.datum400 hm1) ⟨50817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum401 (mem254 Elkies28.K28Z003.datum401 hm2) ⟨50818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142129

namespace Row142130
local instance : Fact (Nat.Prime 624469) := ⟨Elkies28.K28Z003.datum406.prime⟩
noncomputable def split : SplitData 624469 where
  t0 := Elkies28.K28Z003.datum406.translatedRoot
  t1 := Elkies28.K28Z003.datum407.translatedRoot
  t2 := Elkies28.K28Z003.datum408.translatedRoot
  exponent := Elkies28.K28Z003.datum406.exponent
  root0 := Elkies28.K28Z003.datum406.root
  root1 := Elkies28.K28Z003.datum407.root
  root2 := Elkies28.K28Z003.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50823, by decide⟩ ⟨50824, by decide⟩ ⟨50825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142130) = [(50823, 2), (50824, 2), (50825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum406 (mem254 Elkies28.K28Z003.datum406 hm0) ⟨50823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum407 (mem254 Elkies28.K28Z003.datum407 hm1) ⟨50824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum408 (mem254 Elkies28.K28Z003.datum408 hm2) ⟨50825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142130

namespace Row142131
local instance : Fact (Nat.Prime 624497) := ⟨Elkies28.K28Z003.datum410.prime⟩
noncomputable def split : SplitData 624497 where
  t0 := Elkies28.K28Z003.datum410.translatedRoot
  t1 := Elkies28.K28Z003.datum411.translatedRoot
  t2 := Elkies28.K28Z003.datum412.translatedRoot
  exponent := Elkies28.K28Z003.datum410.exponent
  root0 := Elkies28.K28Z003.datum410.root
  root1 := Elkies28.K28Z003.datum411.root
  root2 := Elkies28.K28Z003.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50827, by decide⟩ ⟨50828, by decide⟩ ⟨50829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142131) = [(50827, 2), (50828, 2), (50829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum410 (mem254 Elkies28.K28Z003.datum410 hm0) ⟨50827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum411 (mem254 Elkies28.K28Z003.datum411 hm1) ⟨50828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum412 (mem254 Elkies28.K28Z003.datum412 hm2) ⟨50829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142131

namespace Row142132
local instance : Fact (Nat.Prime 624787) := ⟨Elkies28.K28Z003.datum424.prime⟩
noncomputable def split : SplitData 624787 where
  t0 := Elkies28.K28Z003.datum424.translatedRoot
  t1 := Elkies28.K28Z003.datum425.translatedRoot
  t2 := Elkies28.K28Z003.datum426.translatedRoot
  exponent := Elkies28.K28Z003.datum424.exponent
  root0 := Elkies28.K28Z003.datum424.root
  root1 := Elkies28.K28Z003.datum425.root
  root2 := Elkies28.K28Z003.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50841, by decide⟩ ⟨50842, by decide⟩ ⟨50843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142132) = [(50841, 2), (50842, 2), (50843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum424 (mem254 Elkies28.K28Z003.datum424 hm0) ⟨50841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum425 (mem254 Elkies28.K28Z003.datum425 hm1) ⟨50842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum426 (mem254 Elkies28.K28Z003.datum426 hm2) ⟨50843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142132

namespace Row142133
local instance : Fact (Nat.Prime 624829) := ⟨Elkies28.K28Z003.datum429.prime⟩
noncomputable def split : SplitData 624829 where
  t0 := Elkies28.K28Z003.datum429.translatedRoot
  t1 := Elkies28.K28Z003.datum430.translatedRoot
  t2 := Elkies28.K28Z003.datum431.translatedRoot
  exponent := Elkies28.K28Z003.datum429.exponent
  root0 := Elkies28.K28Z003.datum429.root
  root1 := Elkies28.K28Z003.datum430.root
  root2 := Elkies28.K28Z003.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50846, by decide⟩ ⟨50847, by decide⟩ ⟨50848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142133) = [(50846, 2), (50847, 2), (50848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum429 (mem254 Elkies28.K28Z003.datum429 hm0) ⟨50846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum430 (mem254 Elkies28.K28Z003.datum430 hm1) ⟨50847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum431 (mem254 Elkies28.K28Z003.datum431 hm2) ⟨50848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142133

namespace Row142134
local instance : Fact (Nat.Prime 625169) := ⟨Elkies28.K28Z003.datum445.prime⟩
noncomputable def split : SplitData 625169 where
  t0 := Elkies28.K28Z003.datum445.translatedRoot
  t1 := Elkies28.K28Z003.datum446.translatedRoot
  t2 := Elkies28.K28Z003.datum447.translatedRoot
  exponent := Elkies28.K28Z003.datum445.exponent
  root0 := Elkies28.K28Z003.datum445.root
  root1 := Elkies28.K28Z003.datum446.root
  root2 := Elkies28.K28Z003.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50862, by decide⟩ ⟨50863, by decide⟩ ⟨50864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142134) = [(50862, 2), (50863, 2), (50864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum445 (mem254 Elkies28.K28Z003.datum445 hm0) ⟨50862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum446 (mem254 Elkies28.K28Z003.datum446 hm1) ⟨50863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum447 (mem254 Elkies28.K28Z003.datum447 hm2) ⟨50864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142134

namespace Row142135
local instance : Fact (Nat.Prime 625199) := ⟨Elkies28.K28Z003.datum451.prime⟩
noncomputable def split : SplitData 625199 where
  t0 := Elkies28.K28Z003.datum451.translatedRoot
  t1 := Elkies28.K28Z003.datum452.translatedRoot
  t2 := Elkies28.K28Z003.datum453.translatedRoot
  exponent := Elkies28.K28Z003.datum451.exponent
  root0 := Elkies28.K28Z003.datum451.root
  root1 := Elkies28.K28Z003.datum452.root
  root2 := Elkies28.K28Z003.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50868, by decide⟩ ⟨50869, by decide⟩ ⟨50870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142135) = [(50868, 2), (50869, 2), (50870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum451 (mem254 Elkies28.K28Z003.datum451 hm0) ⟨50868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum452 (mem254 Elkies28.K28Z003.datum452 hm1) ⟨50869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum453 (mem254 Elkies28.K28Z003.datum453 hm2) ⟨50870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142135

namespace Row142136
local instance : Fact (Nat.Prime 625253) := ⟨Elkies28.K28Z003.datum456.prime⟩
noncomputable def split : SplitData 625253 where
  t0 := Elkies28.K28Z003.datum456.translatedRoot
  t1 := Elkies28.K28Z003.datum457.translatedRoot
  t2 := Elkies28.K28Z003.datum458.translatedRoot
  exponent := Elkies28.K28Z003.datum456.exponent
  root0 := Elkies28.K28Z003.datum456.root
  root1 := Elkies28.K28Z003.datum457.root
  root2 := Elkies28.K28Z003.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50873, by decide⟩ ⟨50874, by decide⟩ ⟨50875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142136) = [(50873, 2), (50874, 2), (50875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum456 (mem254 Elkies28.K28Z003.datum456 hm0) ⟨50873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum457 (mem254 Elkies28.K28Z003.datum457 hm1) ⟨50874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum458 (mem254 Elkies28.K28Z003.datum458 hm2) ⟨50875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142136

namespace Row142137
local instance : Fact (Nat.Prime 625283) := ⟨Elkies28.K28Z003.datum460.prime⟩
noncomputable def split : SplitData 625283 where
  t0 := Elkies28.K28Z003.datum460.translatedRoot
  t1 := Elkies28.K28Z003.datum461.translatedRoot
  t2 := Elkies28.K28Z003.datum462.translatedRoot
  exponent := Elkies28.K28Z003.datum460.exponent
  root0 := Elkies28.K28Z003.datum460.root
  root1 := Elkies28.K28Z003.datum461.root
  root2 := Elkies28.K28Z003.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50877, by decide⟩ ⟨50878, by decide⟩ ⟨50879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142137) = [(50877, 2), (50878, 2), (50879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum460 (mem254 Elkies28.K28Z003.datum460 hm0) ⟨50877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum461 (mem254 Elkies28.K28Z003.datum461 hm1) ⟨50878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum462 (mem254 Elkies28.K28Z003.datum462 hm2) ⟨50879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142137

namespace Row142138
local instance : Fact (Nat.Prime 625307) := ⟨Elkies28.K28Z003.datum463.prime⟩
noncomputable def split : SplitData 625307 where
  t0 := Elkies28.K28Z003.datum463.translatedRoot
  t1 := Elkies28.K28Z003.datum464.translatedRoot
  t2 := Elkies28.K28Z003.datum465.translatedRoot
  exponent := Elkies28.K28Z003.datum463.exponent
  root0 := Elkies28.K28Z003.datum463.root
  root1 := Elkies28.K28Z003.datum464.root
  root2 := Elkies28.K28Z003.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50880, by decide⟩ ⟨50881, by decide⟩ ⟨50882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142138) = [(50880, 2), (50881, 2), (50882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum463 (mem254 Elkies28.K28Z003.datum463 hm0) ⟨50880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum464 (mem254 Elkies28.K28Z003.datum464 hm1) ⟨50881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum465 (mem254 Elkies28.K28Z003.datum465 hm2) ⟨50882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142138

namespace Row142139
local instance : Fact (Nat.Prime 625643) := ⟨Elkies28.K28Z003.datum477.prime⟩
noncomputable def split : SplitData 625643 where
  t0 := Elkies28.K28Z003.datum477.translatedRoot
  t1 := Elkies28.K28Z003.datum478.translatedRoot
  t2 := Elkies28.K28Z003.datum479.translatedRoot
  exponent := Elkies28.K28Z003.datum477.exponent
  root0 := Elkies28.K28Z003.datum477.root
  root1 := Elkies28.K28Z003.datum478.root
  root2 := Elkies28.K28Z003.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50894, by decide⟩ ⟨50895, by decide⟩ ⟨50896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142139) = [(50894, 2), (50895, 2), (50896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum477 (mem254 Elkies28.K28Z003.datum477 hm0) ⟨50894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum478 (mem254 Elkies28.K28Z003.datum478 hm1) ⟨50895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum479 (mem254 Elkies28.K28Z003.datum479 hm2) ⟨50896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142139

namespace Row142140
local instance : Fact (Nat.Prime 625837) := ⟨Elkies28.K28Z003.datum490.prime⟩
noncomputable def split : SplitData 625837 where
  t0 := Elkies28.K28Z003.datum490.translatedRoot
  t1 := Elkies28.K28Z003.datum491.translatedRoot
  t2 := Elkies28.K28Z003.datum492.translatedRoot
  exponent := Elkies28.K28Z003.datum490.exponent
  root0 := Elkies28.K28Z003.datum490.root
  root1 := Elkies28.K28Z003.datum491.root
  root2 := Elkies28.K28Z003.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50907, by decide⟩ ⟨50908, by decide⟩ ⟨50909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142140) = [(50907, 2), (50908, 2), (50909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum490 (mem254 Elkies28.K28Z003.datum490 hm0) ⟨50907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum491 (mem254 Elkies28.K28Z003.datum491 hm1) ⟨50908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum492 (mem254 Elkies28.K28Z003.datum492 hm2) ⟨50909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142140

namespace Row142141
local instance : Fact (Nat.Prime 625927) := ⟨Elkies28.K28Z003.datum498.prime⟩
noncomputable def split : SplitData 625927 where
  t0 := Elkies28.K28Z003.datum498.translatedRoot
  t1 := Elkies28.K28Z003.datum499.translatedRoot
  t2 := Elkies28.K28Z003.datum500.translatedRoot
  exponent := Elkies28.K28Z003.datum498.exponent
  root0 := Elkies28.K28Z003.datum498.root
  root1 := Elkies28.K28Z003.datum499.root
  root2 := Elkies28.K28Z003.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50915, by decide⟩ ⟨50916, by decide⟩ ⟨50917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142141) = [(50915, 2), (50916, 2), (50917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum498 (mem254 Elkies28.K28Z003.datum498 hm0) ⟨50915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum499 (mem254 Elkies28.K28Z003.datum499 hm1) ⟨50916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum500 (mem254 Elkies28.K28Z003.datum500 hm2) ⟨50917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142141

namespace Row142142
local instance : Fact (Nat.Prime 626033) := ⟨Elkies28.K28Z003.datum505.prime⟩
noncomputable def split : SplitData 626033 where
  t0 := Elkies28.K28Z003.datum505.translatedRoot
  t1 := Elkies28.K28Z003.datum506.translatedRoot
  t2 := Elkies28.K28Z003.datum507.translatedRoot
  exponent := Elkies28.K28Z003.datum505.exponent
  root0 := Elkies28.K28Z003.datum505.root
  root1 := Elkies28.K28Z003.datum506.root
  root2 := Elkies28.K28Z003.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50922, by decide⟩ ⟨50923, by decide⟩ ⟨50924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142142) = [(50922, 2), (50923, 2), (50924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum505 (mem254 Elkies28.K28Z003.datum505 hm0) ⟨50922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum506 (mem254 Elkies28.K28Z003.datum506 hm1) ⟨50923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum507 (mem254 Elkies28.K28Z003.datum507 hm2) ⟨50924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142142

namespace Row142143
local instance : Fact (Nat.Prime 626189) := ⟨Elkies28.K28Z003.datum513.prime⟩
noncomputable def split : SplitData 626189 where
  t0 := Elkies28.K28Z003.datum513.translatedRoot
  t1 := Elkies28.K28Z003.datum514.translatedRoot
  t2 := Elkies28.K28Z003.datum515.translatedRoot
  exponent := Elkies28.K28Z003.datum513.exponent
  root0 := Elkies28.K28Z003.datum513.root
  root1 := Elkies28.K28Z003.datum514.root
  root2 := Elkies28.K28Z003.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50930, by decide⟩ ⟨50931, by decide⟩ ⟨50932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142143) = [(50930, 2), (50931, 2), (50932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum513 (mem254 Elkies28.K28Z003.datum513 hm0) ⟨50930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum514 (mem254 Elkies28.K28Z003.datum514 hm1) ⟨50931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum515 (mem254 Elkies28.K28Z003.datum515 hm2) ⟨50932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142143

namespace Row142144
local instance : Fact (Nat.Prime 626341) := ⟨Elkies28.K28Z003.datum522.prime⟩
noncomputable def split : SplitData 626341 where
  t0 := Elkies28.K28Z003.datum522.translatedRoot
  t1 := Elkies28.K28Z003.datum523.translatedRoot
  t2 := Elkies28.K28Z003.datum524.translatedRoot
  exponent := Elkies28.K28Z003.datum522.exponent
  root0 := Elkies28.K28Z003.datum522.root
  root1 := Elkies28.K28Z003.datum523.root
  root2 := Elkies28.K28Z003.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50939, by decide⟩ ⟨50940, by decide⟩ ⟨50941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142144) = [(50939, 2), (50940, 2), (50941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum522 (mem254 Elkies28.K28Z003.datum522 hm0) ⟨50939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum523 (mem254 Elkies28.K28Z003.datum523 hm1) ⟨50940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum524 (mem254 Elkies28.K28Z003.datum524 hm2) ⟨50941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142144

namespace Row142145
local instance : Fact (Nat.Prime 626477) := ⟨Elkies28.K28Z003.datum527.prime⟩
noncomputable def split : SplitData 626477 where
  t0 := Elkies28.K28Z003.datum527.translatedRoot
  t1 := Elkies28.K28Z003.datum528.translatedRoot
  t2 := Elkies28.K28Z003.datum529.translatedRoot
  exponent := Elkies28.K28Z003.datum527.exponent
  root0 := Elkies28.K28Z003.datum527.root
  root1 := Elkies28.K28Z003.datum528.root
  root2 := Elkies28.K28Z003.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50944, by decide⟩ ⟨50945, by decide⟩ ⟨50946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142145) = [(50944, 2), (50945, 2), (50946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum527 (mem254 Elkies28.K28Z003.datum527 hm0) ⟨50944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum528 (mem254 Elkies28.K28Z003.datum528 hm1) ⟨50945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum529 (mem254 Elkies28.K28Z003.datum529 hm2) ⟨50946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142145

namespace Row142146
local instance : Fact (Nat.Prime 626597) := ⟨Elkies28.K28Z003.datum534.prime⟩
noncomputable def split : SplitData 626597 where
  t0 := Elkies28.K28Z003.datum534.translatedRoot
  t1 := Elkies28.K28Z003.datum535.translatedRoot
  t2 := Elkies28.K28Z003.datum536.translatedRoot
  exponent := Elkies28.K28Z003.datum534.exponent
  root0 := Elkies28.K28Z003.datum534.root
  root1 := Elkies28.K28Z003.datum535.root
  root2 := Elkies28.K28Z003.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50951, by decide⟩ ⟨50952, by decide⟩ ⟨50953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142146) = [(50951, 2), (50952, 2), (50953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum534 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum535 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum536 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum534 (mem254 Elkies28.K28Z003.datum534 hm0) ⟨50951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum535 (mem254 Elkies28.K28Z003.datum535 hm1) ⟨50952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum536 (mem254 Elkies28.K28Z003.datum536 hm2) ⟨50953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142146

namespace Row142147
local instance : Fact (Nat.Prime 626609) := ⟨Elkies28.K28Z003.datum538.prime⟩
noncomputable def split : SplitData 626609 where
  t0 := Elkies28.K28Z003.datum538.translatedRoot
  t1 := Elkies28.K28Z003.datum539.translatedRoot
  t2 := Elkies28.K28Z003.datum540.translatedRoot
  exponent := Elkies28.K28Z003.datum538.exponent
  root0 := Elkies28.K28Z003.datum538.root
  root1 := Elkies28.K28Z003.datum539.root
  root2 := Elkies28.K28Z003.datum540.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50955, by decide⟩ ⟨50956, by decide⟩ ⟨50957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142147) = [(50955, 2), (50956, 2), (50957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum538 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum539 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum540 ∈ Elkies28.K28C254.rawData := by simp [Elkies28.K28C254.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z003.datum538 (mem254 Elkies28.K28Z003.datum538 hm0) ⟨50955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum539 (mem254 Elkies28.K28Z003.datum539 hm1) ⟨50956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z003.datum540 (mem254 Elkies28.K28Z003.datum540 hm2) ⟨50957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142147

def part000 : List (Fin 149155) := [rowFin 142048, rowFin 142049, rowFin 142050, rowFin 142051, rowFin 142052, rowFin 142053, rowFin 142054, rowFin 142055, rowFin 142056, rowFin 142057]

def part001 : List (Fin 149155) := [rowFin 142058, rowFin 142059, rowFin 142060, rowFin 142061, rowFin 142062, rowFin 142063, rowFin 142064, rowFin 142065, rowFin 142066, rowFin 142067]

def part002 : List (Fin 149155) := [rowFin 142068, rowFin 142069, rowFin 142070, rowFin 142071, rowFin 142072, rowFin 142073, rowFin 142074, rowFin 142075, rowFin 142076, rowFin 142077]

def part003 : List (Fin 149155) := [rowFin 142078, rowFin 142079, rowFin 142080, rowFin 142081, rowFin 142082, rowFin 142083, rowFin 142084, rowFin 142085, rowFin 142086, rowFin 142087]

def part004 : List (Fin 149155) := [rowFin 142088, rowFin 142089, rowFin 142090, rowFin 142091, rowFin 142092, rowFin 142093, rowFin 142094, rowFin 142095, rowFin 142096, rowFin 142097]

def part005 : List (Fin 149155) := [rowFin 142098, rowFin 142099, rowFin 142100, rowFin 142101, rowFin 142102, rowFin 142103, rowFin 142104, rowFin 142105, rowFin 142106, rowFin 142107]

def part006 : List (Fin 149155) := [rowFin 142108, rowFin 142109, rowFin 142110, rowFin 142111, rowFin 142112, rowFin 142113, rowFin 142114, rowFin 142115, rowFin 142116, rowFin 142117]

def part007 : List (Fin 149155) := [rowFin 142118, rowFin 142119, rowFin 142120, rowFin 142121, rowFin 142122, rowFin 142123, rowFin 142124, rowFin 142125, rowFin 142126, rowFin 142127]

def part008 : List (Fin 149155) := [rowFin 142128, rowFin 142129, rowFin 142130, rowFin 142131, rowFin 142132, rowFin 142133, rowFin 142134, rowFin 142135, rowFin 142136, rowFin 142137]

def part009 : List (Fin 149155) := [rowFin 142138, rowFin 142139, rowFin 142140, rowFin 142141, rowFin 142142, rowFin 142143, rowFin 142144, rowFin 142145, rowFin 142146, rowFin 142147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142048.done (And.intro Row142049.done (And.intro Row142050.done (And.intro Row142051.done (And.intro Row142052.done (And.intro Row142053.done (And.intro Row142054.done (And.intro Row142055.done (And.intro Row142056.done (Row142057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142058.done (And.intro Row142059.done (And.intro Row142060.done (And.intro Row142061.done (And.intro Row142062.done (And.intro Row142063.done (And.intro Row142064.done (And.intro Row142065.done (And.intro Row142066.done (Row142067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142068.done (And.intro Row142069.done (And.intro Row142070.done (And.intro Row142071.done (And.intro Row142072.done (And.intro Row142073.done (And.intro Row142074.done (And.intro Row142075.done (And.intro Row142076.done (Row142077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142078.done (And.intro Row142079.done (And.intro Row142080.done (And.intro Row142081.done (And.intro Row142082.done (And.intro Row142083.done (And.intro Row142084.done (And.intro Row142085.done (And.intro Row142086.done (Row142087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142088.done (And.intro Row142089.done (And.intro Row142090.done (And.intro Row142091.done (And.intro Row142092.done (And.intro Row142093.done (And.intro Row142094.done (And.intro Row142095.done (And.intro Row142096.done (Row142097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142098.done (And.intro Row142099.done (And.intro Row142100.done (And.intro Row142101.done (And.intro Row142102.done (And.intro Row142103.done (And.intro Row142104.done (And.intro Row142105.done (And.intro Row142106.done (Row142107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142108.done (And.intro Row142109.done (And.intro Row142110.done (And.intro Row142111.done (And.intro Row142112.done (And.intro Row142113.done (And.intro Row142114.done (And.intro Row142115.done (And.intro Row142116.done (Row142117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142118.done (And.intro Row142119.done (And.intro Row142120.done (And.intro Row142121.done (And.intro Row142122.done (And.intro Row142123.done (And.intro Row142124.done (And.intro Row142125.done (And.intro Row142126.done (Row142127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142128.done (And.intro Row142129.done (And.intro Row142130.done (And.intro Row142131.done (And.intro Row142132.done (And.intro Row142133.done (And.intro Row142134.done (And.intro Row142135.done (And.intro Row142136.done (Row142137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142138.done (And.intro Row142139.done (And.intro Row142140.done (And.intro Row142141.done (And.intro Row142142.done (And.intro Row142143.done (And.intro Row142144.done (And.intro Row142145.done (And.intro Row142146.done (Row142147.done)))))))))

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
end Elkies28.ScalarShards.G085
