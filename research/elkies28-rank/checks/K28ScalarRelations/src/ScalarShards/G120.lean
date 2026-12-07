import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z023
import roots.K28Z024

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G120
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem356 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C356.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem357 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C357.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem358 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C358.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem359 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C359.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N044.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

namespace Row145548
local instance : Fact (Nat.Prime 902227) := ⟨Elkies28.K28Z023.datum896.prime⟩
noncomputable def split : SplitData 902227 where
  t0 := Elkies28.K28Z023.datum896.translatedRoot
  t1 := Elkies28.K28Z023.datum897.translatedRoot
  t2 := Elkies28.K28Z023.datum898.translatedRoot
  exponent := Elkies28.K28Z023.datum896.exponent
  root0 := Elkies28.K28Z023.datum896.root
  root1 := Elkies28.K28Z023.datum897.root
  root2 := Elkies28.K28Z023.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71313, by decide⟩ ⟨71314, by decide⟩ ⟨71315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145548) = [(71313, 2), (71314, 2), (71315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum896 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum897 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum898 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum896 (mem356 Elkies28.K28Z023.datum896 hm0) ⟨71313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum897 (mem356 Elkies28.K28Z023.datum897 hm1) ⟨71314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum898 (mem356 Elkies28.K28Z023.datum898 hm2) ⟨71315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145548

namespace Row145549
local instance : Fact (Nat.Prime 902333) := ⟨Elkies28.K28Z023.datum904.prime⟩
noncomputable def split : SplitData 902333 where
  t0 := Elkies28.K28Z023.datum904.translatedRoot
  t1 := Elkies28.K28Z023.datum905.translatedRoot
  t2 := Elkies28.K28Z023.datum906.translatedRoot
  exponent := Elkies28.K28Z023.datum904.exponent
  root0 := Elkies28.K28Z023.datum904.root
  root1 := Elkies28.K28Z023.datum905.root
  root2 := Elkies28.K28Z023.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71321, by decide⟩ ⟨71322, by decide⟩ ⟨71323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145549) = [(71321, 2), (71322, 2), (71323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum904 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum905 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum906 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum904 (mem356 Elkies28.K28Z023.datum904 hm0) ⟨71321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum905 (mem356 Elkies28.K28Z023.datum905 hm1) ⟨71322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum906 (mem356 Elkies28.K28Z023.datum906 hm2) ⟨71323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145549

namespace Row145550
local instance : Fact (Nat.Prime 902413) := ⟨Elkies28.K28Z023.datum909.prime⟩
noncomputable def split : SplitData 902413 where
  t0 := Elkies28.K28Z023.datum909.translatedRoot
  t1 := Elkies28.K28Z023.datum910.translatedRoot
  t2 := Elkies28.K28Z023.datum911.translatedRoot
  exponent := Elkies28.K28Z023.datum909.exponent
  root0 := Elkies28.K28Z023.datum909.root
  root1 := Elkies28.K28Z023.datum910.root
  root2 := Elkies28.K28Z023.datum911.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71326, by decide⟩ ⟨71327, by decide⟩ ⟨71328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145550) = [(71326, 2), (71327, 2), (71328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum909 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum910 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum911 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum909 (mem356 Elkies28.K28Z023.datum909 hm0) ⟨71326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum910 (mem356 Elkies28.K28Z023.datum910 hm1) ⟨71327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum911 (mem356 Elkies28.K28Z023.datum911 hm2) ⟨71328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145550

namespace Row145551
local instance : Fact (Nat.Prime 902501) := ⟨Elkies28.K28Z023.datum913.prime⟩
noncomputable def split : SplitData 902501 where
  t0 := Elkies28.K28Z023.datum913.translatedRoot
  t1 := Elkies28.K28Z023.datum914.translatedRoot
  t2 := Elkies28.K28Z023.datum915.translatedRoot
  exponent := Elkies28.K28Z023.datum913.exponent
  root0 := Elkies28.K28Z023.datum913.root
  root1 := Elkies28.K28Z023.datum914.root
  root2 := Elkies28.K28Z023.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71330, by decide⟩ ⟨71331, by decide⟩ ⟨71332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145551) = [(71330, 2), (71331, 2), (71332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum913 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum914 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum915 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum913 (mem356 Elkies28.K28Z023.datum913 hm0) ⟨71330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum914 (mem356 Elkies28.K28Z023.datum914 hm1) ⟨71331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum915 (mem356 Elkies28.K28Z023.datum915 hm2) ⟨71332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145551

namespace Row145552
local instance : Fact (Nat.Prime 902521) := ⟨Elkies28.K28Z023.datum917.prime⟩
noncomputable def split : SplitData 902521 where
  t0 := Elkies28.K28Z023.datum917.translatedRoot
  t1 := Elkies28.K28Z023.datum918.translatedRoot
  t2 := Elkies28.K28Z023.datum919.translatedRoot
  exponent := Elkies28.K28Z023.datum917.exponent
  root0 := Elkies28.K28Z023.datum917.root
  root1 := Elkies28.K28Z023.datum918.root
  root2 := Elkies28.K28Z023.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71334, by decide⟩ ⟨71335, by decide⟩ ⟨71336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145552) = [(71334, 2), (71335, 2), (71336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum917 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum918 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum919 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum917 (mem356 Elkies28.K28Z023.datum917 hm0) ⟨71334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum918 (mem356 Elkies28.K28Z023.datum918 hm1) ⟨71335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum919 (mem356 Elkies28.K28Z023.datum919 hm2) ⟨71336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145552

namespace Row145553
local instance : Fact (Nat.Prime 902579) := ⟨Elkies28.K28Z023.datum921.prime⟩
noncomputable def split : SplitData 902579 where
  t0 := Elkies28.K28Z023.datum921.translatedRoot
  t1 := Elkies28.K28Z023.datum922.translatedRoot
  t2 := Elkies28.K28Z023.datum923.translatedRoot
  exponent := Elkies28.K28Z023.datum921.exponent
  root0 := Elkies28.K28Z023.datum921.root
  root1 := Elkies28.K28Z023.datum922.root
  root2 := Elkies28.K28Z023.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71338, by decide⟩ ⟨71339, by decide⟩ ⟨71340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145553) = [(71338, 2), (71339, 2), (71340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum921 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum922 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum923 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum921 (mem356 Elkies28.K28Z023.datum921 hm0) ⟨71338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum922 (mem356 Elkies28.K28Z023.datum922 hm1) ⟨71339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum923 (mem356 Elkies28.K28Z023.datum923 hm2) ⟨71340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145553

namespace Row145554
local instance : Fact (Nat.Prime 902599) := ⟨Elkies28.K28Z023.datum925.prime⟩
noncomputable def split : SplitData 902599 where
  t0 := Elkies28.K28Z023.datum925.translatedRoot
  t1 := Elkies28.K28Z023.datum926.translatedRoot
  t2 := Elkies28.K28Z023.datum927.translatedRoot
  exponent := Elkies28.K28Z023.datum925.exponent
  root0 := Elkies28.K28Z023.datum925.root
  root1 := Elkies28.K28Z023.datum926.root
  root2 := Elkies28.K28Z023.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71342, by decide⟩ ⟨71343, by decide⟩ ⟨71344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145554) = [(71342, 2), (71343, 2), (71344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum925 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum926 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum927 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum925 (mem356 Elkies28.K28Z023.datum925 hm0) ⟨71342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum926 (mem356 Elkies28.K28Z023.datum926 hm1) ⟨71343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum927 (mem356 Elkies28.K28Z023.datum927 hm2) ⟨71344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145554

namespace Row145555
local instance : Fact (Nat.Prime 902669) := ⟨Elkies28.K28Z023.datum929.prime⟩
noncomputable def split : SplitData 902669 where
  t0 := Elkies28.K28Z023.datum929.translatedRoot
  t1 := Elkies28.K28Z023.datum930.translatedRoot
  t2 := Elkies28.K28Z023.datum931.translatedRoot
  exponent := Elkies28.K28Z023.datum929.exponent
  root0 := Elkies28.K28Z023.datum929.root
  root1 := Elkies28.K28Z023.datum930.root
  root2 := Elkies28.K28Z023.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71346, by decide⟩ ⟨71347, by decide⟩ ⟨71348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145555) = [(71346, 2), (71347, 2), (71348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum929 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum930 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum931 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum929 (mem356 Elkies28.K28Z023.datum929 hm0) ⟨71346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum930 (mem356 Elkies28.K28Z023.datum930 hm1) ⟨71347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum931 (mem356 Elkies28.K28Z023.datum931 hm2) ⟨71348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145555

namespace Row145556
local instance : Fact (Nat.Prime 902677) := ⟨Elkies28.K28Z023.datum932.prime⟩
noncomputable def split : SplitData 902677 where
  t0 := Elkies28.K28Z023.datum932.translatedRoot
  t1 := Elkies28.K28Z023.datum933.translatedRoot
  t2 := Elkies28.K28Z023.datum934.translatedRoot
  exponent := Elkies28.K28Z023.datum932.exponent
  root0 := Elkies28.K28Z023.datum932.root
  root1 := Elkies28.K28Z023.datum933.root
  root2 := Elkies28.K28Z023.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71349, by decide⟩ ⟨71350, by decide⟩ ⟨71351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145556) = [(71349, 2), (71350, 2), (71351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum932 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum933 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum934 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum932 (mem356 Elkies28.K28Z023.datum932 hm0) ⟨71349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum933 (mem356 Elkies28.K28Z023.datum933 hm1) ⟨71350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum934 (mem356 Elkies28.K28Z023.datum934 hm2) ⟨71351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145556

namespace Row145557
local instance : Fact (Nat.Prime 902753) := ⟨Elkies28.K28Z023.datum937.prime⟩
noncomputable def split : SplitData 902753 where
  t0 := Elkies28.K28Z023.datum937.translatedRoot
  t1 := Elkies28.K28Z023.datum938.translatedRoot
  t2 := Elkies28.K28Z023.datum939.translatedRoot
  exponent := Elkies28.K28Z023.datum937.exponent
  root0 := Elkies28.K28Z023.datum937.root
  root1 := Elkies28.K28Z023.datum938.root
  root2 := Elkies28.K28Z023.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71354, by decide⟩ ⟨71355, by decide⟩ ⟨71356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145557) = [(71354, 2), (71355, 2), (71356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum937 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum938 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum939 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum937 (mem356 Elkies28.K28Z023.datum937 hm0) ⟨71354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum938 (mem356 Elkies28.K28Z023.datum938 hm1) ⟨71355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum939 (mem356 Elkies28.K28Z023.datum939 hm2) ⟨71356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145557

namespace Row145558
local instance : Fact (Nat.Prime 902767) := ⟨Elkies28.K28Z023.datum940.prime⟩
noncomputable def split : SplitData 902767 where
  t0 := Elkies28.K28Z023.datum940.translatedRoot
  t1 := Elkies28.K28Z023.datum941.translatedRoot
  t2 := Elkies28.K28Z023.datum942.translatedRoot
  exponent := Elkies28.K28Z023.datum940.exponent
  root0 := Elkies28.K28Z023.datum940.root
  root1 := Elkies28.K28Z023.datum941.root
  root2 := Elkies28.K28Z023.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71357, by decide⟩ ⟨71358, by decide⟩ ⟨71359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145558) = [(71357, 2), (71358, 2), (71359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum940 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum941 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum942 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum940 (mem356 Elkies28.K28Z023.datum940 hm0) ⟨71357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum941 (mem356 Elkies28.K28Z023.datum941 hm1) ⟨71358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum942 (mem356 Elkies28.K28Z023.datum942 hm2) ⟨71359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145558

namespace Row145559
local instance : Fact (Nat.Prime 902771) := ⟨Elkies28.K28Z023.datum943.prime⟩
noncomputable def split : SplitData 902771 where
  t0 := Elkies28.K28Z023.datum943.translatedRoot
  t1 := Elkies28.K28Z023.datum944.translatedRoot
  t2 := Elkies28.K28Z023.datum945.translatedRoot
  exponent := Elkies28.K28Z023.datum943.exponent
  root0 := Elkies28.K28Z023.datum943.root
  root1 := Elkies28.K28Z023.datum944.root
  root2 := Elkies28.K28Z023.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71360, by decide⟩ ⟨71361, by decide⟩ ⟨71362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145559) = [(71360, 2), (71361, 2), (71362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum943 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum944 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum945 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum943 (mem356 Elkies28.K28Z023.datum943 hm0) ⟨71360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum944 (mem356 Elkies28.K28Z023.datum944 hm1) ⟨71361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum945 (mem356 Elkies28.K28Z023.datum945 hm2) ⟨71362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145559

namespace Row145560
local instance : Fact (Nat.Prime 902903) := ⟨Elkies28.K28Z023.datum951.prime⟩
noncomputable def split : SplitData 902903 where
  t0 := Elkies28.K28Z023.datum951.translatedRoot
  t1 := Elkies28.K28Z023.datum952.translatedRoot
  t2 := Elkies28.K28Z023.datum953.translatedRoot
  exponent := Elkies28.K28Z023.datum951.exponent
  root0 := Elkies28.K28Z023.datum951.root
  root1 := Elkies28.K28Z023.datum952.root
  root2 := Elkies28.K28Z023.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71368, by decide⟩ ⟨71369, by decide⟩ ⟨71370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145560) = [(71368, 2), (71369, 2), (71370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum951 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum952 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum953 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum951 (mem356 Elkies28.K28Z023.datum951 hm0) ⟨71368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum952 (mem356 Elkies28.K28Z023.datum952 hm1) ⟨71369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum953 (mem356 Elkies28.K28Z023.datum953 hm2) ⟨71370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145560

namespace Row145561
local instance : Fact (Nat.Prime 902977) := ⟨Elkies28.K28Z023.datum955.prime⟩
noncomputable def split : SplitData 902977 where
  t0 := Elkies28.K28Z023.datum955.translatedRoot
  t1 := Elkies28.K28Z023.datum956.translatedRoot
  t2 := Elkies28.K28Z023.datum957.translatedRoot
  exponent := Elkies28.K28Z023.datum955.exponent
  root0 := Elkies28.K28Z023.datum955.root
  root1 := Elkies28.K28Z023.datum956.root
  root2 := Elkies28.K28Z023.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71372, by decide⟩ ⟨71373, by decide⟩ ⟨71374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145561) = [(71372, 2), (71373, 2), (71374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum955 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum956 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum957 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum955 (mem356 Elkies28.K28Z023.datum955 hm0) ⟨71372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum956 (mem356 Elkies28.K28Z023.datum956 hm1) ⟨71373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum957 (mem356 Elkies28.K28Z023.datum957 hm2) ⟨71374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145561

namespace Row145562
local instance : Fact (Nat.Prime 903037) := ⟨Elkies28.K28Z023.datum962.prime⟩
noncomputable def split : SplitData 903037 where
  t0 := Elkies28.K28Z023.datum962.translatedRoot
  t1 := Elkies28.K28Z023.datum963.translatedRoot
  t2 := Elkies28.K28Z023.datum964.translatedRoot
  exponent := Elkies28.K28Z023.datum962.exponent
  root0 := Elkies28.K28Z023.datum962.root
  root1 := Elkies28.K28Z023.datum963.root
  root2 := Elkies28.K28Z023.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71379, by decide⟩ ⟨71380, by decide⟩ ⟨71381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145562) = [(71379, 2), (71380, 2), (71381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum962 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum963 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum964 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum962 (mem356 Elkies28.K28Z023.datum962 hm0) ⟨71379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum963 (mem356 Elkies28.K28Z023.datum963 hm1) ⟨71380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum964 (mem356 Elkies28.K28Z023.datum964 hm2) ⟨71381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145562

namespace Row145563
local instance : Fact (Nat.Prime 903079) := ⟨Elkies28.K28Z023.datum965.prime⟩
noncomputable def split : SplitData 903079 where
  t0 := Elkies28.K28Z023.datum965.translatedRoot
  t1 := Elkies28.K28Z023.datum966.translatedRoot
  t2 := Elkies28.K28Z023.datum967.translatedRoot
  exponent := Elkies28.K28Z023.datum965.exponent
  root0 := Elkies28.K28Z023.datum965.root
  root1 := Elkies28.K28Z023.datum966.root
  root2 := Elkies28.K28Z023.datum967.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71382, by decide⟩ ⟨71383, by decide⟩ ⟨71384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145563) = [(71382, 2), (71383, 2), (71384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum965 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum966 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum967 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum965 (mem356 Elkies28.K28Z023.datum965 hm0) ⟨71382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum966 (mem356 Elkies28.K28Z023.datum966 hm1) ⟨71383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum967 (mem356 Elkies28.K28Z023.datum967 hm2) ⟨71384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145563

namespace Row145564
local instance : Fact (Nat.Prime 903163) := ⟨Elkies28.K28Z023.datum969.prime⟩
noncomputable def split : SplitData 903163 where
  t0 := Elkies28.K28Z023.datum969.translatedRoot
  t1 := Elkies28.K28Z023.datum970.translatedRoot
  t2 := Elkies28.K28Z023.datum971.translatedRoot
  exponent := Elkies28.K28Z023.datum969.exponent
  root0 := Elkies28.K28Z023.datum969.root
  root1 := Elkies28.K28Z023.datum970.root
  root2 := Elkies28.K28Z023.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71386, by decide⟩ ⟨71387, by decide⟩ ⟨71388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145564) = [(71386, 2), (71387, 2), (71388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum969 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum970 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum971 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum969 (mem356 Elkies28.K28Z023.datum969 hm0) ⟨71386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum970 (mem356 Elkies28.K28Z023.datum970 hm1) ⟨71387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum971 (mem356 Elkies28.K28Z023.datum971 hm2) ⟨71388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145564

namespace Row145565
local instance : Fact (Nat.Prime 903389) := ⟨Elkies28.K28Z023.datum981.prime⟩
noncomputable def split : SplitData 903389 where
  t0 := Elkies28.K28Z023.datum981.translatedRoot
  t1 := Elkies28.K28Z023.datum982.translatedRoot
  t2 := Elkies28.K28Z023.datum983.translatedRoot
  exponent := Elkies28.K28Z023.datum981.exponent
  root0 := Elkies28.K28Z023.datum981.root
  root1 := Elkies28.K28Z023.datum982.root
  root2 := Elkies28.K28Z023.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71398, by decide⟩ ⟨71399, by decide⟩ ⟨71400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145565) = [(71398, 2), (71399, 2), (71400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum981 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum982 ∈ Elkies28.K28C356.rawData := by simp [Elkies28.K28C356.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum983 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum981 (mem356 Elkies28.K28Z023.datum981 hm0) ⟨71398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum982 (mem356 Elkies28.K28Z023.datum982 hm1) ⟨71399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum983 (mem357 Elkies28.K28Z023.datum983 hm2) ⟨71400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145565

namespace Row145566
local instance : Fact (Nat.Prime 903407) := ⟨Elkies28.K28Z023.datum986.prime⟩
noncomputable def split : SplitData 903407 where
  t0 := Elkies28.K28Z023.datum986.translatedRoot
  t1 := Elkies28.K28Z023.datum987.translatedRoot
  t2 := Elkies28.K28Z023.datum988.translatedRoot
  exponent := Elkies28.K28Z023.datum986.exponent
  root0 := Elkies28.K28Z023.datum986.root
  root1 := Elkies28.K28Z023.datum987.root
  root2 := Elkies28.K28Z023.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71403, by decide⟩ ⟨71404, by decide⟩ ⟨71405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145566) = [(71403, 2), (71404, 2), (71405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum986 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum987 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum988 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum986 (mem357 Elkies28.K28Z023.datum986 hm0) ⟨71403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum987 (mem357 Elkies28.K28Z023.datum987 hm1) ⟨71404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum988 (mem357 Elkies28.K28Z023.datum988 hm2) ⟨71405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145566

namespace Row145567
local instance : Fact (Nat.Prime 903421) := ⟨Elkies28.K28Z023.datum989.prime⟩
noncomputable def split : SplitData 903421 where
  t0 := Elkies28.K28Z023.datum989.translatedRoot
  t1 := Elkies28.K28Z023.datum990.translatedRoot
  t2 := Elkies28.K28Z023.datum991.translatedRoot
  exponent := Elkies28.K28Z023.datum989.exponent
  root0 := Elkies28.K28Z023.datum989.root
  root1 := Elkies28.K28Z023.datum990.root
  root2 := Elkies28.K28Z023.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71406, by decide⟩ ⟨71407, by decide⟩ ⟨71408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145567) = [(71406, 2), (71407, 2), (71408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum989 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum990 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum991 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z023.datum989 (mem357 Elkies28.K28Z023.datum989 hm0) ⟨71406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum990 (mem357 Elkies28.K28Z023.datum990 hm1) ⟨71407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z023.datum991 (mem357 Elkies28.K28Z023.datum991 hm2) ⟨71408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145567

namespace Row145568
local instance : Fact (Nat.Prime 903803) := ⟨Elkies28.K28Z024.datum011.prime⟩
noncomputable def split : SplitData 903803 where
  t0 := Elkies28.K28Z024.datum011.translatedRoot
  t1 := Elkies28.K28Z024.datum012.translatedRoot
  t2 := Elkies28.K28Z024.datum013.translatedRoot
  exponent := Elkies28.K28Z024.datum011.exponent
  root0 := Elkies28.K28Z024.datum011.root
  root1 := Elkies28.K28Z024.datum012.root
  root2 := Elkies28.K28Z024.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71428, by decide⟩ ⟨71429, by decide⟩ ⟨71430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145568) = [(71428, 2), (71429, 2), (71430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum011 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum012 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum013 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum011 (mem357 Elkies28.K28Z024.datum011 hm0) ⟨71428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum012 (mem357 Elkies28.K28Z024.datum012 hm1) ⟨71429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum013 (mem357 Elkies28.K28Z024.datum013 hm2) ⟨71430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145568

namespace Row145569
local instance : Fact (Nat.Prime 903883) := ⟨Elkies28.K28Z024.datum015.prime⟩
noncomputable def split : SplitData 903883 where
  t0 := Elkies28.K28Z024.datum015.translatedRoot
  t1 := Elkies28.K28Z024.datum016.translatedRoot
  t2 := Elkies28.K28Z024.datum017.translatedRoot
  exponent := Elkies28.K28Z024.datum015.exponent
  root0 := Elkies28.K28Z024.datum015.root
  root1 := Elkies28.K28Z024.datum016.root
  root2 := Elkies28.K28Z024.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71432, by decide⟩ ⟨71433, by decide⟩ ⟨71434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145569) = [(71432, 2), (71433, 2), (71434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum015 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum016 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum017 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum015 (mem357 Elkies28.K28Z024.datum015 hm0) ⟨71432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum016 (mem357 Elkies28.K28Z024.datum016 hm1) ⟨71433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum017 (mem357 Elkies28.K28Z024.datum017 hm2) ⟨71434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145569

namespace Row145570
local instance : Fact (Nat.Prime 904097) := ⟨Elkies28.K28Z024.datum030.prime⟩
noncomputable def split : SplitData 904097 where
  t0 := Elkies28.K28Z024.datum030.translatedRoot
  t1 := Elkies28.K28Z024.datum031.translatedRoot
  t2 := Elkies28.K28Z024.datum032.translatedRoot
  exponent := Elkies28.K28Z024.datum030.exponent
  root0 := Elkies28.K28Z024.datum030.root
  root1 := Elkies28.K28Z024.datum031.root
  root2 := Elkies28.K28Z024.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71447, by decide⟩ ⟨71448, by decide⟩ ⟨71449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145570) = [(71447, 2), (71448, 2), (71449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum030 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum031 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum032 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum030 (mem357 Elkies28.K28Z024.datum030 hm0) ⟨71447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum031 (mem357 Elkies28.K28Z024.datum031 hm1) ⟨71448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum032 (mem357 Elkies28.K28Z024.datum032 hm2) ⟨71449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145570

namespace Row145571
local instance : Fact (Nat.Prime 904117) := ⟨Elkies28.K28Z024.datum033.prime⟩
noncomputable def split : SplitData 904117 where
  t0 := Elkies28.K28Z024.datum033.translatedRoot
  t1 := Elkies28.K28Z024.datum034.translatedRoot
  t2 := Elkies28.K28Z024.datum035.translatedRoot
  exponent := Elkies28.K28Z024.datum033.exponent
  root0 := Elkies28.K28Z024.datum033.root
  root1 := Elkies28.K28Z024.datum034.root
  root2 := Elkies28.K28Z024.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71450, by decide⟩ ⟨71451, by decide⟩ ⟨71452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145571) = [(71450, 2), (71451, 2), (71452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum033 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum034 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum035 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum033 (mem357 Elkies28.K28Z024.datum033 hm0) ⟨71450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum034 (mem357 Elkies28.K28Z024.datum034 hm1) ⟨71451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum035 (mem357 Elkies28.K28Z024.datum035 hm2) ⟨71452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145571

namespace Row145572
local instance : Fact (Nat.Prime 904121) := ⟨Elkies28.K28Z024.datum036.prime⟩
noncomputable def split : SplitData 904121 where
  t0 := Elkies28.K28Z024.datum036.translatedRoot
  t1 := Elkies28.K28Z024.datum037.translatedRoot
  t2 := Elkies28.K28Z024.datum038.translatedRoot
  exponent := Elkies28.K28Z024.datum036.exponent
  root0 := Elkies28.K28Z024.datum036.root
  root1 := Elkies28.K28Z024.datum037.root
  root2 := Elkies28.K28Z024.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71453, by decide⟩ ⟨71454, by decide⟩ ⟨71455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145572) = [(71453, 2), (71454, 2), (71455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum036 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum037 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum038 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum036 (mem357 Elkies28.K28Z024.datum036 hm0) ⟨71453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum037 (mem357 Elkies28.K28Z024.datum037 hm1) ⟨71454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum038 (mem357 Elkies28.K28Z024.datum038 hm2) ⟨71455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145572

namespace Row145573
local instance : Fact (Nat.Prime 904207) := ⟨Elkies28.K28Z024.datum042.prime⟩
noncomputable def split : SplitData 904207 where
  t0 := Elkies28.K28Z024.datum042.translatedRoot
  t1 := Elkies28.K28Z024.datum043.translatedRoot
  t2 := Elkies28.K28Z024.datum044.translatedRoot
  exponent := Elkies28.K28Z024.datum042.exponent
  root0 := Elkies28.K28Z024.datum042.root
  root1 := Elkies28.K28Z024.datum043.root
  root2 := Elkies28.K28Z024.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71459, by decide⟩ ⟨71460, by decide⟩ ⟨71461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145573) = [(71459, 2), (71460, 2), (71461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum042 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum043 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum044 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum042 (mem357 Elkies28.K28Z024.datum042 hm0) ⟨71459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum043 (mem357 Elkies28.K28Z024.datum043 hm1) ⟨71460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum044 (mem357 Elkies28.K28Z024.datum044 hm2) ⟨71461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145573

namespace Row145574
local instance : Fact (Nat.Prime 904361) := ⟨Elkies28.K28Z024.datum048.prime⟩
noncomputable def split : SplitData 904361 where
  t0 := Elkies28.K28Z024.datum048.translatedRoot
  t1 := Elkies28.K28Z024.datum049.translatedRoot
  t2 := Elkies28.K28Z024.datum050.translatedRoot
  exponent := Elkies28.K28Z024.datum048.exponent
  root0 := Elkies28.K28Z024.datum048.root
  root1 := Elkies28.K28Z024.datum049.root
  root2 := Elkies28.K28Z024.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71465, by decide⟩ ⟨71466, by decide⟩ ⟨71467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145574) = [(71465, 2), (71466, 2), (71467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum048 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum049 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum050 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum048 (mem357 Elkies28.K28Z024.datum048 hm0) ⟨71465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum049 (mem357 Elkies28.K28Z024.datum049 hm1) ⟨71466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum050 (mem357 Elkies28.K28Z024.datum050 hm2) ⟨71467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145574

namespace Row145575
local instance : Fact (Nat.Prime 904627) := ⟨Elkies28.K28Z024.datum064.prime⟩
noncomputable def split : SplitData 904627 where
  t0 := Elkies28.K28Z024.datum064.translatedRoot
  t1 := Elkies28.K28Z024.datum065.translatedRoot
  t2 := Elkies28.K28Z024.datum066.translatedRoot
  exponent := Elkies28.K28Z024.datum064.exponent
  root0 := Elkies28.K28Z024.datum064.root
  root1 := Elkies28.K28Z024.datum065.root
  root2 := Elkies28.K28Z024.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71481, by decide⟩ ⟨71482, by decide⟩ ⟨71483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145575) = [(71481, 2), (71482, 2), (71483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum064 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum065 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum066 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum064 (mem357 Elkies28.K28Z024.datum064 hm0) ⟨71481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum065 (mem357 Elkies28.K28Z024.datum065 hm1) ⟨71482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum066 (mem357 Elkies28.K28Z024.datum066 hm2) ⟨71483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145575

namespace Row145576
local instance : Fact (Nat.Prime 904667) := ⟨Elkies28.K28Z024.datum070.prime⟩
noncomputable def split : SplitData 904667 where
  t0 := Elkies28.K28Z024.datum070.translatedRoot
  t1 := Elkies28.K28Z024.datum071.translatedRoot
  t2 := Elkies28.K28Z024.datum072.translatedRoot
  exponent := Elkies28.K28Z024.datum070.exponent
  root0 := Elkies28.K28Z024.datum070.root
  root1 := Elkies28.K28Z024.datum071.root
  root2 := Elkies28.K28Z024.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71487, by decide⟩ ⟨71488, by decide⟩ ⟨71489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145576) = [(71487, 2), (71488, 2), (71489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum070 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum071 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum072 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum070 (mem357 Elkies28.K28Z024.datum070 hm0) ⟨71487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum071 (mem357 Elkies28.K28Z024.datum071 hm1) ⟨71488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum072 (mem357 Elkies28.K28Z024.datum072 hm2) ⟨71489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145576

namespace Row145577
local instance : Fact (Nat.Prime 904781) := ⟨Elkies28.K28Z024.datum077.prime⟩
noncomputable def split : SplitData 904781 where
  t0 := Elkies28.K28Z024.datum077.translatedRoot
  t1 := Elkies28.K28Z024.datum078.translatedRoot
  t2 := Elkies28.K28Z024.datum079.translatedRoot
  exponent := Elkies28.K28Z024.datum077.exponent
  root0 := Elkies28.K28Z024.datum077.root
  root1 := Elkies28.K28Z024.datum078.root
  root2 := Elkies28.K28Z024.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71494, by decide⟩ ⟨71495, by decide⟩ ⟨71496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145577) = [(71494, 2), (71495, 2), (71496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum077 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum078 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum079 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum077 (mem357 Elkies28.K28Z024.datum077 hm0) ⟨71494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum078 (mem357 Elkies28.K28Z024.datum078 hm1) ⟨71495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum079 (mem357 Elkies28.K28Z024.datum079 hm2) ⟨71496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145577

namespace Row145578
local instance : Fact (Nat.Prime 904793) := ⟨Elkies28.K28Z024.datum081.prime⟩
noncomputable def split : SplitData 904793 where
  t0 := Elkies28.K28Z024.datum081.translatedRoot
  t1 := Elkies28.K28Z024.datum082.translatedRoot
  t2 := Elkies28.K28Z024.datum083.translatedRoot
  exponent := Elkies28.K28Z024.datum081.exponent
  root0 := Elkies28.K28Z024.datum081.root
  root1 := Elkies28.K28Z024.datum082.root
  root2 := Elkies28.K28Z024.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71498, by decide⟩ ⟨71499, by decide⟩ ⟨71500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145578) = [(71498, 2), (71499, 2), (71500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum081 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum082 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum083 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum081 (mem357 Elkies28.K28Z024.datum081 hm0) ⟨71498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum082 (mem357 Elkies28.K28Z024.datum082 hm1) ⟨71499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum083 (mem357 Elkies28.K28Z024.datum083 hm2) ⟨71500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145578

namespace Row145579
local instance : Fact (Nat.Prime 904823) := ⟨Elkies28.K28Z024.datum085.prime⟩
noncomputable def split : SplitData 904823 where
  t0 := Elkies28.K28Z024.datum085.translatedRoot
  t1 := Elkies28.K28Z024.datum086.translatedRoot
  t2 := Elkies28.K28Z024.datum087.translatedRoot
  exponent := Elkies28.K28Z024.datum085.exponent
  root0 := Elkies28.K28Z024.datum085.root
  root1 := Elkies28.K28Z024.datum086.root
  root2 := Elkies28.K28Z024.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71502, by decide⟩ ⟨71503, by decide⟩ ⟨71504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145579) = [(71502, 2), (71503, 2), (71504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum085 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum086 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum087 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum085 (mem357 Elkies28.K28Z024.datum085 hm0) ⟨71502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum086 (mem357 Elkies28.K28Z024.datum086 hm1) ⟨71503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum087 (mem357 Elkies28.K28Z024.datum087 hm2) ⟨71504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145579

namespace Row145580
local instance : Fact (Nat.Prime 904919) := ⟨Elkies28.K28Z024.datum092.prime⟩
noncomputable def split : SplitData 904919 where
  t0 := Elkies28.K28Z024.datum092.translatedRoot
  t1 := Elkies28.K28Z024.datum093.translatedRoot
  t2 := Elkies28.K28Z024.datum094.translatedRoot
  exponent := Elkies28.K28Z024.datum092.exponent
  root0 := Elkies28.K28Z024.datum092.root
  root1 := Elkies28.K28Z024.datum093.root
  root2 := Elkies28.K28Z024.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71509, by decide⟩ ⟨71510, by decide⟩ ⟨71511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145580) = [(71509, 2), (71510, 2), (71511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum092 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum093 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum094 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum092 (mem357 Elkies28.K28Z024.datum092 hm0) ⟨71509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum093 (mem357 Elkies28.K28Z024.datum093 hm1) ⟨71510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum094 (mem357 Elkies28.K28Z024.datum094 hm2) ⟨71511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145580

namespace Row145581
local instance : Fact (Nat.Prime 904999) := ⟨Elkies28.K28Z024.datum096.prime⟩
noncomputable def split : SplitData 904999 where
  t0 := Elkies28.K28Z024.datum096.translatedRoot
  t1 := Elkies28.K28Z024.datum097.translatedRoot
  t2 := Elkies28.K28Z024.datum098.translatedRoot
  exponent := Elkies28.K28Z024.datum096.exponent
  root0 := Elkies28.K28Z024.datum096.root
  root1 := Elkies28.K28Z024.datum097.root
  root2 := Elkies28.K28Z024.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71513, by decide⟩ ⟨71514, by decide⟩ ⟨71515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145581) = [(71513, 2), (71514, 2), (71515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum096 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum097 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum098 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum096 (mem357 Elkies28.K28Z024.datum096 hm0) ⟨71513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum097 (mem357 Elkies28.K28Z024.datum097 hm1) ⟨71514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum098 (mem357 Elkies28.K28Z024.datum098 hm2) ⟨71515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145581

namespace Row145582
local instance : Fact (Nat.Prime 905087) := ⟨Elkies28.K28Z024.datum102.prime⟩
noncomputable def split : SplitData 905087 where
  t0 := Elkies28.K28Z024.datum102.translatedRoot
  t1 := Elkies28.K28Z024.datum103.translatedRoot
  t2 := Elkies28.K28Z024.datum104.translatedRoot
  exponent := Elkies28.K28Z024.datum102.exponent
  root0 := Elkies28.K28Z024.datum102.root
  root1 := Elkies28.K28Z024.datum103.root
  root2 := Elkies28.K28Z024.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71519, by decide⟩ ⟨71520, by decide⟩ ⟨71521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145582) = [(71519, 2), (71520, 2), (71521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum102 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum103 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum104 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum102 (mem357 Elkies28.K28Z024.datum102 hm0) ⟨71519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum103 (mem357 Elkies28.K28Z024.datum103 hm1) ⟨71520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum104 (mem357 Elkies28.K28Z024.datum104 hm2) ⟨71521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145582

namespace Row145583
local instance : Fact (Nat.Prime 905143) := ⟨Elkies28.K28Z024.datum107.prime⟩
noncomputable def split : SplitData 905143 where
  t0 := Elkies28.K28Z024.datum107.translatedRoot
  t1 := Elkies28.K28Z024.datum108.translatedRoot
  t2 := Elkies28.K28Z024.datum109.translatedRoot
  exponent := Elkies28.K28Z024.datum107.exponent
  root0 := Elkies28.K28Z024.datum107.root
  root1 := Elkies28.K28Z024.datum108.root
  root2 := Elkies28.K28Z024.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71524, by decide⟩ ⟨71525, by decide⟩ ⟨71526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145583) = [(71524, 2), (71525, 2), (71526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum107 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum108 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum109 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum107 (mem357 Elkies28.K28Z024.datum107 hm0) ⟨71524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum108 (mem357 Elkies28.K28Z024.datum108 hm1) ⟨71525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum109 (mem357 Elkies28.K28Z024.datum109 hm2) ⟨71526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145583

namespace Row145584
local instance : Fact (Nat.Prime 905207) := ⟨Elkies28.K28Z024.datum113.prime⟩
noncomputable def split : SplitData 905207 where
  t0 := Elkies28.K28Z024.datum113.translatedRoot
  t1 := Elkies28.K28Z024.datum114.translatedRoot
  t2 := Elkies28.K28Z024.datum115.translatedRoot
  exponent := Elkies28.K28Z024.datum113.exponent
  root0 := Elkies28.K28Z024.datum113.root
  root1 := Elkies28.K28Z024.datum114.root
  root2 := Elkies28.K28Z024.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71530, by decide⟩ ⟨71531, by decide⟩ ⟨71532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145584) = [(71530, 2), (71531, 2), (71532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum113 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum114 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum115 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum113 (mem357 Elkies28.K28Z024.datum113 hm0) ⟨71530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum114 (mem357 Elkies28.K28Z024.datum114 hm1) ⟨71531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum115 (mem357 Elkies28.K28Z024.datum115 hm2) ⟨71532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145584

namespace Row145585
local instance : Fact (Nat.Prime 905269) := ⟨Elkies28.K28Z024.datum119.prime⟩
noncomputable def split : SplitData 905269 where
  t0 := Elkies28.K28Z024.datum119.translatedRoot
  t1 := Elkies28.K28Z024.datum120.translatedRoot
  t2 := Elkies28.K28Z024.datum121.translatedRoot
  exponent := Elkies28.K28Z024.datum119.exponent
  root0 := Elkies28.K28Z024.datum119.root
  root1 := Elkies28.K28Z024.datum120.root
  root2 := Elkies28.K28Z024.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71536, by decide⟩ ⟨71537, by decide⟩ ⟨71538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145585) = [(71536, 2), (71537, 2), (71538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum119 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum120 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum121 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum119 (mem357 Elkies28.K28Z024.datum119 hm0) ⟨71536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum120 (mem357 Elkies28.K28Z024.datum120 hm1) ⟨71537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum121 (mem357 Elkies28.K28Z024.datum121 hm2) ⟨71538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145585

namespace Row145586
local instance : Fact (Nat.Prime 905339) := ⟨Elkies28.K28Z024.datum124.prime⟩
noncomputable def split : SplitData 905339 where
  t0 := Elkies28.K28Z024.datum124.translatedRoot
  t1 := Elkies28.K28Z024.datum125.translatedRoot
  t2 := Elkies28.K28Z024.datum126.translatedRoot
  exponent := Elkies28.K28Z024.datum124.exponent
  root0 := Elkies28.K28Z024.datum124.root
  root1 := Elkies28.K28Z024.datum125.root
  root2 := Elkies28.K28Z024.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71541, by decide⟩ ⟨71542, by decide⟩ ⟨71543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145586) = [(71541, 2), (71542, 2), (71543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum124 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum125 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum126 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum124 (mem357 Elkies28.K28Z024.datum124 hm0) ⟨71541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum125 (mem357 Elkies28.K28Z024.datum125 hm1) ⟨71542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum126 (mem357 Elkies28.K28Z024.datum126 hm2) ⟨71543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145586

namespace Row145587
local instance : Fact (Nat.Prime 905413) := ⟨Elkies28.K28Z024.datum129.prime⟩
noncomputable def split : SplitData 905413 where
  t0 := Elkies28.K28Z024.datum129.translatedRoot
  t1 := Elkies28.K28Z024.datum130.translatedRoot
  t2 := Elkies28.K28Z024.datum131.translatedRoot
  exponent := Elkies28.K28Z024.datum129.exponent
  root0 := Elkies28.K28Z024.datum129.root
  root1 := Elkies28.K28Z024.datum130.root
  root2 := Elkies28.K28Z024.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71546, by decide⟩ ⟨71547, by decide⟩ ⟨71548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145587) = [(71546, 2), (71547, 2), (71548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum129 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum130 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum131 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum129 (mem357 Elkies28.K28Z024.datum129 hm0) ⟨71546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum130 (mem357 Elkies28.K28Z024.datum130 hm1) ⟨71547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum131 (mem357 Elkies28.K28Z024.datum131 hm2) ⟨71548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145587

namespace Row145588
local instance : Fact (Nat.Prime 905491) := ⟨Elkies28.K28Z024.datum135.prime⟩
noncomputable def split : SplitData 905491 where
  t0 := Elkies28.K28Z024.datum135.translatedRoot
  t1 := Elkies28.K28Z024.datum136.translatedRoot
  t2 := Elkies28.K28Z024.datum137.translatedRoot
  exponent := Elkies28.K28Z024.datum135.exponent
  root0 := Elkies28.K28Z024.datum135.root
  root1 := Elkies28.K28Z024.datum136.root
  root2 := Elkies28.K28Z024.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71552, by decide⟩ ⟨71553, by decide⟩ ⟨71554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145588) = [(71552, 2), (71553, 2), (71554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum135 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum136 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum137 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum135 (mem357 Elkies28.K28Z024.datum135 hm0) ⟨71552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum136 (mem357 Elkies28.K28Z024.datum136 hm1) ⟨71553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum137 (mem357 Elkies28.K28Z024.datum137 hm2) ⟨71554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145588

namespace Row145589
local instance : Fact (Nat.Prime 905497) := ⟨Elkies28.K28Z024.datum138.prime⟩
noncomputable def split : SplitData 905497 where
  t0 := Elkies28.K28Z024.datum138.translatedRoot
  t1 := Elkies28.K28Z024.datum139.translatedRoot
  t2 := Elkies28.K28Z024.datum140.translatedRoot
  exponent := Elkies28.K28Z024.datum138.exponent
  root0 := Elkies28.K28Z024.datum138.root
  root1 := Elkies28.K28Z024.datum139.root
  root2 := Elkies28.K28Z024.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71555, by decide⟩ ⟨71556, by decide⟩ ⟨71557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145589) = [(71555, 2), (71556, 2), (71557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum138 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum139 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum140 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum138 (mem357 Elkies28.K28Z024.datum138 hm0) ⟨71555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum139 (mem357 Elkies28.K28Z024.datum139 hm1) ⟨71556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum140 (mem357 Elkies28.K28Z024.datum140 hm2) ⟨71557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145589

namespace Row145590
local instance : Fact (Nat.Prime 905581) := ⟨Elkies28.K28Z024.datum142.prime⟩
noncomputable def split : SplitData 905581 where
  t0 := Elkies28.K28Z024.datum142.translatedRoot
  t1 := Elkies28.K28Z024.datum143.translatedRoot
  t2 := Elkies28.K28Z024.datum144.translatedRoot
  exponent := Elkies28.K28Z024.datum142.exponent
  root0 := Elkies28.K28Z024.datum142.root
  root1 := Elkies28.K28Z024.datum143.root
  root2 := Elkies28.K28Z024.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71559, by decide⟩ ⟨71560, by decide⟩ ⟨71561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145590) = [(71559, 2), (71560, 2), (71561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum142 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum143 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum144 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum142 (mem357 Elkies28.K28Z024.datum142 hm0) ⟨71559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum143 (mem357 Elkies28.K28Z024.datum143 hm1) ⟨71560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum144 (mem357 Elkies28.K28Z024.datum144 hm2) ⟨71561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145590

namespace Row145591
local instance : Fact (Nat.Prime 905647) := ⟨Elkies28.K28Z024.datum149.prime⟩
noncomputable def split : SplitData 905647 where
  t0 := Elkies28.K28Z024.datum149.translatedRoot
  t1 := Elkies28.K28Z024.datum150.translatedRoot
  t2 := Elkies28.K28Z024.datum151.translatedRoot
  exponent := Elkies28.K28Z024.datum149.exponent
  root0 := Elkies28.K28Z024.datum149.root
  root1 := Elkies28.K28Z024.datum150.root
  root2 := Elkies28.K28Z024.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71566, by decide⟩ ⟨71567, by decide⟩ ⟨71568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145591) = [(71566, 2), (71567, 2), (71568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum149 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum150 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum151 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum149 (mem357 Elkies28.K28Z024.datum149 hm0) ⟨71566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum150 (mem357 Elkies28.K28Z024.datum150 hm1) ⟨71567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum151 (mem357 Elkies28.K28Z024.datum151 hm2) ⟨71568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145591

namespace Row145592
local instance : Fact (Nat.Prime 905651) := ⟨Elkies28.K28Z024.datum152.prime⟩
noncomputable def split : SplitData 905651 where
  t0 := Elkies28.K28Z024.datum152.translatedRoot
  t1 := Elkies28.K28Z024.datum153.translatedRoot
  t2 := Elkies28.K28Z024.datum154.translatedRoot
  exponent := Elkies28.K28Z024.datum152.exponent
  root0 := Elkies28.K28Z024.datum152.root
  root1 := Elkies28.K28Z024.datum153.root
  root2 := Elkies28.K28Z024.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71569, by decide⟩ ⟨71570, by decide⟩ ⟨71571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145592) = [(71569, 2), (71570, 2), (71571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum152 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum153 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum154 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum152 (mem357 Elkies28.K28Z024.datum152 hm0) ⟨71569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum153 (mem357 Elkies28.K28Z024.datum153 hm1) ⟨71570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum154 (mem357 Elkies28.K28Z024.datum154 hm2) ⟨71571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145592

namespace Row145593
local instance : Fact (Nat.Prime 905687) := ⟨Elkies28.K28Z024.datum158.prime⟩
noncomputable def split : SplitData 905687 where
  t0 := Elkies28.K28Z024.datum158.translatedRoot
  t1 := Elkies28.K28Z024.datum159.translatedRoot
  t2 := Elkies28.K28Z024.datum160.translatedRoot
  exponent := Elkies28.K28Z024.datum158.exponent
  root0 := Elkies28.K28Z024.datum158.root
  root1 := Elkies28.K28Z024.datum159.root
  root2 := Elkies28.K28Z024.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71575, by decide⟩ ⟨71576, by decide⟩ ⟨71577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145593) = [(71575, 2), (71576, 2), (71577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum158 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum159 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum160 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum158 (mem357 Elkies28.K28Z024.datum158 hm0) ⟨71575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum159 (mem357 Elkies28.K28Z024.datum159 hm1) ⟨71576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum160 (mem357 Elkies28.K28Z024.datum160 hm2) ⟨71577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145593

namespace Row145594
local instance : Fact (Nat.Prime 905897) := ⟨Elkies28.K28Z024.datum170.prime⟩
noncomputable def split : SplitData 905897 where
  t0 := Elkies28.K28Z024.datum170.translatedRoot
  t1 := Elkies28.K28Z024.datum171.translatedRoot
  t2 := Elkies28.K28Z024.datum172.translatedRoot
  exponent := Elkies28.K28Z024.datum170.exponent
  root0 := Elkies28.K28Z024.datum170.root
  root1 := Elkies28.K28Z024.datum171.root
  root2 := Elkies28.K28Z024.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71587, by decide⟩ ⟨71588, by decide⟩ ⟨71589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145594) = [(71587, 2), (71588, 2), (71589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum170 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum171 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum172 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum170 (mem357 Elkies28.K28Z024.datum170 hm0) ⟨71587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum171 (mem357 Elkies28.K28Z024.datum171 hm1) ⟨71588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum172 (mem357 Elkies28.K28Z024.datum172 hm2) ⟨71589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145594

namespace Row145595
local instance : Fact (Nat.Prime 906013) := ⟨Elkies28.K28Z024.datum180.prime⟩
noncomputable def split : SplitData 906013 where
  t0 := Elkies28.K28Z024.datum180.translatedRoot
  t1 := Elkies28.K28Z024.datum181.translatedRoot
  t2 := Elkies28.K28Z024.datum182.translatedRoot
  exponent := Elkies28.K28Z024.datum180.exponent
  root0 := Elkies28.K28Z024.datum180.root
  root1 := Elkies28.K28Z024.datum181.root
  root2 := Elkies28.K28Z024.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71597, by decide⟩ ⟨71598, by decide⟩ ⟨71599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145595) = [(71597, 2), (71598, 2), (71599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum180 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum181 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum182 ∈ Elkies28.K28C357.rawData := by simp [Elkies28.K28C357.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum180 (mem357 Elkies28.K28Z024.datum180 hm0) ⟨71597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum181 (mem357 Elkies28.K28Z024.datum181 hm1) ⟨71598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum182 (mem357 Elkies28.K28Z024.datum182 hm2) ⟨71599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145595

namespace Row145596
local instance : Fact (Nat.Prime 906023) := ⟨Elkies28.K28Z024.datum183.prime⟩
noncomputable def split : SplitData 906023 where
  t0 := Elkies28.K28Z024.datum183.translatedRoot
  t1 := Elkies28.K28Z024.datum184.translatedRoot
  t2 := Elkies28.K28Z024.datum185.translatedRoot
  exponent := Elkies28.K28Z024.datum183.exponent
  root0 := Elkies28.K28Z024.datum183.root
  root1 := Elkies28.K28Z024.datum184.root
  root2 := Elkies28.K28Z024.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71600, by decide⟩ ⟨71601, by decide⟩ ⟨71602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145596) = [(71600, 2), (71601, 2), (71602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum183 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum184 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum185 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum183 (mem358 Elkies28.K28Z024.datum183 hm0) ⟨71600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum184 (mem358 Elkies28.K28Z024.datum184 hm1) ⟨71601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum185 (mem358 Elkies28.K28Z024.datum185 hm2) ⟨71602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145596

namespace Row145597
local instance : Fact (Nat.Prime 906089) := ⟨Elkies28.K28Z024.datum188.prime⟩
noncomputable def split : SplitData 906089 where
  t0 := Elkies28.K28Z024.datum188.translatedRoot
  t1 := Elkies28.K28Z024.datum189.translatedRoot
  t2 := Elkies28.K28Z024.datum190.translatedRoot
  exponent := Elkies28.K28Z024.datum188.exponent
  root0 := Elkies28.K28Z024.datum188.root
  root1 := Elkies28.K28Z024.datum189.root
  root2 := Elkies28.K28Z024.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71605, by decide⟩ ⟨71606, by decide⟩ ⟨71607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145597) = [(71605, 2), (71606, 2), (71607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum188 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum189 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum190 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum188 (mem358 Elkies28.K28Z024.datum188 hm0) ⟨71605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum189 (mem358 Elkies28.K28Z024.datum189 hm1) ⟨71606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum190 (mem358 Elkies28.K28Z024.datum190 hm2) ⟨71607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145597

namespace Row145598
local instance : Fact (Nat.Prime 906197) := ⟨Elkies28.K28Z024.datum196.prime⟩
noncomputable def split : SplitData 906197 where
  t0 := Elkies28.K28Z024.datum196.translatedRoot
  t1 := Elkies28.K28Z024.datum197.translatedRoot
  t2 := Elkies28.K28Z024.datum198.translatedRoot
  exponent := Elkies28.K28Z024.datum196.exponent
  root0 := Elkies28.K28Z024.datum196.root
  root1 := Elkies28.K28Z024.datum197.root
  root2 := Elkies28.K28Z024.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71613, by decide⟩ ⟨71614, by decide⟩ ⟨71615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145598) = [(71613, 2), (71614, 2), (71615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum196 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum197 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum198 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum196 (mem358 Elkies28.K28Z024.datum196 hm0) ⟨71613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum197 (mem358 Elkies28.K28Z024.datum197 hm1) ⟨71614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum198 (mem358 Elkies28.K28Z024.datum198 hm2) ⟨71615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145598

namespace Row145599
local instance : Fact (Nat.Prime 906317) := ⟨Elkies28.K28Z024.datum203.prime⟩
noncomputable def split : SplitData 906317 where
  t0 := Elkies28.K28Z024.datum203.translatedRoot
  t1 := Elkies28.K28Z024.datum204.translatedRoot
  t2 := Elkies28.K28Z024.datum205.translatedRoot
  exponent := Elkies28.K28Z024.datum203.exponent
  root0 := Elkies28.K28Z024.datum203.root
  root1 := Elkies28.K28Z024.datum204.root
  root2 := Elkies28.K28Z024.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71620, by decide⟩ ⟨71621, by decide⟩ ⟨71622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145599) = [(71620, 2), (71621, 2), (71622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum203 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum204 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum205 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum203 (mem358 Elkies28.K28Z024.datum203 hm0) ⟨71620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum204 (mem358 Elkies28.K28Z024.datum204 hm1) ⟨71621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum205 (mem358 Elkies28.K28Z024.datum205 hm2) ⟨71622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145599

namespace Row145600
local instance : Fact (Nat.Prime 906331) := ⟨Elkies28.K28Z024.datum207.prime⟩
noncomputable def split : SplitData 906331 where
  t0 := Elkies28.K28Z024.datum207.translatedRoot
  t1 := Elkies28.K28Z024.datum208.translatedRoot
  t2 := Elkies28.K28Z024.datum209.translatedRoot
  exponent := Elkies28.K28Z024.datum207.exponent
  root0 := Elkies28.K28Z024.datum207.root
  root1 := Elkies28.K28Z024.datum208.root
  root2 := Elkies28.K28Z024.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71624, by decide⟩ ⟨71625, by decide⟩ ⟨71626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145600) = [(71624, 2), (71625, 2), (71626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum207 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum208 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum209 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum207 (mem358 Elkies28.K28Z024.datum207 hm0) ⟨71624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum208 (mem358 Elkies28.K28Z024.datum208 hm1) ⟨71625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum209 (mem358 Elkies28.K28Z024.datum209 hm2) ⟨71626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145600

namespace Row145601
local instance : Fact (Nat.Prime 906523) := ⟨Elkies28.K28Z024.datum221.prime⟩
noncomputable def split : SplitData 906523 where
  t0 := Elkies28.K28Z024.datum221.translatedRoot
  t1 := Elkies28.K28Z024.datum222.translatedRoot
  t2 := Elkies28.K28Z024.datum223.translatedRoot
  exponent := Elkies28.K28Z024.datum221.exponent
  root0 := Elkies28.K28Z024.datum221.root
  root1 := Elkies28.K28Z024.datum222.root
  root2 := Elkies28.K28Z024.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71638, by decide⟩ ⟨71639, by decide⟩ ⟨71640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145601) = [(71638, 2), (71639, 2), (71640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum221 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum222 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum223 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum221 (mem358 Elkies28.K28Z024.datum221 hm0) ⟨71638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum222 (mem358 Elkies28.K28Z024.datum222 hm1) ⟨71639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum223 (mem358 Elkies28.K28Z024.datum223 hm2) ⟨71640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145601

namespace Row145602
local instance : Fact (Nat.Prime 906541) := ⟨Elkies28.K28Z024.datum224.prime⟩
noncomputable def split : SplitData 906541 where
  t0 := Elkies28.K28Z024.datum224.translatedRoot
  t1 := Elkies28.K28Z024.datum225.translatedRoot
  t2 := Elkies28.K28Z024.datum226.translatedRoot
  exponent := Elkies28.K28Z024.datum224.exponent
  root0 := Elkies28.K28Z024.datum224.root
  root1 := Elkies28.K28Z024.datum225.root
  root2 := Elkies28.K28Z024.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71641, by decide⟩ ⟨71642, by decide⟩ ⟨71643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145602) = [(71641, 2), (71642, 2), (71643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum224 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum225 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum226 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum224 (mem358 Elkies28.K28Z024.datum224 hm0) ⟨71641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum225 (mem358 Elkies28.K28Z024.datum225 hm1) ⟨71642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum226 (mem358 Elkies28.K28Z024.datum226 hm2) ⟨71643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145602

namespace Row145603
local instance : Fact (Nat.Prime 906557) := ⟨Elkies28.K28Z024.datum227.prime⟩
noncomputable def split : SplitData 906557 where
  t0 := Elkies28.K28Z024.datum227.translatedRoot
  t1 := Elkies28.K28Z024.datum228.translatedRoot
  t2 := Elkies28.K28Z024.datum229.translatedRoot
  exponent := Elkies28.K28Z024.datum227.exponent
  root0 := Elkies28.K28Z024.datum227.root
  root1 := Elkies28.K28Z024.datum228.root
  root2 := Elkies28.K28Z024.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71644, by decide⟩ ⟨71645, by decide⟩ ⟨71646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145603) = [(71644, 2), (71645, 2), (71646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum227 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum228 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum229 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum227 (mem358 Elkies28.K28Z024.datum227 hm0) ⟨71644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum228 (mem358 Elkies28.K28Z024.datum228 hm1) ⟨71645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum229 (mem358 Elkies28.K28Z024.datum229 hm2) ⟨71646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145603

namespace Row145604
local instance : Fact (Nat.Prime 906649) := ⟨Elkies28.K28Z024.datum233.prime⟩
noncomputable def split : SplitData 906649 where
  t0 := Elkies28.K28Z024.datum233.translatedRoot
  t1 := Elkies28.K28Z024.datum234.translatedRoot
  t2 := Elkies28.K28Z024.datum235.translatedRoot
  exponent := Elkies28.K28Z024.datum233.exponent
  root0 := Elkies28.K28Z024.datum233.root
  root1 := Elkies28.K28Z024.datum234.root
  root2 := Elkies28.K28Z024.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71650, by decide⟩ ⟨71651, by decide⟩ ⟨71652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145604) = [(71650, 2), (71651, 2), (71652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum233 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum234 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum235 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum233 (mem358 Elkies28.K28Z024.datum233 hm0) ⟨71650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum234 (mem358 Elkies28.K28Z024.datum234 hm1) ⟨71651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum235 (mem358 Elkies28.K28Z024.datum235 hm2) ⟨71652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145604

namespace Row145605
local instance : Fact (Nat.Prime 906757) := ⟨Elkies28.K28Z024.datum242.prime⟩
noncomputable def split : SplitData 906757 where
  t0 := Elkies28.K28Z024.datum242.translatedRoot
  t1 := Elkies28.K28Z024.datum243.translatedRoot
  t2 := Elkies28.K28Z024.datum244.translatedRoot
  exponent := Elkies28.K28Z024.datum242.exponent
  root0 := Elkies28.K28Z024.datum242.root
  root1 := Elkies28.K28Z024.datum243.root
  root2 := Elkies28.K28Z024.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71659, by decide⟩ ⟨71660, by decide⟩ ⟨71661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145605) = [(71659, 2), (71660, 2), (71661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum242 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum243 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum244 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum242 (mem358 Elkies28.K28Z024.datum242 hm0) ⟨71659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum243 (mem358 Elkies28.K28Z024.datum243 hm1) ⟨71660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum244 (mem358 Elkies28.K28Z024.datum244 hm2) ⟨71661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145605

namespace Row145606
local instance : Fact (Nat.Prime 906869) := ⟨Elkies28.K28Z024.datum248.prime⟩
noncomputable def split : SplitData 906869 where
  t0 := Elkies28.K28Z024.datum248.translatedRoot
  t1 := Elkies28.K28Z024.datum249.translatedRoot
  t2 := Elkies28.K28Z024.datum250.translatedRoot
  exponent := Elkies28.K28Z024.datum248.exponent
  root0 := Elkies28.K28Z024.datum248.root
  root1 := Elkies28.K28Z024.datum249.root
  root2 := Elkies28.K28Z024.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71665, by decide⟩ ⟨71666, by decide⟩ ⟨71667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145606) = [(71665, 2), (71666, 2), (71667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum248 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum249 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum250 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum248 (mem358 Elkies28.K28Z024.datum248 hm0) ⟨71665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum249 (mem358 Elkies28.K28Z024.datum249 hm1) ⟨71666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum250 (mem358 Elkies28.K28Z024.datum250 hm2) ⟨71667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145606

namespace Row145607
local instance : Fact (Nat.Prime 906949) := ⟨Elkies28.K28Z024.datum255.prime⟩
noncomputable def split : SplitData 906949 where
  t0 := Elkies28.K28Z024.datum255.translatedRoot
  t1 := Elkies28.K28Z024.datum256.translatedRoot
  t2 := Elkies28.K28Z024.datum257.translatedRoot
  exponent := Elkies28.K28Z024.datum255.exponent
  root0 := Elkies28.K28Z024.datum255.root
  root1 := Elkies28.K28Z024.datum256.root
  root2 := Elkies28.K28Z024.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71672, by decide⟩ ⟨71673, by decide⟩ ⟨71674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145607) = [(71672, 2), (71673, 2), (71674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum255 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum256 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum257 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum255 (mem358 Elkies28.K28Z024.datum255 hm0) ⟨71672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum256 (mem358 Elkies28.K28Z024.datum256 hm1) ⟨71673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum257 (mem358 Elkies28.K28Z024.datum257 hm2) ⟨71674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145607

namespace Row145608
local instance : Fact (Nat.Prime 906973) := ⟨Elkies28.K28Z024.datum258.prime⟩
noncomputable def split : SplitData 906973 where
  t0 := Elkies28.K28Z024.datum258.translatedRoot
  t1 := Elkies28.K28Z024.datum259.translatedRoot
  t2 := Elkies28.K28Z024.datum260.translatedRoot
  exponent := Elkies28.K28Z024.datum258.exponent
  root0 := Elkies28.K28Z024.datum258.root
  root1 := Elkies28.K28Z024.datum259.root
  root2 := Elkies28.K28Z024.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71675, by decide⟩ ⟨71676, by decide⟩ ⟨71677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145608) = [(71675, 2), (71676, 2), (71677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum258 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum259 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum260 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum258 (mem358 Elkies28.K28Z024.datum258 hm0) ⟨71675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum259 (mem358 Elkies28.K28Z024.datum259 hm1) ⟨71676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum260 (mem358 Elkies28.K28Z024.datum260 hm2) ⟨71677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145608

namespace Row145609
local instance : Fact (Nat.Prime 907073) := ⟨Elkies28.K28Z024.datum262.prime⟩
noncomputable def split : SplitData 907073 where
  t0 := Elkies28.K28Z024.datum262.translatedRoot
  t1 := Elkies28.K28Z024.datum263.translatedRoot
  t2 := Elkies28.K28Z024.datum264.translatedRoot
  exponent := Elkies28.K28Z024.datum262.exponent
  root0 := Elkies28.K28Z024.datum262.root
  root1 := Elkies28.K28Z024.datum263.root
  root2 := Elkies28.K28Z024.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71679, by decide⟩ ⟨71680, by decide⟩ ⟨71681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145609) = [(71679, 2), (71680, 2), (71681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum262 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum263 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum264 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum262 (mem358 Elkies28.K28Z024.datum262 hm0) ⟨71679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum263 (mem358 Elkies28.K28Z024.datum263 hm1) ⟨71680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum264 (mem358 Elkies28.K28Z024.datum264 hm2) ⟨71681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145609

namespace Row145610
local instance : Fact (Nat.Prime 907163) := ⟨Elkies28.K28Z024.datum268.prime⟩
noncomputable def split : SplitData 907163 where
  t0 := Elkies28.K28Z024.datum268.translatedRoot
  t1 := Elkies28.K28Z024.datum269.translatedRoot
  t2 := Elkies28.K28Z024.datum270.translatedRoot
  exponent := Elkies28.K28Z024.datum268.exponent
  root0 := Elkies28.K28Z024.datum268.root
  root1 := Elkies28.K28Z024.datum269.root
  root2 := Elkies28.K28Z024.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71685, by decide⟩ ⟨71686, by decide⟩ ⟨71687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145610) = [(71685, 2), (71686, 2), (71687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum268 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum269 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum270 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum268 (mem358 Elkies28.K28Z024.datum268 hm0) ⟨71685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum269 (mem358 Elkies28.K28Z024.datum269 hm1) ⟨71686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum270 (mem358 Elkies28.K28Z024.datum270 hm2) ⟨71687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145610

namespace Row145611
local instance : Fact (Nat.Prime 907183) := ⟨Elkies28.K28Z024.datum271.prime⟩
noncomputable def split : SplitData 907183 where
  t0 := Elkies28.K28Z024.datum271.translatedRoot
  t1 := Elkies28.K28Z024.datum272.translatedRoot
  t2 := Elkies28.K28Z024.datum273.translatedRoot
  exponent := Elkies28.K28Z024.datum271.exponent
  root0 := Elkies28.K28Z024.datum271.root
  root1 := Elkies28.K28Z024.datum272.root
  root2 := Elkies28.K28Z024.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71688, by decide⟩ ⟨71689, by decide⟩ ⟨71690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145611) = [(71688, 2), (71689, 2), (71690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum271 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum272 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum273 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum271 (mem358 Elkies28.K28Z024.datum271 hm0) ⟨71688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum272 (mem358 Elkies28.K28Z024.datum272 hm1) ⟨71689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum273 (mem358 Elkies28.K28Z024.datum273 hm2) ⟨71690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145611

namespace Row145612
local instance : Fact (Nat.Prime 907217) := ⟨Elkies28.K28Z024.datum277.prime⟩
noncomputable def split : SplitData 907217 where
  t0 := Elkies28.K28Z024.datum277.translatedRoot
  t1 := Elkies28.K28Z024.datum278.translatedRoot
  t2 := Elkies28.K28Z024.datum279.translatedRoot
  exponent := Elkies28.K28Z024.datum277.exponent
  root0 := Elkies28.K28Z024.datum277.root
  root1 := Elkies28.K28Z024.datum278.root
  root2 := Elkies28.K28Z024.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71694, by decide⟩ ⟨71695, by decide⟩ ⟨71696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145612) = [(71694, 2), (71695, 2), (71696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum277 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum278 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum279 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum277 (mem358 Elkies28.K28Z024.datum277 hm0) ⟨71694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum278 (mem358 Elkies28.K28Z024.datum278 hm1) ⟨71695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum279 (mem358 Elkies28.K28Z024.datum279 hm2) ⟨71696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145612

namespace Row145613
local instance : Fact (Nat.Prime 907237) := ⟨Elkies28.K28Z024.datum280.prime⟩
noncomputable def split : SplitData 907237 where
  t0 := Elkies28.K28Z024.datum280.translatedRoot
  t1 := Elkies28.K28Z024.datum281.translatedRoot
  t2 := Elkies28.K28Z024.datum282.translatedRoot
  exponent := Elkies28.K28Z024.datum280.exponent
  root0 := Elkies28.K28Z024.datum280.root
  root1 := Elkies28.K28Z024.datum281.root
  root2 := Elkies28.K28Z024.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71697, by decide⟩ ⟨71698, by decide⟩ ⟨71699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145613) = [(71697, 2), (71698, 2), (71699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum280 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum281 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum282 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum280 (mem358 Elkies28.K28Z024.datum280 hm0) ⟨71697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum281 (mem358 Elkies28.K28Z024.datum281 hm1) ⟨71698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum282 (mem358 Elkies28.K28Z024.datum282 hm2) ⟨71699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145613

namespace Row145614
local instance : Fact (Nat.Prime 907363) := ⟨Elkies28.K28Z024.datum286.prime⟩
noncomputable def split : SplitData 907363 where
  t0 := Elkies28.K28Z024.datum286.translatedRoot
  t1 := Elkies28.K28Z024.datum287.translatedRoot
  t2 := Elkies28.K28Z024.datum288.translatedRoot
  exponent := Elkies28.K28Z024.datum286.exponent
  root0 := Elkies28.K28Z024.datum286.root
  root1 := Elkies28.K28Z024.datum287.root
  root2 := Elkies28.K28Z024.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71703, by decide⟩ ⟨71704, by decide⟩ ⟨71705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145614) = [(71703, 2), (71704, 2), (71705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum286 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum287 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum288 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum286 (mem358 Elkies28.K28Z024.datum286 hm0) ⟨71703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum287 (mem358 Elkies28.K28Z024.datum287 hm1) ⟨71704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum288 (mem358 Elkies28.K28Z024.datum288 hm2) ⟨71705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145614

namespace Row145615
local instance : Fact (Nat.Prime 907369) := ⟨Elkies28.K28Z024.datum290.prime⟩
noncomputable def split : SplitData 907369 where
  t0 := Elkies28.K28Z024.datum290.translatedRoot
  t1 := Elkies28.K28Z024.datum291.translatedRoot
  t2 := Elkies28.K28Z024.datum292.translatedRoot
  exponent := Elkies28.K28Z024.datum290.exponent
  root0 := Elkies28.K28Z024.datum290.root
  root1 := Elkies28.K28Z024.datum291.root
  root2 := Elkies28.K28Z024.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71707, by decide⟩ ⟨71708, by decide⟩ ⟨71709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145615) = [(71707, 2), (71708, 2), (71709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum290 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum291 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum292 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum290 (mem358 Elkies28.K28Z024.datum290 hm0) ⟨71707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum291 (mem358 Elkies28.K28Z024.datum291 hm1) ⟨71708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum292 (mem358 Elkies28.K28Z024.datum292 hm2) ⟨71709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145615

namespace Row145616
local instance : Fact (Nat.Prime 907391) := ⟨Elkies28.K28Z024.datum293.prime⟩
noncomputable def split : SplitData 907391 where
  t0 := Elkies28.K28Z024.datum293.translatedRoot
  t1 := Elkies28.K28Z024.datum294.translatedRoot
  t2 := Elkies28.K28Z024.datum295.translatedRoot
  exponent := Elkies28.K28Z024.datum293.exponent
  root0 := Elkies28.K28Z024.datum293.root
  root1 := Elkies28.K28Z024.datum294.root
  root2 := Elkies28.K28Z024.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71710, by decide⟩ ⟨71711, by decide⟩ ⟨71712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145616) = [(71710, 2), (71711, 2), (71712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum293 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum294 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum295 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum293 (mem358 Elkies28.K28Z024.datum293 hm0) ⟨71710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum294 (mem358 Elkies28.K28Z024.datum294 hm1) ⟨71711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum295 (mem358 Elkies28.K28Z024.datum295 hm2) ⟨71712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145616

namespace Row145617
local instance : Fact (Nat.Prime 907427) := ⟨Elkies28.K28Z024.datum297.prime⟩
noncomputable def split : SplitData 907427 where
  t0 := Elkies28.K28Z024.datum297.translatedRoot
  t1 := Elkies28.K28Z024.datum298.translatedRoot
  t2 := Elkies28.K28Z024.datum299.translatedRoot
  exponent := Elkies28.K28Z024.datum297.exponent
  root0 := Elkies28.K28Z024.datum297.root
  root1 := Elkies28.K28Z024.datum298.root
  root2 := Elkies28.K28Z024.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71714, by decide⟩ ⟨71715, by decide⟩ ⟨71716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145617) = [(71714, 2), (71715, 2), (71716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum297 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum298 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum299 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum297 (mem358 Elkies28.K28Z024.datum297 hm0) ⟨71714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum298 (mem358 Elkies28.K28Z024.datum298 hm1) ⟨71715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum299 (mem358 Elkies28.K28Z024.datum299 hm2) ⟨71716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145617

namespace Row145618
local instance : Fact (Nat.Prime 907457) := ⟨Elkies28.K28Z024.datum302.prime⟩
noncomputable def split : SplitData 907457 where
  t0 := Elkies28.K28Z024.datum302.translatedRoot
  t1 := Elkies28.K28Z024.datum303.translatedRoot
  t2 := Elkies28.K28Z024.datum304.translatedRoot
  exponent := Elkies28.K28Z024.datum302.exponent
  root0 := Elkies28.K28Z024.datum302.root
  root1 := Elkies28.K28Z024.datum303.root
  root2 := Elkies28.K28Z024.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71719, by decide⟩ ⟨71720, by decide⟩ ⟨71721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145618) = [(71719, 2), (71720, 2), (71721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum302 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum303 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum304 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum302 (mem358 Elkies28.K28Z024.datum302 hm0) ⟨71719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum303 (mem358 Elkies28.K28Z024.datum303 hm1) ⟨71720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum304 (mem358 Elkies28.K28Z024.datum304 hm2) ⟨71721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145618

namespace Row145619
local instance : Fact (Nat.Prime 907493) := ⟨Elkies28.K28Z024.datum307.prime⟩
noncomputable def split : SplitData 907493 where
  t0 := Elkies28.K28Z024.datum307.translatedRoot
  t1 := Elkies28.K28Z024.datum308.translatedRoot
  t2 := Elkies28.K28Z024.datum309.translatedRoot
  exponent := Elkies28.K28Z024.datum307.exponent
  root0 := Elkies28.K28Z024.datum307.root
  root1 := Elkies28.K28Z024.datum308.root
  root2 := Elkies28.K28Z024.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71724, by decide⟩ ⟨71725, by decide⟩ ⟨71726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145619) = [(71724, 2), (71725, 2), (71726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum307 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum308 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum309 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum307 (mem358 Elkies28.K28Z024.datum307 hm0) ⟨71724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum308 (mem358 Elkies28.K28Z024.datum308 hm1) ⟨71725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum309 (mem358 Elkies28.K28Z024.datum309 hm2) ⟨71726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145619

namespace Row145620
local instance : Fact (Nat.Prime 907549) := ⟨Elkies28.K28Z024.datum312.prime⟩
noncomputable def split : SplitData 907549 where
  t0 := Elkies28.K28Z024.datum312.translatedRoot
  t1 := Elkies28.K28Z024.datum313.translatedRoot
  t2 := Elkies28.K28Z024.datum314.translatedRoot
  exponent := Elkies28.K28Z024.datum312.exponent
  root0 := Elkies28.K28Z024.datum312.root
  root1 := Elkies28.K28Z024.datum313.root
  root2 := Elkies28.K28Z024.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71729, by decide⟩ ⟨71730, by decide⟩ ⟨71731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145620) = [(71729, 2), (71730, 2), (71731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum312 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum313 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum314 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum312 (mem358 Elkies28.K28Z024.datum312 hm0) ⟨71729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum313 (mem358 Elkies28.K28Z024.datum313 hm1) ⟨71730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum314 (mem358 Elkies28.K28Z024.datum314 hm2) ⟨71731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145620

namespace Row145621
local instance : Fact (Nat.Prime 907693) := ⟨Elkies28.K28Z024.datum320.prime⟩
noncomputable def split : SplitData 907693 where
  t0 := Elkies28.K28Z024.datum320.translatedRoot
  t1 := Elkies28.K28Z024.datum321.translatedRoot
  t2 := Elkies28.K28Z024.datum322.translatedRoot
  exponent := Elkies28.K28Z024.datum320.exponent
  root0 := Elkies28.K28Z024.datum320.root
  root1 := Elkies28.K28Z024.datum321.root
  root2 := Elkies28.K28Z024.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71737, by decide⟩ ⟨71738, by decide⟩ ⟨71739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145621) = [(71737, 2), (71738, 2), (71739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum320 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum321 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum322 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum320 (mem358 Elkies28.K28Z024.datum320 hm0) ⟨71737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum321 (mem358 Elkies28.K28Z024.datum321 hm1) ⟨71738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum322 (mem358 Elkies28.K28Z024.datum322 hm2) ⟨71739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145621

namespace Row145622
local instance : Fact (Nat.Prime 907723) := ⟨Elkies28.K28Z024.datum323.prime⟩
noncomputable def split : SplitData 907723 where
  t0 := Elkies28.K28Z024.datum323.translatedRoot
  t1 := Elkies28.K28Z024.datum324.translatedRoot
  t2 := Elkies28.K28Z024.datum325.translatedRoot
  exponent := Elkies28.K28Z024.datum323.exponent
  root0 := Elkies28.K28Z024.datum323.root
  root1 := Elkies28.K28Z024.datum324.root
  root2 := Elkies28.K28Z024.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71740, by decide⟩ ⟨71741, by decide⟩ ⟨71742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145622) = [(71740, 2), (71741, 2), (71742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum323 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum324 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum325 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum323 (mem358 Elkies28.K28Z024.datum323 hm0) ⟨71740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum324 (mem358 Elkies28.K28Z024.datum324 hm1) ⟨71741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum325 (mem358 Elkies28.K28Z024.datum325 hm2) ⟨71742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145622

namespace Row145623
local instance : Fact (Nat.Prime 907807) := ⟨Elkies28.K28Z024.datum328.prime⟩
noncomputable def split : SplitData 907807 where
  t0 := Elkies28.K28Z024.datum328.translatedRoot
  t1 := Elkies28.K28Z024.datum329.translatedRoot
  t2 := Elkies28.K28Z024.datum330.translatedRoot
  exponent := Elkies28.K28Z024.datum328.exponent
  root0 := Elkies28.K28Z024.datum328.root
  root1 := Elkies28.K28Z024.datum329.root
  root2 := Elkies28.K28Z024.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71745, by decide⟩ ⟨71746, by decide⟩ ⟨71747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145623) = [(71745, 2), (71746, 2), (71747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum328 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum329 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum330 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum328 (mem358 Elkies28.K28Z024.datum328 hm0) ⟨71745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum329 (mem358 Elkies28.K28Z024.datum329 hm1) ⟨71746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum330 (mem358 Elkies28.K28Z024.datum330 hm2) ⟨71747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145623

namespace Row145624
local instance : Fact (Nat.Prime 907843) := ⟨Elkies28.K28Z024.datum333.prime⟩
noncomputable def split : SplitData 907843 where
  t0 := Elkies28.K28Z024.datum333.translatedRoot
  t1 := Elkies28.K28Z024.datum334.translatedRoot
  t2 := Elkies28.K28Z024.datum335.translatedRoot
  exponent := Elkies28.K28Z024.datum333.exponent
  root0 := Elkies28.K28Z024.datum333.root
  root1 := Elkies28.K28Z024.datum334.root
  root2 := Elkies28.K28Z024.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71750, by decide⟩ ⟨71751, by decide⟩ ⟨71752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145624) = [(71750, 2), (71751, 2), (71752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum333 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum334 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum335 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum333 (mem358 Elkies28.K28Z024.datum333 hm0) ⟨71750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum334 (mem358 Elkies28.K28Z024.datum334 hm1) ⟨71751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum335 (mem358 Elkies28.K28Z024.datum335 hm2) ⟨71752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145624

namespace Row145625
local instance : Fact (Nat.Prime 908003) := ⟨Elkies28.K28Z024.datum344.prime⟩
noncomputable def split : SplitData 908003 where
  t0 := Elkies28.K28Z024.datum344.translatedRoot
  t1 := Elkies28.K28Z024.datum345.translatedRoot
  t2 := Elkies28.K28Z024.datum346.translatedRoot
  exponent := Elkies28.K28Z024.datum344.exponent
  root0 := Elkies28.K28Z024.datum344.root
  root1 := Elkies28.K28Z024.datum345.root
  root2 := Elkies28.K28Z024.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71761, by decide⟩ ⟨71762, by decide⟩ ⟨71763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145625) = [(71761, 2), (71762, 2), (71763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum344 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum345 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum346 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum344 (mem358 Elkies28.K28Z024.datum344 hm0) ⟨71761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum345 (mem358 Elkies28.K28Z024.datum345 hm1) ⟨71762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum346 (mem358 Elkies28.K28Z024.datum346 hm2) ⟨71763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145625

namespace Row145626
local instance : Fact (Nat.Prime 908041) := ⟨Elkies28.K28Z024.datum347.prime⟩
noncomputable def split : SplitData 908041 where
  t0 := Elkies28.K28Z024.datum347.translatedRoot
  t1 := Elkies28.K28Z024.datum348.translatedRoot
  t2 := Elkies28.K28Z024.datum349.translatedRoot
  exponent := Elkies28.K28Z024.datum347.exponent
  root0 := Elkies28.K28Z024.datum347.root
  root1 := Elkies28.K28Z024.datum348.root
  root2 := Elkies28.K28Z024.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71764, by decide⟩ ⟨71765, by decide⟩ ⟨71766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145626) = [(71764, 2), (71765, 2), (71766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum347 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum348 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum349 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum347 (mem358 Elkies28.K28Z024.datum347 hm0) ⟨71764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum348 (mem358 Elkies28.K28Z024.datum348 hm1) ⟨71765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum349 (mem358 Elkies28.K28Z024.datum349 hm2) ⟨71766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145626

namespace Row145627
local instance : Fact (Nat.Prime 908221) := ⟨Elkies28.K28Z024.datum355.prime⟩
noncomputable def split : SplitData 908221 where
  t0 := Elkies28.K28Z024.datum355.translatedRoot
  t1 := Elkies28.K28Z024.datum356.translatedRoot
  t2 := Elkies28.K28Z024.datum357.translatedRoot
  exponent := Elkies28.K28Z024.datum355.exponent
  root0 := Elkies28.K28Z024.datum355.root
  root1 := Elkies28.K28Z024.datum356.root
  root2 := Elkies28.K28Z024.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71772, by decide⟩ ⟨71773, by decide⟩ ⟨71774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145627) = [(71772, 2), (71773, 2), (71774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum355 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum356 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum357 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum355 (mem358 Elkies28.K28Z024.datum355 hm0) ⟨71772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum356 (mem358 Elkies28.K28Z024.datum356 hm1) ⟨71773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum357 (mem358 Elkies28.K28Z024.datum357 hm2) ⟨71774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145627

namespace Row145628
local instance : Fact (Nat.Prime 908377) := ⟨Elkies28.K28Z024.datum364.prime⟩
noncomputable def split : SplitData 908377 where
  t0 := Elkies28.K28Z024.datum364.translatedRoot
  t1 := Elkies28.K28Z024.datum365.translatedRoot
  t2 := Elkies28.K28Z024.datum366.translatedRoot
  exponent := Elkies28.K28Z024.datum364.exponent
  root0 := Elkies28.K28Z024.datum364.root
  root1 := Elkies28.K28Z024.datum365.root
  root2 := Elkies28.K28Z024.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71781, by decide⟩ ⟨71782, by decide⟩ ⟨71783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145628) = [(71781, 2), (71782, 2), (71783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum364 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum365 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum366 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum364 (mem358 Elkies28.K28Z024.datum364 hm0) ⟨71781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum365 (mem358 Elkies28.K28Z024.datum365 hm1) ⟨71782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum366 (mem358 Elkies28.K28Z024.datum366 hm2) ⟨71783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145628

namespace Row145629
local instance : Fact (Nat.Prime 908449) := ⟨Elkies28.K28Z024.datum368.prime⟩
noncomputable def split : SplitData 908449 where
  t0 := Elkies28.K28Z024.datum368.translatedRoot
  t1 := Elkies28.K28Z024.datum369.translatedRoot
  t2 := Elkies28.K28Z024.datum370.translatedRoot
  exponent := Elkies28.K28Z024.datum368.exponent
  root0 := Elkies28.K28Z024.datum368.root
  root1 := Elkies28.K28Z024.datum369.root
  root2 := Elkies28.K28Z024.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71785, by decide⟩ ⟨71786, by decide⟩ ⟨71787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145629) = [(71785, 2), (71786, 2), (71787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum368 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum369 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum370 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum368 (mem358 Elkies28.K28Z024.datum368 hm0) ⟨71785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum369 (mem358 Elkies28.K28Z024.datum369 hm1) ⟨71786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum370 (mem358 Elkies28.K28Z024.datum370 hm2) ⟨71787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145629

namespace Row145630
local instance : Fact (Nat.Prime 908459) := ⟨Elkies28.K28Z024.datum371.prime⟩
noncomputable def split : SplitData 908459 where
  t0 := Elkies28.K28Z024.datum371.translatedRoot
  t1 := Elkies28.K28Z024.datum372.translatedRoot
  t2 := Elkies28.K28Z024.datum373.translatedRoot
  exponent := Elkies28.K28Z024.datum371.exponent
  root0 := Elkies28.K28Z024.datum371.root
  root1 := Elkies28.K28Z024.datum372.root
  root2 := Elkies28.K28Z024.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71788, by decide⟩ ⟨71789, by decide⟩ ⟨71790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145630) = [(71788, 2), (71789, 2), (71790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum371 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum372 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum373 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum371 (mem358 Elkies28.K28Z024.datum371 hm0) ⟨71788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum372 (mem358 Elkies28.K28Z024.datum372 hm1) ⟨71789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum373 (mem358 Elkies28.K28Z024.datum373 hm2) ⟨71790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145630

namespace Row145631
local instance : Fact (Nat.Prime 908527) := ⟨Elkies28.K28Z024.datum376.prime⟩
noncomputable def split : SplitData 908527 where
  t0 := Elkies28.K28Z024.datum376.translatedRoot
  t1 := Elkies28.K28Z024.datum377.translatedRoot
  t2 := Elkies28.K28Z024.datum378.translatedRoot
  exponent := Elkies28.K28Z024.datum376.exponent
  root0 := Elkies28.K28Z024.datum376.root
  root1 := Elkies28.K28Z024.datum377.root
  root2 := Elkies28.K28Z024.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71793, by decide⟩ ⟨71794, by decide⟩ ⟨71795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145631) = [(71793, 2), (71794, 2), (71795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum376 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum377 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum378 ∈ Elkies28.K28C358.rawData := by simp [Elkies28.K28C358.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum376 (mem358 Elkies28.K28Z024.datum376 hm0) ⟨71793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum377 (mem358 Elkies28.K28Z024.datum377 hm1) ⟨71794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum378 (mem358 Elkies28.K28Z024.datum378 hm2) ⟨71795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145631

namespace Row145632
local instance : Fact (Nat.Prime 908603) := ⟨Elkies28.K28Z024.datum384.prime⟩
noncomputable def split : SplitData 908603 where
  t0 := Elkies28.K28Z024.datum384.translatedRoot
  t1 := Elkies28.K28Z024.datum385.translatedRoot
  t2 := Elkies28.K28Z024.datum386.translatedRoot
  exponent := Elkies28.K28Z024.datum384.exponent
  root0 := Elkies28.K28Z024.datum384.root
  root1 := Elkies28.K28Z024.datum385.root
  root2 := Elkies28.K28Z024.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71801, by decide⟩ ⟨71802, by decide⟩ ⟨71803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145632) = [(71801, 2), (71802, 2), (71803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum384 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum385 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum386 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum384 (mem359 Elkies28.K28Z024.datum384 hm0) ⟨71801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum385 (mem359 Elkies28.K28Z024.datum385 hm1) ⟨71802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum386 (mem359 Elkies28.K28Z024.datum386 hm2) ⟨71803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145632

namespace Row145633
local instance : Fact (Nat.Prime 908671) := ⟨Elkies28.K28Z024.datum390.prime⟩
noncomputable def split : SplitData 908671 where
  t0 := Elkies28.K28Z024.datum390.translatedRoot
  t1 := Elkies28.K28Z024.datum391.translatedRoot
  t2 := Elkies28.K28Z024.datum392.translatedRoot
  exponent := Elkies28.K28Z024.datum390.exponent
  root0 := Elkies28.K28Z024.datum390.root
  root1 := Elkies28.K28Z024.datum391.root
  root2 := Elkies28.K28Z024.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71807, by decide⟩ ⟨71808, by decide⟩ ⟨71809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145633) = [(71807, 2), (71808, 2), (71809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum390 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum391 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum392 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum390 (mem359 Elkies28.K28Z024.datum390 hm0) ⟨71807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum391 (mem359 Elkies28.K28Z024.datum391 hm1) ⟨71808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum392 (mem359 Elkies28.K28Z024.datum392 hm2) ⟨71809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145633

namespace Row145634
local instance : Fact (Nat.Prime 908723) := ⟨Elkies28.K28Z024.datum394.prime⟩
noncomputable def split : SplitData 908723 where
  t0 := Elkies28.K28Z024.datum394.translatedRoot
  t1 := Elkies28.K28Z024.datum395.translatedRoot
  t2 := Elkies28.K28Z024.datum396.translatedRoot
  exponent := Elkies28.K28Z024.datum394.exponent
  root0 := Elkies28.K28Z024.datum394.root
  root1 := Elkies28.K28Z024.datum395.root
  root2 := Elkies28.K28Z024.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71811, by decide⟩ ⟨71812, by decide⟩ ⟨71813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145634) = [(71811, 2), (71812, 2), (71813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum394 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum395 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum396 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum394 (mem359 Elkies28.K28Z024.datum394 hm0) ⟨71811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum395 (mem359 Elkies28.K28Z024.datum395 hm1) ⟨71812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum396 (mem359 Elkies28.K28Z024.datum396 hm2) ⟨71813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145634

namespace Row145635
local instance : Fact (Nat.Prime 908879) := ⟨Elkies28.K28Z024.datum409.prime⟩
noncomputable def split : SplitData 908879 where
  t0 := Elkies28.K28Z024.datum409.translatedRoot
  t1 := Elkies28.K28Z024.datum410.translatedRoot
  t2 := Elkies28.K28Z024.datum411.translatedRoot
  exponent := Elkies28.K28Z024.datum409.exponent
  root0 := Elkies28.K28Z024.datum409.root
  root1 := Elkies28.K28Z024.datum410.root
  root2 := Elkies28.K28Z024.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71826, by decide⟩ ⟨71827, by decide⟩ ⟨71828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145635) = [(71826, 2), (71827, 2), (71828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum409 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum410 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum411 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum409 (mem359 Elkies28.K28Z024.datum409 hm0) ⟨71826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum410 (mem359 Elkies28.K28Z024.datum410 hm1) ⟨71827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum411 (mem359 Elkies28.K28Z024.datum411 hm2) ⟨71828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145635

namespace Row145636
local instance : Fact (Nat.Prime 908927) := ⟨Elkies28.K28Z024.datum415.prime⟩
noncomputable def split : SplitData 908927 where
  t0 := Elkies28.K28Z024.datum415.translatedRoot
  t1 := Elkies28.K28Z024.datum416.translatedRoot
  t2 := Elkies28.K28Z024.datum417.translatedRoot
  exponent := Elkies28.K28Z024.datum415.exponent
  root0 := Elkies28.K28Z024.datum415.root
  root1 := Elkies28.K28Z024.datum416.root
  root2 := Elkies28.K28Z024.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71832, by decide⟩ ⟨71833, by decide⟩ ⟨71834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145636) = [(71832, 2), (71833, 2), (71834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum415 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum416 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum417 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum415 (mem359 Elkies28.K28Z024.datum415 hm0) ⟨71832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum416 (mem359 Elkies28.K28Z024.datum416 hm1) ⟨71833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum417 (mem359 Elkies28.K28Z024.datum417 hm2) ⟨71834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145636

namespace Row145637
local instance : Fact (Nat.Prime 908959) := ⟨Elkies28.K28Z024.datum418.prime⟩
noncomputable def split : SplitData 908959 where
  t0 := Elkies28.K28Z024.datum418.translatedRoot
  t1 := Elkies28.K28Z024.datum419.translatedRoot
  t2 := Elkies28.K28Z024.datum420.translatedRoot
  exponent := Elkies28.K28Z024.datum418.exponent
  root0 := Elkies28.K28Z024.datum418.root
  root1 := Elkies28.K28Z024.datum419.root
  root2 := Elkies28.K28Z024.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71835, by decide⟩ ⟨71836, by decide⟩ ⟨71837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145637) = [(71835, 2), (71836, 2), (71837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum418 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum419 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum420 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum418 (mem359 Elkies28.K28Z024.datum418 hm0) ⟨71835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum419 (mem359 Elkies28.K28Z024.datum419 hm1) ⟨71836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum420 (mem359 Elkies28.K28Z024.datum420 hm2) ⟨71837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145637

namespace Row145638
local instance : Fact (Nat.Prime 909133) := ⟨Elkies28.K28Z024.datum429.prime⟩
noncomputable def split : SplitData 909133 where
  t0 := Elkies28.K28Z024.datum429.translatedRoot
  t1 := Elkies28.K28Z024.datum430.translatedRoot
  t2 := Elkies28.K28Z024.datum431.translatedRoot
  exponent := Elkies28.K28Z024.datum429.exponent
  root0 := Elkies28.K28Z024.datum429.root
  root1 := Elkies28.K28Z024.datum430.root
  root2 := Elkies28.K28Z024.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71846, by decide⟩ ⟨71847, by decide⟩ ⟨71848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145638) = [(71846, 2), (71847, 2), (71848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum429 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum430 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum431 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum429 (mem359 Elkies28.K28Z024.datum429 hm0) ⟨71846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum430 (mem359 Elkies28.K28Z024.datum430 hm1) ⟨71847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum431 (mem359 Elkies28.K28Z024.datum431 hm2) ⟨71848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145638

namespace Row145639
local instance : Fact (Nat.Prime 909151) := ⟨Elkies28.K28Z024.datum432.prime⟩
noncomputable def split : SplitData 909151 where
  t0 := Elkies28.K28Z024.datum432.translatedRoot
  t1 := Elkies28.K28Z024.datum433.translatedRoot
  t2 := Elkies28.K28Z024.datum434.translatedRoot
  exponent := Elkies28.K28Z024.datum432.exponent
  root0 := Elkies28.K28Z024.datum432.root
  root1 := Elkies28.K28Z024.datum433.root
  root2 := Elkies28.K28Z024.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71849, by decide⟩ ⟨71850, by decide⟩ ⟨71851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145639) = [(71849, 2), (71850, 2), (71851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum432 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum433 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum434 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum432 (mem359 Elkies28.K28Z024.datum432 hm0) ⟨71849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum433 (mem359 Elkies28.K28Z024.datum433 hm1) ⟨71850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum434 (mem359 Elkies28.K28Z024.datum434 hm2) ⟨71851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145639

namespace Row145640
local instance : Fact (Nat.Prime 909217) := ⟨Elkies28.K28Z024.datum435.prime⟩
noncomputable def split : SplitData 909217 where
  t0 := Elkies28.K28Z024.datum435.translatedRoot
  t1 := Elkies28.K28Z024.datum436.translatedRoot
  t2 := Elkies28.K28Z024.datum437.translatedRoot
  exponent := Elkies28.K28Z024.datum435.exponent
  root0 := Elkies28.K28Z024.datum435.root
  root1 := Elkies28.K28Z024.datum436.root
  root2 := Elkies28.K28Z024.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71852, by decide⟩ ⟨71853, by decide⟩ ⟨71854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145640) = [(71852, 2), (71853, 2), (71854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum435 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum436 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum437 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum435 (mem359 Elkies28.K28Z024.datum435 hm0) ⟨71852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum436 (mem359 Elkies28.K28Z024.datum436 hm1) ⟨71853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum437 (mem359 Elkies28.K28Z024.datum437 hm2) ⟨71854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145640

namespace Row145641
local instance : Fact (Nat.Prime 909253) := ⟨Elkies28.K28Z024.datum440.prime⟩
noncomputable def split : SplitData 909253 where
  t0 := Elkies28.K28Z024.datum440.translatedRoot
  t1 := Elkies28.K28Z024.datum441.translatedRoot
  t2 := Elkies28.K28Z024.datum442.translatedRoot
  exponent := Elkies28.K28Z024.datum440.exponent
  root0 := Elkies28.K28Z024.datum440.root
  root1 := Elkies28.K28Z024.datum441.root
  root2 := Elkies28.K28Z024.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71857, by decide⟩ ⟨71858, by decide⟩ ⟨71859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145641) = [(71857, 2), (71858, 2), (71859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum440 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum441 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum442 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum440 (mem359 Elkies28.K28Z024.datum440 hm0) ⟨71857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum441 (mem359 Elkies28.K28Z024.datum441 hm1) ⟨71858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum442 (mem359 Elkies28.K28Z024.datum442 hm2) ⟨71859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145641

namespace Row145642
local instance : Fact (Nat.Prime 909287) := ⟨Elkies28.K28Z024.datum444.prime⟩
noncomputable def split : SplitData 909287 where
  t0 := Elkies28.K28Z024.datum444.translatedRoot
  t1 := Elkies28.K28Z024.datum445.translatedRoot
  t2 := Elkies28.K28Z024.datum446.translatedRoot
  exponent := Elkies28.K28Z024.datum444.exponent
  root0 := Elkies28.K28Z024.datum444.root
  root1 := Elkies28.K28Z024.datum445.root
  root2 := Elkies28.K28Z024.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71861, by decide⟩ ⟨71862, by decide⟩ ⟨71863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145642) = [(71861, 2), (71862, 2), (71863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum444 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum445 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum446 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum444 (mem359 Elkies28.K28Z024.datum444 hm0) ⟨71861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum445 (mem359 Elkies28.K28Z024.datum445 hm1) ⟨71862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum446 (mem359 Elkies28.K28Z024.datum446 hm2) ⟨71863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145642

namespace Row145643
local instance : Fact (Nat.Prime 909329) := ⟨Elkies28.K28Z024.datum452.prime⟩
noncomputable def split : SplitData 909329 where
  t0 := Elkies28.K28Z024.datum452.translatedRoot
  t1 := Elkies28.K28Z024.datum453.translatedRoot
  t2 := Elkies28.K28Z024.datum454.translatedRoot
  exponent := Elkies28.K28Z024.datum452.exponent
  root0 := Elkies28.K28Z024.datum452.root
  root1 := Elkies28.K28Z024.datum453.root
  root2 := Elkies28.K28Z024.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71869, by decide⟩ ⟨71870, by decide⟩ ⟨71871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145643) = [(71869, 2), (71870, 2), (71871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum452 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum453 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum454 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum452 (mem359 Elkies28.K28Z024.datum452 hm0) ⟨71869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum453 (mem359 Elkies28.K28Z024.datum453 hm1) ⟨71870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum454 (mem359 Elkies28.K28Z024.datum454 hm2) ⟨71871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145643

namespace Row145644
local instance : Fact (Nat.Prime 909379) := ⟨Elkies28.K28Z024.datum455.prime⟩
noncomputable def split : SplitData 909379 where
  t0 := Elkies28.K28Z024.datum455.translatedRoot
  t1 := Elkies28.K28Z024.datum456.translatedRoot
  t2 := Elkies28.K28Z024.datum457.translatedRoot
  exponent := Elkies28.K28Z024.datum455.exponent
  root0 := Elkies28.K28Z024.datum455.root
  root1 := Elkies28.K28Z024.datum456.root
  root2 := Elkies28.K28Z024.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71872, by decide⟩ ⟨71873, by decide⟩ ⟨71874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145644) = [(71872, 2), (71873, 2), (71874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum455 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum456 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum457 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum455 (mem359 Elkies28.K28Z024.datum455 hm0) ⟨71872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum456 (mem359 Elkies28.K28Z024.datum456 hm1) ⟨71873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum457 (mem359 Elkies28.K28Z024.datum457 hm2) ⟨71874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145644

namespace Row145645
local instance : Fact (Nat.Prime 909383) := ⟨Elkies28.K28Z024.datum458.prime⟩
noncomputable def split : SplitData 909383 where
  t0 := Elkies28.K28Z024.datum458.translatedRoot
  t1 := Elkies28.K28Z024.datum459.translatedRoot
  t2 := Elkies28.K28Z024.datum460.translatedRoot
  exponent := Elkies28.K28Z024.datum458.exponent
  root0 := Elkies28.K28Z024.datum458.root
  root1 := Elkies28.K28Z024.datum459.root
  root2 := Elkies28.K28Z024.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71875, by decide⟩ ⟨71876, by decide⟩ ⟨71877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145645) = [(71875, 2), (71876, 2), (71877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum458 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum459 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum460 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum458 (mem359 Elkies28.K28Z024.datum458 hm0) ⟨71875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum459 (mem359 Elkies28.K28Z024.datum459 hm1) ⟨71876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum460 (mem359 Elkies28.K28Z024.datum460 hm2) ⟨71877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145645

namespace Row145646
local instance : Fact (Nat.Prime 909401) := ⟨Elkies28.K28Z024.datum461.prime⟩
noncomputable def split : SplitData 909401 where
  t0 := Elkies28.K28Z024.datum461.translatedRoot
  t1 := Elkies28.K28Z024.datum462.translatedRoot
  t2 := Elkies28.K28Z024.datum463.translatedRoot
  exponent := Elkies28.K28Z024.datum461.exponent
  root0 := Elkies28.K28Z024.datum461.root
  root1 := Elkies28.K28Z024.datum462.root
  root2 := Elkies28.K28Z024.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71878, by decide⟩ ⟨71879, by decide⟩ ⟨71880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145646) = [(71878, 2), (71879, 2), (71880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum461 (mem359 Elkies28.K28Z024.datum461 hm0) ⟨71878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum462 (mem359 Elkies28.K28Z024.datum462 hm1) ⟨71879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum463 (mem359 Elkies28.K28Z024.datum463 hm2) ⟨71880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145646

namespace Row145647
local instance : Fact (Nat.Prime 909463) := ⟨Elkies28.K28Z024.datum467.prime⟩
noncomputable def split : SplitData 909463 where
  t0 := Elkies28.K28Z024.datum467.translatedRoot
  t1 := Elkies28.K28Z024.datum468.translatedRoot
  t2 := Elkies28.K28Z024.datum469.translatedRoot
  exponent := Elkies28.K28Z024.datum467.exponent
  root0 := Elkies28.K28Z024.datum467.root
  root1 := Elkies28.K28Z024.datum468.root
  root2 := Elkies28.K28Z024.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71884, by decide⟩ ⟨71885, by decide⟩ ⟨71886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145647) = [(71884, 2), (71885, 2), (71886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ Elkies28.K28C359.rawData := by simp [Elkies28.K28C359.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z024.datum467 (mem359 Elkies28.K28Z024.datum467 hm0) ⟨71884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum468 (mem359 Elkies28.K28Z024.datum468 hm1) ⟨71885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z024.datum469 (mem359 Elkies28.K28Z024.datum469 hm2) ⟨71886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145647

def part000 : List (Fin 149155) := [rowFin 145548, rowFin 145549, rowFin 145550, rowFin 145551, rowFin 145552, rowFin 145553, rowFin 145554, rowFin 145555, rowFin 145556, rowFin 145557]

def part001 : List (Fin 149155) := [rowFin 145558, rowFin 145559, rowFin 145560, rowFin 145561, rowFin 145562, rowFin 145563, rowFin 145564, rowFin 145565, rowFin 145566, rowFin 145567]

def part002 : List (Fin 149155) := [rowFin 145568, rowFin 145569, rowFin 145570, rowFin 145571, rowFin 145572, rowFin 145573, rowFin 145574, rowFin 145575, rowFin 145576, rowFin 145577]

def part003 : List (Fin 149155) := [rowFin 145578, rowFin 145579, rowFin 145580, rowFin 145581, rowFin 145582, rowFin 145583, rowFin 145584, rowFin 145585, rowFin 145586, rowFin 145587]

def part004 : List (Fin 149155) := [rowFin 145588, rowFin 145589, rowFin 145590, rowFin 145591, rowFin 145592, rowFin 145593, rowFin 145594, rowFin 145595, rowFin 145596, rowFin 145597]

def part005 : List (Fin 149155) := [rowFin 145598, rowFin 145599, rowFin 145600, rowFin 145601, rowFin 145602, rowFin 145603, rowFin 145604, rowFin 145605, rowFin 145606, rowFin 145607]

def part006 : List (Fin 149155) := [rowFin 145608, rowFin 145609, rowFin 145610, rowFin 145611, rowFin 145612, rowFin 145613, rowFin 145614, rowFin 145615, rowFin 145616, rowFin 145617]

def part007 : List (Fin 149155) := [rowFin 145618, rowFin 145619, rowFin 145620, rowFin 145621, rowFin 145622, rowFin 145623, rowFin 145624, rowFin 145625, rowFin 145626, rowFin 145627]

def part008 : List (Fin 149155) := [rowFin 145628, rowFin 145629, rowFin 145630, rowFin 145631, rowFin 145632, rowFin 145633, rowFin 145634, rowFin 145635, rowFin 145636, rowFin 145637]

def part009 : List (Fin 149155) := [rowFin 145638, rowFin 145639, rowFin 145640, rowFin 145641, rowFin 145642, rowFin 145643, rowFin 145644, rowFin 145645, rowFin 145646, rowFin 145647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145548.done (And.intro Row145549.done (And.intro Row145550.done (And.intro Row145551.done (And.intro Row145552.done (And.intro Row145553.done (And.intro Row145554.done (And.intro Row145555.done (And.intro Row145556.done (Row145557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145558.done (And.intro Row145559.done (And.intro Row145560.done (And.intro Row145561.done (And.intro Row145562.done (And.intro Row145563.done (And.intro Row145564.done (And.intro Row145565.done (And.intro Row145566.done (Row145567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145568.done (And.intro Row145569.done (And.intro Row145570.done (And.intro Row145571.done (And.intro Row145572.done (And.intro Row145573.done (And.intro Row145574.done (And.intro Row145575.done (And.intro Row145576.done (Row145577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145578.done (And.intro Row145579.done (And.intro Row145580.done (And.intro Row145581.done (And.intro Row145582.done (And.intro Row145583.done (And.intro Row145584.done (And.intro Row145585.done (And.intro Row145586.done (Row145587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145588.done (And.intro Row145589.done (And.intro Row145590.done (And.intro Row145591.done (And.intro Row145592.done (And.intro Row145593.done (And.intro Row145594.done (And.intro Row145595.done (And.intro Row145596.done (Row145597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145598.done (And.intro Row145599.done (And.intro Row145600.done (And.intro Row145601.done (And.intro Row145602.done (And.intro Row145603.done (And.intro Row145604.done (And.intro Row145605.done (And.intro Row145606.done (Row145607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145608.done (And.intro Row145609.done (And.intro Row145610.done (And.intro Row145611.done (And.intro Row145612.done (And.intro Row145613.done (And.intro Row145614.done (And.intro Row145615.done (And.intro Row145616.done (Row145617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145618.done (And.intro Row145619.done (And.intro Row145620.done (And.intro Row145621.done (And.intro Row145622.done (And.intro Row145623.done (And.intro Row145624.done (And.intro Row145625.done (And.intro Row145626.done (Row145627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145628.done (And.intro Row145629.done (And.intro Row145630.done (And.intro Row145631.done (And.intro Row145632.done (And.intro Row145633.done (And.intro Row145634.done (And.intro Row145635.done (And.intro Row145636.done (Row145637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145638.done (And.intro Row145639.done (And.intro Row145640.done (And.intro Row145641.done (And.intro Row145642.done (And.intro Row145643.done (And.intro Row145644.done (And.intro Row145645.done (And.intro Row145646.done (Row145647.done)))))))))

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
end Elkies28.ScalarShards.G120
