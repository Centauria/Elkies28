import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z013
import roots.K28Z014

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G103
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem306 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C306.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem307 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C307.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem308 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C308.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem309 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C309.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

namespace Row143848
local instance : Fact (Nat.Prime 768193) := ⟨Elkies28.K28Z013.datum908.prime⟩
noncomputable def split : SplitData 768193 where
  t0 := Elkies28.K28Z013.datum908.translatedRoot
  t1 := Elkies28.K28Z013.datum909.translatedRoot
  t2 := Elkies28.K28Z013.datum910.translatedRoot
  exponent := Elkies28.K28Z013.datum908.exponent
  root0 := Elkies28.K28Z013.datum908.root
  root1 := Elkies28.K28Z013.datum909.root
  root2 := Elkies28.K28Z013.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61325, by decide⟩ ⟨61326, by decide⟩ ⟨61327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143848) = [(61325, 2), (61326, 2), (61327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum908 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum909 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum910 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum908 (mem306 Elkies28.K28Z013.datum908 hm0) ⟨61325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum909 (mem306 Elkies28.K28Z013.datum909 hm1) ⟨61326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum910 (mem306 Elkies28.K28Z013.datum910 hm2) ⟨61327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143848

namespace Row143849
local instance : Fact (Nat.Prime 768329) := ⟨Elkies28.K28Z013.datum918.prime⟩
noncomputable def split : SplitData 768329 where
  t0 := Elkies28.K28Z013.datum918.translatedRoot
  t1 := Elkies28.K28Z013.datum919.translatedRoot
  t2 := Elkies28.K28Z013.datum920.translatedRoot
  exponent := Elkies28.K28Z013.datum918.exponent
  root0 := Elkies28.K28Z013.datum918.root
  root1 := Elkies28.K28Z013.datum919.root
  root2 := Elkies28.K28Z013.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61335, by decide⟩ ⟨61336, by decide⟩ ⟨61337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143849) = [(61335, 2), (61336, 2), (61337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum918 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum919 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum920 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum918 (mem306 Elkies28.K28Z013.datum918 hm0) ⟨61335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum919 (mem306 Elkies28.K28Z013.datum919 hm1) ⟨61336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum920 (mem306 Elkies28.K28Z013.datum920 hm2) ⟨61337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143849

namespace Row143850
local instance : Fact (Nat.Prime 768359) := ⟨Elkies28.K28Z013.datum923.prime⟩
noncomputable def split : SplitData 768359 where
  t0 := Elkies28.K28Z013.datum923.translatedRoot
  t1 := Elkies28.K28Z013.datum924.translatedRoot
  t2 := Elkies28.K28Z013.datum925.translatedRoot
  exponent := Elkies28.K28Z013.datum923.exponent
  root0 := Elkies28.K28Z013.datum923.root
  root1 := Elkies28.K28Z013.datum924.root
  root2 := Elkies28.K28Z013.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61340, by decide⟩ ⟨61341, by decide⟩ ⟨61342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143850) = [(61340, 2), (61341, 2), (61342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum923 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum924 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum925 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum923 (mem306 Elkies28.K28Z013.datum923 hm0) ⟨61340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum924 (mem306 Elkies28.K28Z013.datum924 hm1) ⟨61341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum925 (mem306 Elkies28.K28Z013.datum925 hm2) ⟨61342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143850

namespace Row143851
local instance : Fact (Nat.Prime 768401) := ⟨Elkies28.K28Z013.datum928.prime⟩
noncomputable def split : SplitData 768401 where
  t0 := Elkies28.K28Z013.datum928.translatedRoot
  t1 := Elkies28.K28Z013.datum929.translatedRoot
  t2 := Elkies28.K28Z013.datum930.translatedRoot
  exponent := Elkies28.K28Z013.datum928.exponent
  root0 := Elkies28.K28Z013.datum928.root
  root1 := Elkies28.K28Z013.datum929.root
  root2 := Elkies28.K28Z013.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61345, by decide⟩ ⟨61346, by decide⟩ ⟨61347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143851) = [(61345, 2), (61346, 2), (61347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum928 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum929 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum930 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum928 (mem306 Elkies28.K28Z013.datum928 hm0) ⟨61345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum929 (mem306 Elkies28.K28Z013.datum929 hm1) ⟨61346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum930 (mem306 Elkies28.K28Z013.datum930 hm2) ⟨61347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143851

namespace Row143852
local instance : Fact (Nat.Prime 768431) := ⟨Elkies28.K28Z013.datum932.prime⟩
noncomputable def split : SplitData 768431 where
  t0 := Elkies28.K28Z013.datum932.translatedRoot
  t1 := Elkies28.K28Z013.datum933.translatedRoot
  t2 := Elkies28.K28Z013.datum934.translatedRoot
  exponent := Elkies28.K28Z013.datum932.exponent
  root0 := Elkies28.K28Z013.datum932.root
  root1 := Elkies28.K28Z013.datum933.root
  root2 := Elkies28.K28Z013.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61349, by decide⟩ ⟨61350, by decide⟩ ⟨61351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143852) = [(61349, 2), (61350, 2), (61351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum932 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum933 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum934 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum932 (mem306 Elkies28.K28Z013.datum932 hm0) ⟨61349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum933 (mem306 Elkies28.K28Z013.datum933 hm1) ⟨61350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum934 (mem306 Elkies28.K28Z013.datum934 hm2) ⟨61351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143852

namespace Row143853
local instance : Fact (Nat.Prime 768787) := ⟨Elkies28.K28Z013.datum946.prime⟩
noncomputable def split : SplitData 768787 where
  t0 := Elkies28.K28Z013.datum946.translatedRoot
  t1 := Elkies28.K28Z013.datum947.translatedRoot
  t2 := Elkies28.K28Z013.datum948.translatedRoot
  exponent := Elkies28.K28Z013.datum946.exponent
  root0 := Elkies28.K28Z013.datum946.root
  root1 := Elkies28.K28Z013.datum947.root
  root2 := Elkies28.K28Z013.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61363, by decide⟩ ⟨61364, by decide⟩ ⟨61365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143853) = [(61363, 2), (61364, 2), (61365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum946 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum947 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum948 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum946 (mem306 Elkies28.K28Z013.datum946 hm0) ⟨61363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum947 (mem306 Elkies28.K28Z013.datum947 hm1) ⟨61364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum948 (mem306 Elkies28.K28Z013.datum948 hm2) ⟨61365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143853

namespace Row143854
local instance : Fact (Nat.Prime 768853) := ⟨Elkies28.K28Z013.datum953.prime⟩
noncomputable def split : SplitData 768853 where
  t0 := Elkies28.K28Z013.datum953.translatedRoot
  t1 := Elkies28.K28Z013.datum954.translatedRoot
  t2 := Elkies28.K28Z013.datum955.translatedRoot
  exponent := Elkies28.K28Z013.datum953.exponent
  root0 := Elkies28.K28Z013.datum953.root
  root1 := Elkies28.K28Z013.datum954.root
  root2 := Elkies28.K28Z013.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61370, by decide⟩ ⟨61371, by decide⟩ ⟨61372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143854) = [(61370, 2), (61371, 2), (61372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum953 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum954 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum955 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum953 (mem306 Elkies28.K28Z013.datum953 hm0) ⟨61370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum954 (mem306 Elkies28.K28Z013.datum954 hm1) ⟨61371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum955 (mem306 Elkies28.K28Z013.datum955 hm2) ⟨61372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143854

namespace Row143855
local instance : Fact (Nat.Prime 768983) := ⟨Elkies28.K28Z013.datum961.prime⟩
noncomputable def split : SplitData 768983 where
  t0 := Elkies28.K28Z013.datum961.translatedRoot
  t1 := Elkies28.K28Z013.datum962.translatedRoot
  t2 := Elkies28.K28Z013.datum963.translatedRoot
  exponent := Elkies28.K28Z013.datum961.exponent
  root0 := Elkies28.K28Z013.datum961.root
  root1 := Elkies28.K28Z013.datum962.root
  root2 := Elkies28.K28Z013.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61378, by decide⟩ ⟨61379, by decide⟩ ⟨61380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143855) = [(61378, 2), (61379, 2), (61380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum961 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum962 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum963 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum961 (mem306 Elkies28.K28Z013.datum961 hm0) ⟨61378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum962 (mem306 Elkies28.K28Z013.datum962 hm1) ⟨61379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum963 (mem306 Elkies28.K28Z013.datum963 hm2) ⟨61380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143855

namespace Row143856
local instance : Fact (Nat.Prime 769003) := ⟨Elkies28.K28Z013.datum964.prime⟩
noncomputable def split : SplitData 769003 where
  t0 := Elkies28.K28Z013.datum964.translatedRoot
  t1 := Elkies28.K28Z013.datum965.translatedRoot
  t2 := Elkies28.K28Z013.datum966.translatedRoot
  exponent := Elkies28.K28Z013.datum964.exponent
  root0 := Elkies28.K28Z013.datum964.root
  root1 := Elkies28.K28Z013.datum965.root
  root2 := Elkies28.K28Z013.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61381, by decide⟩ ⟨61382, by decide⟩ ⟨61383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143856) = [(61381, 2), (61382, 2), (61383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum964 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum965 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum966 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum964 (mem306 Elkies28.K28Z013.datum964 hm0) ⟨61381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum965 (mem306 Elkies28.K28Z013.datum965 hm1) ⟨61382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum966 (mem306 Elkies28.K28Z013.datum966 hm2) ⟨61383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143856

namespace Row143857
local instance : Fact (Nat.Prime 769123) := ⟨Elkies28.K28Z013.datum975.prime⟩
noncomputable def split : SplitData 769123 where
  t0 := Elkies28.K28Z013.datum975.translatedRoot
  t1 := Elkies28.K28Z013.datum976.translatedRoot
  t2 := Elkies28.K28Z013.datum977.translatedRoot
  exponent := Elkies28.K28Z013.datum975.exponent
  root0 := Elkies28.K28Z013.datum975.root
  root1 := Elkies28.K28Z013.datum976.root
  root2 := Elkies28.K28Z013.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61392, by decide⟩ ⟨61393, by decide⟩ ⟨61394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143857) = [(61392, 2), (61393, 2), (61394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum975 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum976 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum977 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum975 (mem306 Elkies28.K28Z013.datum975 hm0) ⟨61392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum976 (mem306 Elkies28.K28Z013.datum976 hm1) ⟨61393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum977 (mem306 Elkies28.K28Z013.datum977 hm2) ⟨61394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143857

namespace Row143858
local instance : Fact (Nat.Prime 769207) := ⟨Elkies28.K28Z013.datum981.prime⟩
noncomputable def split : SplitData 769207 where
  t0 := Elkies28.K28Z013.datum981.translatedRoot
  t1 := Elkies28.K28Z013.datum982.translatedRoot
  t2 := Elkies28.K28Z013.datum983.translatedRoot
  exponent := Elkies28.K28Z013.datum981.exponent
  root0 := Elkies28.K28Z013.datum981.root
  root1 := Elkies28.K28Z013.datum982.root
  root2 := Elkies28.K28Z013.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61398, by decide⟩ ⟨61399, by decide⟩ ⟨61400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143858) = [(61398, 2), (61399, 2), (61400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum981 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum982 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum983 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum981 (mem306 Elkies28.K28Z013.datum981 hm0) ⟨61398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum982 (mem306 Elkies28.K28Z013.datum982 hm1) ⟨61399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum983 (mem307 Elkies28.K28Z013.datum983 hm2) ⟨61400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143858

namespace Row143859
local instance : Fact (Nat.Prime 769259) := ⟨Elkies28.K28Z013.datum986.prime⟩
noncomputable def split : SplitData 769259 where
  t0 := Elkies28.K28Z013.datum986.translatedRoot
  t1 := Elkies28.K28Z013.datum987.translatedRoot
  t2 := Elkies28.K28Z013.datum988.translatedRoot
  exponent := Elkies28.K28Z013.datum986.exponent
  root0 := Elkies28.K28Z013.datum986.root
  root1 := Elkies28.K28Z013.datum987.root
  root2 := Elkies28.K28Z013.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61403, by decide⟩ ⟨61404, by decide⟩ ⟨61405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143859) = [(61403, 2), (61404, 2), (61405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum986 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum987 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum988 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum986 (mem307 Elkies28.K28Z013.datum986 hm0) ⟨61403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum987 (mem307 Elkies28.K28Z013.datum987 hm1) ⟨61404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum988 (mem307 Elkies28.K28Z013.datum988 hm2) ⟨61405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143859

namespace Row143860
local instance : Fact (Nat.Prime 769297) := ⟨Elkies28.K28Z013.datum990.prime⟩
noncomputable def split : SplitData 769297 where
  t0 := Elkies28.K28Z013.datum990.translatedRoot
  t1 := Elkies28.K28Z013.datum991.translatedRoot
  t2 := Elkies28.K28Z013.datum992.translatedRoot
  exponent := Elkies28.K28Z013.datum990.exponent
  root0 := Elkies28.K28Z013.datum990.root
  root1 := Elkies28.K28Z013.datum991.root
  root2 := Elkies28.K28Z013.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61407, by decide⟩ ⟨61408, by decide⟩ ⟨61409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143860) = [(61407, 2), (61408, 2), (61409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum990 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum991 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum992 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum990 (mem307 Elkies28.K28Z013.datum990 hm0) ⟨61407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum991 (mem307 Elkies28.K28Z013.datum991 hm1) ⟨61408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum992 (mem307 Elkies28.K28Z013.datum992 hm2) ⟨61409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143860

namespace Row143861
local instance : Fact (Nat.Prime 769309) := ⟨Elkies28.K28Z013.datum993.prime⟩
noncomputable def split : SplitData 769309 where
  t0 := Elkies28.K28Z013.datum993.translatedRoot
  t1 := Elkies28.K28Z013.datum994.translatedRoot
  t2 := Elkies28.K28Z013.datum995.translatedRoot
  exponent := Elkies28.K28Z013.datum993.exponent
  root0 := Elkies28.K28Z013.datum993.root
  root1 := Elkies28.K28Z013.datum994.root
  root2 := Elkies28.K28Z013.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61410, by decide⟩ ⟨61411, by decide⟩ ⟨61412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143861) = [(61410, 2), (61411, 2), (61412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum993 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum994 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum995 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum993 (mem307 Elkies28.K28Z013.datum993 hm0) ⟨61410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum994 (mem307 Elkies28.K28Z013.datum994 hm1) ⟨61411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum995 (mem307 Elkies28.K28Z013.datum995 hm2) ⟨61412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143861

namespace Row143862
local instance : Fact (Nat.Prime 769357) := ⟨Elkies28.K28Z013.datum997.prime⟩
noncomputable def split : SplitData 769357 where
  t0 := Elkies28.K28Z013.datum997.translatedRoot
  t1 := Elkies28.K28Z013.datum998.translatedRoot
  t2 := Elkies28.K28Z013.datum999.translatedRoot
  exponent := Elkies28.K28Z013.datum997.exponent
  root0 := Elkies28.K28Z013.datum997.root
  root1 := Elkies28.K28Z013.datum998.root
  root2 := Elkies28.K28Z013.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61414, by decide⟩ ⟨61415, by decide⟩ ⟨61416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143862) = [(61414, 2), (61415, 2), (61416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum997 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum998 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum999 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum997 (mem307 Elkies28.K28Z013.datum997 hm0) ⟨61414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum998 (mem307 Elkies28.K28Z013.datum998 hm1) ⟨61415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum999 (mem307 Elkies28.K28Z013.datum999 hm2) ⟨61416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143862

namespace Row143863
local instance : Fact (Nat.Prime 769429) := ⟨Elkies28.K28Z014.datum002.prime⟩
noncomputable def split : SplitData 769429 where
  t0 := Elkies28.K28Z014.datum002.translatedRoot
  t1 := Elkies28.K28Z014.datum003.translatedRoot
  t2 := Elkies28.K28Z014.datum004.translatedRoot
  exponent := Elkies28.K28Z014.datum002.exponent
  root0 := Elkies28.K28Z014.datum002.root
  root1 := Elkies28.K28Z014.datum003.root
  root2 := Elkies28.K28Z014.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61419, by decide⟩ ⟨61420, by decide⟩ ⟨61421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143863) = [(61419, 2), (61420, 2), (61421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum002 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum003 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum004 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum002 (mem307 Elkies28.K28Z014.datum002 hm0) ⟨61419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum003 (mem307 Elkies28.K28Z014.datum003 hm1) ⟨61420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum004 (mem307 Elkies28.K28Z014.datum004 hm2) ⟨61421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143863

namespace Row143864
local instance : Fact (Nat.Prime 769463) := ⟨Elkies28.K28Z014.datum007.prime⟩
noncomputable def split : SplitData 769463 where
  t0 := Elkies28.K28Z014.datum007.translatedRoot
  t1 := Elkies28.K28Z014.datum008.translatedRoot
  t2 := Elkies28.K28Z014.datum009.translatedRoot
  exponent := Elkies28.K28Z014.datum007.exponent
  root0 := Elkies28.K28Z014.datum007.root
  root1 := Elkies28.K28Z014.datum008.root
  root2 := Elkies28.K28Z014.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61424, by decide⟩ ⟨61425, by decide⟩ ⟨61426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143864) = [(61424, 2), (61425, 2), (61426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum007 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum008 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum009 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum007 (mem307 Elkies28.K28Z014.datum007 hm0) ⟨61424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum008 (mem307 Elkies28.K28Z014.datum008 hm1) ⟨61425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum009 (mem307 Elkies28.K28Z014.datum009 hm2) ⟨61426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143864

namespace Row143865
local instance : Fact (Nat.Prime 769469) := ⟨Elkies28.K28Z014.datum010.prime⟩
noncomputable def split : SplitData 769469 where
  t0 := Elkies28.K28Z014.datum010.translatedRoot
  t1 := Elkies28.K28Z014.datum011.translatedRoot
  t2 := Elkies28.K28Z014.datum012.translatedRoot
  exponent := Elkies28.K28Z014.datum010.exponent
  root0 := Elkies28.K28Z014.datum010.root
  root1 := Elkies28.K28Z014.datum011.root
  root2 := Elkies28.K28Z014.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61427, by decide⟩ ⟨61428, by decide⟩ ⟨61429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143865) = [(61427, 2), (61428, 2), (61429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum010 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum011 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum012 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum010 (mem307 Elkies28.K28Z014.datum010 hm0) ⟨61427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum011 (mem307 Elkies28.K28Z014.datum011 hm1) ⟨61428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum012 (mem307 Elkies28.K28Z014.datum012 hm2) ⟨61429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143865

namespace Row143866
local instance : Fact (Nat.Prime 769589) := ⟨Elkies28.K28Z014.datum018.prime⟩
noncomputable def split : SplitData 769589 where
  t0 := Elkies28.K28Z014.datum018.translatedRoot
  t1 := Elkies28.K28Z014.datum019.translatedRoot
  t2 := Elkies28.K28Z014.datum020.translatedRoot
  exponent := Elkies28.K28Z014.datum018.exponent
  root0 := Elkies28.K28Z014.datum018.root
  root1 := Elkies28.K28Z014.datum019.root
  root2 := Elkies28.K28Z014.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61435, by decide⟩ ⟨61436, by decide⟩ ⟨61437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143866) = [(61435, 2), (61436, 2), (61437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum018 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum019 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum020 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum018 (mem307 Elkies28.K28Z014.datum018 hm0) ⟨61435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum019 (mem307 Elkies28.K28Z014.datum019 hm1) ⟨61436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum020 (mem307 Elkies28.K28Z014.datum020 hm2) ⟨61437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143866

namespace Row143867
local instance : Fact (Nat.Prime 769597) := ⟨Elkies28.K28Z014.datum022.prime⟩
noncomputable def split : SplitData 769597 where
  t0 := Elkies28.K28Z014.datum022.translatedRoot
  t1 := Elkies28.K28Z014.datum023.translatedRoot
  t2 := Elkies28.K28Z014.datum024.translatedRoot
  exponent := Elkies28.K28Z014.datum022.exponent
  root0 := Elkies28.K28Z014.datum022.root
  root1 := Elkies28.K28Z014.datum023.root
  root2 := Elkies28.K28Z014.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61439, by decide⟩ ⟨61440, by decide⟩ ⟨61441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143867) = [(61439, 2), (61440, 2), (61441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum022 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum023 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum024 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum022 (mem307 Elkies28.K28Z014.datum022 hm0) ⟨61439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum023 (mem307 Elkies28.K28Z014.datum023 hm1) ⟨61440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum024 (mem307 Elkies28.K28Z014.datum024 hm2) ⟨61441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143867

namespace Row143868
local instance : Fact (Nat.Prime 769627) := ⟨Elkies28.K28Z014.datum026.prime⟩
noncomputable def split : SplitData 769627 where
  t0 := Elkies28.K28Z014.datum026.translatedRoot
  t1 := Elkies28.K28Z014.datum027.translatedRoot
  t2 := Elkies28.K28Z014.datum028.translatedRoot
  exponent := Elkies28.K28Z014.datum026.exponent
  root0 := Elkies28.K28Z014.datum026.root
  root1 := Elkies28.K28Z014.datum027.root
  root2 := Elkies28.K28Z014.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61443, by decide⟩ ⟨61444, by decide⟩ ⟨61445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143868) = [(61443, 2), (61444, 2), (61445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum026 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum027 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum028 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum026 (mem307 Elkies28.K28Z014.datum026 hm0) ⟨61443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum027 (mem307 Elkies28.K28Z014.datum027 hm1) ⟨61444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum028 (mem307 Elkies28.K28Z014.datum028 hm2) ⟨61445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143868

namespace Row143869
local instance : Fact (Nat.Prime 769673) := ⟨Elkies28.K28Z014.datum031.prime⟩
noncomputable def split : SplitData 769673 where
  t0 := Elkies28.K28Z014.datum031.translatedRoot
  t1 := Elkies28.K28Z014.datum032.translatedRoot
  t2 := Elkies28.K28Z014.datum033.translatedRoot
  exponent := Elkies28.K28Z014.datum031.exponent
  root0 := Elkies28.K28Z014.datum031.root
  root1 := Elkies28.K28Z014.datum032.root
  root2 := Elkies28.K28Z014.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61448, by decide⟩ ⟨61449, by decide⟩ ⟨61450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143869) = [(61448, 2), (61449, 2), (61450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum031 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum032 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum033 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum031 (mem307 Elkies28.K28Z014.datum031 hm0) ⟨61448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum032 (mem307 Elkies28.K28Z014.datum032 hm1) ⟨61449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum033 (mem307 Elkies28.K28Z014.datum033 hm2) ⟨61450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143869

namespace Row143870
local instance : Fact (Nat.Prime 769729) := ⟨Elkies28.K28Z014.datum035.prime⟩
noncomputable def split : SplitData 769729 where
  t0 := Elkies28.K28Z014.datum035.translatedRoot
  t1 := Elkies28.K28Z014.datum036.translatedRoot
  t2 := Elkies28.K28Z014.datum037.translatedRoot
  exponent := Elkies28.K28Z014.datum035.exponent
  root0 := Elkies28.K28Z014.datum035.root
  root1 := Elkies28.K28Z014.datum036.root
  root2 := Elkies28.K28Z014.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61452, by decide⟩ ⟨61453, by decide⟩ ⟨61454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143870) = [(61452, 2), (61453, 2), (61454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum035 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum036 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum037 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum035 (mem307 Elkies28.K28Z014.datum035 hm0) ⟨61452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum036 (mem307 Elkies28.K28Z014.datum036 hm1) ⟨61453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum037 (mem307 Elkies28.K28Z014.datum037 hm2) ⟨61454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143870

namespace Row143871
local instance : Fact (Nat.Prime 769837) := ⟨Elkies28.K28Z014.datum043.prime⟩
noncomputable def split : SplitData 769837 where
  t0 := Elkies28.K28Z014.datum043.translatedRoot
  t1 := Elkies28.K28Z014.datum044.translatedRoot
  t2 := Elkies28.K28Z014.datum045.translatedRoot
  exponent := Elkies28.K28Z014.datum043.exponent
  root0 := Elkies28.K28Z014.datum043.root
  root1 := Elkies28.K28Z014.datum044.root
  root2 := Elkies28.K28Z014.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61460, by decide⟩ ⟨61461, by decide⟩ ⟨61462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143871) = [(61460, 2), (61461, 2), (61462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum043 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum044 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum045 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum043 (mem307 Elkies28.K28Z014.datum043 hm0) ⟨61460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum044 (mem307 Elkies28.K28Z014.datum044 hm1) ⟨61461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum045 (mem307 Elkies28.K28Z014.datum045 hm2) ⟨61462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143871

namespace Row143872
local instance : Fact (Nat.Prime 769871) := ⟨Elkies28.K28Z014.datum046.prime⟩
noncomputable def split : SplitData 769871 where
  t0 := Elkies28.K28Z014.datum046.translatedRoot
  t1 := Elkies28.K28Z014.datum047.translatedRoot
  t2 := Elkies28.K28Z014.datum048.translatedRoot
  exponent := Elkies28.K28Z014.datum046.exponent
  root0 := Elkies28.K28Z014.datum046.root
  root1 := Elkies28.K28Z014.datum047.root
  root2 := Elkies28.K28Z014.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61463, by decide⟩ ⟨61464, by decide⟩ ⟨61465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143872) = [(61463, 2), (61464, 2), (61465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum046 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum047 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum048 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum046 (mem307 Elkies28.K28Z014.datum046 hm0) ⟨61463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum047 (mem307 Elkies28.K28Z014.datum047 hm1) ⟨61464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum048 (mem307 Elkies28.K28Z014.datum048 hm2) ⟨61465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143872

namespace Row143873
local instance : Fact (Nat.Prime 769997) := ⟨Elkies28.K28Z014.datum055.prime⟩
noncomputable def split : SplitData 769997 where
  t0 := Elkies28.K28Z014.datum055.translatedRoot
  t1 := Elkies28.K28Z014.datum056.translatedRoot
  t2 := Elkies28.K28Z014.datum057.translatedRoot
  exponent := Elkies28.K28Z014.datum055.exponent
  root0 := Elkies28.K28Z014.datum055.root
  root1 := Elkies28.K28Z014.datum056.root
  root2 := Elkies28.K28Z014.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61472, by decide⟩ ⟨61473, by decide⟩ ⟨61474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143873) = [(61472, 2), (61473, 2), (61474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum055 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum056 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum057 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum055 (mem307 Elkies28.K28Z014.datum055 hm0) ⟨61472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum056 (mem307 Elkies28.K28Z014.datum056 hm1) ⟨61473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum057 (mem307 Elkies28.K28Z014.datum057 hm2) ⟨61474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143873

namespace Row143874
local instance : Fact (Nat.Prime 770027) := ⟨Elkies28.K28Z014.datum059.prime⟩
noncomputable def split : SplitData 770027 where
  t0 := Elkies28.K28Z014.datum059.translatedRoot
  t1 := Elkies28.K28Z014.datum060.translatedRoot
  t2 := Elkies28.K28Z014.datum061.translatedRoot
  exponent := Elkies28.K28Z014.datum059.exponent
  root0 := Elkies28.K28Z014.datum059.root
  root1 := Elkies28.K28Z014.datum060.root
  root2 := Elkies28.K28Z014.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61476, by decide⟩ ⟨61477, by decide⟩ ⟨61478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143874) = [(61476, 2), (61477, 2), (61478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum059 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum060 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum061 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum059 (mem307 Elkies28.K28Z014.datum059 hm0) ⟨61476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum060 (mem307 Elkies28.K28Z014.datum060 hm1) ⟨61477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum061 (mem307 Elkies28.K28Z014.datum061 hm2) ⟨61478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143874

namespace Row143875
local instance : Fact (Nat.Prime 770111) := ⟨Elkies28.K28Z014.datum067.prime⟩
noncomputable def split : SplitData 770111 where
  t0 := Elkies28.K28Z014.datum067.translatedRoot
  t1 := Elkies28.K28Z014.datum068.translatedRoot
  t2 := Elkies28.K28Z014.datum069.translatedRoot
  exponent := Elkies28.K28Z014.datum067.exponent
  root0 := Elkies28.K28Z014.datum067.root
  root1 := Elkies28.K28Z014.datum068.root
  root2 := Elkies28.K28Z014.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61484, by decide⟩ ⟨61485, by decide⟩ ⟨61486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143875) = [(61484, 2), (61485, 2), (61486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum067 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum068 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum069 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum067 (mem307 Elkies28.K28Z014.datum067 hm0) ⟨61484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum068 (mem307 Elkies28.K28Z014.datum068 hm1) ⟨61485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum069 (mem307 Elkies28.K28Z014.datum069 hm2) ⟨61486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143875

namespace Row143876
local instance : Fact (Nat.Prime 770177) := ⟨Elkies28.K28Z014.datum074.prime⟩
noncomputable def split : SplitData 770177 where
  t0 := Elkies28.K28Z014.datum074.translatedRoot
  t1 := Elkies28.K28Z014.datum075.translatedRoot
  t2 := Elkies28.K28Z014.datum076.translatedRoot
  exponent := Elkies28.K28Z014.datum074.exponent
  root0 := Elkies28.K28Z014.datum074.root
  root1 := Elkies28.K28Z014.datum075.root
  root2 := Elkies28.K28Z014.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61491, by decide⟩ ⟨61492, by decide⟩ ⟨61493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143876) = [(61491, 2), (61492, 2), (61493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum074 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum075 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum076 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum074 (mem307 Elkies28.K28Z014.datum074 hm0) ⟨61491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum075 (mem307 Elkies28.K28Z014.datum075 hm1) ⟨61492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum076 (mem307 Elkies28.K28Z014.datum076 hm2) ⟨61493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143876

namespace Row143877
local instance : Fact (Nat.Prime 770191) := ⟨Elkies28.K28Z014.datum079.prime⟩
noncomputable def split : SplitData 770191 where
  t0 := Elkies28.K28Z014.datum079.translatedRoot
  t1 := Elkies28.K28Z014.datum080.translatedRoot
  t2 := Elkies28.K28Z014.datum081.translatedRoot
  exponent := Elkies28.K28Z014.datum079.exponent
  root0 := Elkies28.K28Z014.datum079.root
  root1 := Elkies28.K28Z014.datum080.root
  root2 := Elkies28.K28Z014.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61496, by decide⟩ ⟨61497, by decide⟩ ⟨61498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143877) = [(61496, 2), (61497, 2), (61498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum079 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum080 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum081 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum079 (mem307 Elkies28.K28Z014.datum079 hm0) ⟨61496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum080 (mem307 Elkies28.K28Z014.datum080 hm1) ⟨61497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum081 (mem307 Elkies28.K28Z014.datum081 hm2) ⟨61498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143877

namespace Row143878
local instance : Fact (Nat.Prime 770239) := ⟨Elkies28.K28Z014.datum084.prime⟩
noncomputable def split : SplitData 770239 where
  t0 := Elkies28.K28Z014.datum084.translatedRoot
  t1 := Elkies28.K28Z014.datum085.translatedRoot
  t2 := Elkies28.K28Z014.datum086.translatedRoot
  exponent := Elkies28.K28Z014.datum084.exponent
  root0 := Elkies28.K28Z014.datum084.root
  root1 := Elkies28.K28Z014.datum085.root
  root2 := Elkies28.K28Z014.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61501, by decide⟩ ⟨61502, by decide⟩ ⟨61503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143878) = [(61501, 2), (61502, 2), (61503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum084 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum085 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum086 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum084 (mem307 Elkies28.K28Z014.datum084 hm0) ⟨61501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum085 (mem307 Elkies28.K28Z014.datum085 hm1) ⟨61502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum086 (mem307 Elkies28.K28Z014.datum086 hm2) ⟨61503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143878

namespace Row143879
local instance : Fact (Nat.Prime 770291) := ⟨Elkies28.K28Z014.datum088.prime⟩
noncomputable def split : SplitData 770291 where
  t0 := Elkies28.K28Z014.datum088.translatedRoot
  t1 := Elkies28.K28Z014.datum089.translatedRoot
  t2 := Elkies28.K28Z014.datum090.translatedRoot
  exponent := Elkies28.K28Z014.datum088.exponent
  root0 := Elkies28.K28Z014.datum088.root
  root1 := Elkies28.K28Z014.datum089.root
  root2 := Elkies28.K28Z014.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61505, by decide⟩ ⟨61506, by decide⟩ ⟨61507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143879) = [(61505, 2), (61506, 2), (61507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum088 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum089 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum088 (mem307 Elkies28.K28Z014.datum088 hm0) ⟨61505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum089 (mem307 Elkies28.K28Z014.datum089 hm1) ⟨61506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum090 (mem307 Elkies28.K28Z014.datum090 hm2) ⟨61507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143879

namespace Row143880
local instance : Fact (Nat.Prime 770359) := ⟨Elkies28.K28Z014.datum093.prime⟩
noncomputable def split : SplitData 770359 where
  t0 := Elkies28.K28Z014.datum093.translatedRoot
  t1 := Elkies28.K28Z014.datum094.translatedRoot
  t2 := Elkies28.K28Z014.datum095.translatedRoot
  exponent := Elkies28.K28Z014.datum093.exponent
  root0 := Elkies28.K28Z014.datum093.root
  root1 := Elkies28.K28Z014.datum094.root
  root2 := Elkies28.K28Z014.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61510, by decide⟩ ⟨61511, by decide⟩ ⟨61512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143880) = [(61510, 2), (61511, 2), (61512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum093 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum094 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum095 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum093 (mem307 Elkies28.K28Z014.datum093 hm0) ⟨61510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum094 (mem307 Elkies28.K28Z014.datum094 hm1) ⟨61511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum095 (mem307 Elkies28.K28Z014.datum095 hm2) ⟨61512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143880

namespace Row143881
local instance : Fact (Nat.Prime 770387) := ⟨Elkies28.K28Z014.datum096.prime⟩
noncomputable def split : SplitData 770387 where
  t0 := Elkies28.K28Z014.datum096.translatedRoot
  t1 := Elkies28.K28Z014.datum097.translatedRoot
  t2 := Elkies28.K28Z014.datum098.translatedRoot
  exponent := Elkies28.K28Z014.datum096.exponent
  root0 := Elkies28.K28Z014.datum096.root
  root1 := Elkies28.K28Z014.datum097.root
  root2 := Elkies28.K28Z014.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61513, by decide⟩ ⟨61514, by decide⟩ ⟨61515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143881) = [(61513, 2), (61514, 2), (61515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum096 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum097 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum098 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum096 (mem307 Elkies28.K28Z014.datum096 hm0) ⟨61513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum097 (mem307 Elkies28.K28Z014.datum097 hm1) ⟨61514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum098 (mem307 Elkies28.K28Z014.datum098 hm2) ⟨61515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143881

namespace Row143882
local instance : Fact (Nat.Prime 770447) := ⟨Elkies28.K28Z014.datum102.prime⟩
noncomputable def split : SplitData 770447 where
  t0 := Elkies28.K28Z014.datum102.translatedRoot
  t1 := Elkies28.K28Z014.datum103.translatedRoot
  t2 := Elkies28.K28Z014.datum104.translatedRoot
  exponent := Elkies28.K28Z014.datum102.exponent
  root0 := Elkies28.K28Z014.datum102.root
  root1 := Elkies28.K28Z014.datum103.root
  root2 := Elkies28.K28Z014.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61519, by decide⟩ ⟨61520, by decide⟩ ⟨61521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143882) = [(61519, 2), (61520, 2), (61521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum102 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum103 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum104 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum102 (mem307 Elkies28.K28Z014.datum102 hm0) ⟨61519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum103 (mem307 Elkies28.K28Z014.datum103 hm1) ⟨61520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum104 (mem307 Elkies28.K28Z014.datum104 hm2) ⟨61521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143882

namespace Row143883
local instance : Fact (Nat.Prime 770503) := ⟨Elkies28.K28Z014.datum107.prime⟩
noncomputable def split : SplitData 770503 where
  t0 := Elkies28.K28Z014.datum107.translatedRoot
  t1 := Elkies28.K28Z014.datum108.translatedRoot
  t2 := Elkies28.K28Z014.datum109.translatedRoot
  exponent := Elkies28.K28Z014.datum107.exponent
  root0 := Elkies28.K28Z014.datum107.root
  root1 := Elkies28.K28Z014.datum108.root
  root2 := Elkies28.K28Z014.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61524, by decide⟩ ⟨61525, by decide⟩ ⟨61526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143883) = [(61524, 2), (61525, 2), (61526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum107 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum108 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum109 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum107 (mem307 Elkies28.K28Z014.datum107 hm0) ⟨61524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum108 (mem307 Elkies28.K28Z014.datum108 hm1) ⟨61525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum109 (mem307 Elkies28.K28Z014.datum109 hm2) ⟨61526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143883

namespace Row143884
local instance : Fact (Nat.Prime 770557) := ⟨Elkies28.K28Z014.datum112.prime⟩
noncomputable def split : SplitData 770557 where
  t0 := Elkies28.K28Z014.datum112.translatedRoot
  t1 := Elkies28.K28Z014.datum113.translatedRoot
  t2 := Elkies28.K28Z014.datum114.translatedRoot
  exponent := Elkies28.K28Z014.datum112.exponent
  root0 := Elkies28.K28Z014.datum112.root
  root1 := Elkies28.K28Z014.datum113.root
  root2 := Elkies28.K28Z014.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61529, by decide⟩ ⟨61530, by decide⟩ ⟨61531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143884) = [(61529, 2), (61530, 2), (61531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum112 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum113 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum114 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum112 (mem307 Elkies28.K28Z014.datum112 hm0) ⟨61529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum113 (mem307 Elkies28.K28Z014.datum113 hm1) ⟨61530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum114 (mem307 Elkies28.K28Z014.datum114 hm2) ⟨61531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143884

namespace Row143885
local instance : Fact (Nat.Prime 770579) := ⟨Elkies28.K28Z014.datum115.prime⟩
noncomputable def split : SplitData 770579 where
  t0 := Elkies28.K28Z014.datum115.translatedRoot
  t1 := Elkies28.K28Z014.datum116.translatedRoot
  t2 := Elkies28.K28Z014.datum117.translatedRoot
  exponent := Elkies28.K28Z014.datum115.exponent
  root0 := Elkies28.K28Z014.datum115.root
  root1 := Elkies28.K28Z014.datum116.root
  root2 := Elkies28.K28Z014.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61532, by decide⟩ ⟨61533, by decide⟩ ⟨61534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143885) = [(61532, 2), (61533, 2), (61534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum115 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum116 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum117 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum115 (mem307 Elkies28.K28Z014.datum115 hm0) ⟨61532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum116 (mem307 Elkies28.K28Z014.datum116 hm1) ⟨61533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum117 (mem307 Elkies28.K28Z014.datum117 hm2) ⟨61534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143885

namespace Row143886
local instance : Fact (Nat.Prime 770591) := ⟨Elkies28.K28Z014.datum119.prime⟩
noncomputable def split : SplitData 770591 where
  t0 := Elkies28.K28Z014.datum119.translatedRoot
  t1 := Elkies28.K28Z014.datum120.translatedRoot
  t2 := Elkies28.K28Z014.datum121.translatedRoot
  exponent := Elkies28.K28Z014.datum119.exponent
  root0 := Elkies28.K28Z014.datum119.root
  root1 := Elkies28.K28Z014.datum120.root
  root2 := Elkies28.K28Z014.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61536, by decide⟩ ⟨61537, by decide⟩ ⟨61538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143886) = [(61536, 2), (61537, 2), (61538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum119 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum120 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum121 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum119 (mem307 Elkies28.K28Z014.datum119 hm0) ⟨61536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum120 (mem307 Elkies28.K28Z014.datum120 hm1) ⟨61537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum121 (mem307 Elkies28.K28Z014.datum121 hm2) ⟨61538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143886

namespace Row143887
local instance : Fact (Nat.Prime 770867) := ⟨Elkies28.K28Z014.datum134.prime⟩
noncomputable def split : SplitData 770867 where
  t0 := Elkies28.K28Z014.datum134.translatedRoot
  t1 := Elkies28.K28Z014.datum135.translatedRoot
  t2 := Elkies28.K28Z014.datum136.translatedRoot
  exponent := Elkies28.K28Z014.datum134.exponent
  root0 := Elkies28.K28Z014.datum134.root
  root1 := Elkies28.K28Z014.datum135.root
  root2 := Elkies28.K28Z014.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61551, by decide⟩ ⟨61552, by decide⟩ ⟨61553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143887) = [(61551, 2), (61552, 2), (61553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum134 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum135 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum136 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum134 (mem307 Elkies28.K28Z014.datum134 hm0) ⟨61551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum135 (mem307 Elkies28.K28Z014.datum135 hm1) ⟨61552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum136 (mem307 Elkies28.K28Z014.datum136 hm2) ⟨61553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143887

namespace Row143888
local instance : Fact (Nat.Prime 771233) := ⟨Elkies28.K28Z014.datum154.prime⟩
noncomputable def split : SplitData 771233 where
  t0 := Elkies28.K28Z014.datum154.translatedRoot
  t1 := Elkies28.K28Z014.datum155.translatedRoot
  t2 := Elkies28.K28Z014.datum156.translatedRoot
  exponent := Elkies28.K28Z014.datum154.exponent
  root0 := Elkies28.K28Z014.datum154.root
  root1 := Elkies28.K28Z014.datum155.root
  root2 := Elkies28.K28Z014.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61571, by decide⟩ ⟨61572, by decide⟩ ⟨61573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143888) = [(61571, 2), (61572, 2), (61573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum154 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum155 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum156 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum154 (mem307 Elkies28.K28Z014.datum154 hm0) ⟨61571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum155 (mem307 Elkies28.K28Z014.datum155 hm1) ⟨61572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum156 (mem307 Elkies28.K28Z014.datum156 hm2) ⟨61573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143888

namespace Row143889
local instance : Fact (Nat.Prime 771269) := ⟨Elkies28.K28Z014.datum157.prime⟩
noncomputable def split : SplitData 771269 where
  t0 := Elkies28.K28Z014.datum157.translatedRoot
  t1 := Elkies28.K28Z014.datum158.translatedRoot
  t2 := Elkies28.K28Z014.datum159.translatedRoot
  exponent := Elkies28.K28Z014.datum157.exponent
  root0 := Elkies28.K28Z014.datum157.root
  root1 := Elkies28.K28Z014.datum158.root
  root2 := Elkies28.K28Z014.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61574, by decide⟩ ⟨61575, by decide⟩ ⟨61576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143889) = [(61574, 2), (61575, 2), (61576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum157 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum158 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum159 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum157 (mem307 Elkies28.K28Z014.datum157 hm0) ⟨61574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum158 (mem307 Elkies28.K28Z014.datum158 hm1) ⟨61575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum159 (mem307 Elkies28.K28Z014.datum159 hm2) ⟨61576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143889

namespace Row143890
local instance : Fact (Nat.Prime 771289) := ⟨Elkies28.K28Z014.datum160.prime⟩
noncomputable def split : SplitData 771289 where
  t0 := Elkies28.K28Z014.datum160.translatedRoot
  t1 := Elkies28.K28Z014.datum161.translatedRoot
  t2 := Elkies28.K28Z014.datum162.translatedRoot
  exponent := Elkies28.K28Z014.datum160.exponent
  root0 := Elkies28.K28Z014.datum160.root
  root1 := Elkies28.K28Z014.datum161.root
  root2 := Elkies28.K28Z014.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61577, by decide⟩ ⟨61578, by decide⟩ ⟨61579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143890) = [(61577, 2), (61578, 2), (61579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum160 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum161 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum162 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum160 (mem307 Elkies28.K28Z014.datum160 hm0) ⟨61577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum161 (mem307 Elkies28.K28Z014.datum161 hm1) ⟨61578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum162 (mem307 Elkies28.K28Z014.datum162 hm2) ⟨61579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143890

namespace Row143891
local instance : Fact (Nat.Prime 771431) := ⟨Elkies28.K28Z014.datum167.prime⟩
noncomputable def split : SplitData 771431 where
  t0 := Elkies28.K28Z014.datum167.translatedRoot
  t1 := Elkies28.K28Z014.datum168.translatedRoot
  t2 := Elkies28.K28Z014.datum169.translatedRoot
  exponent := Elkies28.K28Z014.datum167.exponent
  root0 := Elkies28.K28Z014.datum167.root
  root1 := Elkies28.K28Z014.datum168.root
  root2 := Elkies28.K28Z014.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61584, by decide⟩ ⟨61585, by decide⟩ ⟨61586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143891) = [(61584, 2), (61585, 2), (61586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum167 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum168 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum169 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum167 (mem307 Elkies28.K28Z014.datum167 hm0) ⟨61584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum168 (mem307 Elkies28.K28Z014.datum168 hm1) ⟨61585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum169 (mem307 Elkies28.K28Z014.datum169 hm2) ⟨61586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143891

namespace Row143892
local instance : Fact (Nat.Prime 771481) := ⟨Elkies28.K28Z014.datum172.prime⟩
noncomputable def split : SplitData 771481 where
  t0 := Elkies28.K28Z014.datum172.translatedRoot
  t1 := Elkies28.K28Z014.datum173.translatedRoot
  t2 := Elkies28.K28Z014.datum174.translatedRoot
  exponent := Elkies28.K28Z014.datum172.exponent
  root0 := Elkies28.K28Z014.datum172.root
  root1 := Elkies28.K28Z014.datum173.root
  root2 := Elkies28.K28Z014.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61589, by decide⟩ ⟨61590, by decide⟩ ⟨61591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143892) = [(61589, 2), (61590, 2), (61591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum172 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum173 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum174 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum172 (mem307 Elkies28.K28Z014.datum172 hm0) ⟨61589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum173 (mem307 Elkies28.K28Z014.datum173 hm1) ⟨61590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum174 (mem307 Elkies28.K28Z014.datum174 hm2) ⟨61591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143892

namespace Row143893
local instance : Fact (Nat.Prime 771527) := ⟨Elkies28.K28Z014.datum176.prime⟩
noncomputable def split : SplitData 771527 where
  t0 := Elkies28.K28Z014.datum176.translatedRoot
  t1 := Elkies28.K28Z014.datum177.translatedRoot
  t2 := Elkies28.K28Z014.datum178.translatedRoot
  exponent := Elkies28.K28Z014.datum176.exponent
  root0 := Elkies28.K28Z014.datum176.root
  root1 := Elkies28.K28Z014.datum177.root
  root2 := Elkies28.K28Z014.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61593, by decide⟩ ⟨61594, by decide⟩ ⟨61595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143893) = [(61593, 2), (61594, 2), (61595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum176 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum177 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum178 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum176 (mem307 Elkies28.K28Z014.datum176 hm0) ⟨61593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum177 (mem307 Elkies28.K28Z014.datum177 hm1) ⟨61594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum178 (mem307 Elkies28.K28Z014.datum178 hm2) ⟨61595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143893

namespace Row143894
local instance : Fact (Nat.Prime 771619) := ⟨Elkies28.K28Z014.datum182.prime⟩
noncomputable def split : SplitData 771619 where
  t0 := Elkies28.K28Z014.datum182.translatedRoot
  t1 := Elkies28.K28Z014.datum183.translatedRoot
  t2 := Elkies28.K28Z014.datum184.translatedRoot
  exponent := Elkies28.K28Z014.datum182.exponent
  root0 := Elkies28.K28Z014.datum182.root
  root1 := Elkies28.K28Z014.datum183.root
  root2 := Elkies28.K28Z014.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61599, by decide⟩ ⟨61600, by decide⟩ ⟨61601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143894) = [(61599, 2), (61600, 2), (61601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum182 ∈ Elkies28.K28C307.rawData := by simp [Elkies28.K28C307.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum183 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum184 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum182 (mem307 Elkies28.K28Z014.datum182 hm0) ⟨61599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum183 (mem308 Elkies28.K28Z014.datum183 hm1) ⟨61600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum184 (mem308 Elkies28.K28Z014.datum184 hm2) ⟨61601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143894

namespace Row143895
local instance : Fact (Nat.Prime 771637) := ⟨Elkies28.K28Z014.datum187.prime⟩
noncomputable def split : SplitData 771637 where
  t0 := Elkies28.K28Z014.datum187.translatedRoot
  t1 := Elkies28.K28Z014.datum188.translatedRoot
  t2 := Elkies28.K28Z014.datum189.translatedRoot
  exponent := Elkies28.K28Z014.datum187.exponent
  root0 := Elkies28.K28Z014.datum187.root
  root1 := Elkies28.K28Z014.datum188.root
  root2 := Elkies28.K28Z014.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61604, by decide⟩ ⟨61605, by decide⟩ ⟨61606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143895) = [(61604, 2), (61605, 2), (61606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum187 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum188 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum189 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum187 (mem308 Elkies28.K28Z014.datum187 hm0) ⟨61604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum188 (mem308 Elkies28.K28Z014.datum188 hm1) ⟨61605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum189 (mem308 Elkies28.K28Z014.datum189 hm2) ⟨61606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143895

namespace Row143896
local instance : Fact (Nat.Prime 771679) := ⟨Elkies28.K28Z014.datum192.prime⟩
noncomputable def split : SplitData 771679 where
  t0 := Elkies28.K28Z014.datum192.translatedRoot
  t1 := Elkies28.K28Z014.datum193.translatedRoot
  t2 := Elkies28.K28Z014.datum194.translatedRoot
  exponent := Elkies28.K28Z014.datum192.exponent
  root0 := Elkies28.K28Z014.datum192.root
  root1 := Elkies28.K28Z014.datum193.root
  root2 := Elkies28.K28Z014.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61609, by decide⟩ ⟨61610, by decide⟩ ⟨61611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143896) = [(61609, 2), (61610, 2), (61611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum192 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum193 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum194 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum192 (mem308 Elkies28.K28Z014.datum192 hm0) ⟨61609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum193 (mem308 Elkies28.K28Z014.datum193 hm1) ⟨61610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum194 (mem308 Elkies28.K28Z014.datum194 hm2) ⟨61611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143896

namespace Row143897
local instance : Fact (Nat.Prime 771781) := ⟨Elkies28.K28Z014.datum199.prime⟩
noncomputable def split : SplitData 771781 where
  t0 := Elkies28.K28Z014.datum199.translatedRoot
  t1 := Elkies28.K28Z014.datum200.translatedRoot
  t2 := Elkies28.K28Z014.datum201.translatedRoot
  exponent := Elkies28.K28Z014.datum199.exponent
  root0 := Elkies28.K28Z014.datum199.root
  root1 := Elkies28.K28Z014.datum200.root
  root2 := Elkies28.K28Z014.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61616, by decide⟩ ⟨61617, by decide⟩ ⟨61618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143897) = [(61616, 2), (61617, 2), (61618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum199 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum200 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum201 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum199 (mem308 Elkies28.K28Z014.datum199 hm0) ⟨61616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum200 (mem308 Elkies28.K28Z014.datum200 hm1) ⟨61617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum201 (mem308 Elkies28.K28Z014.datum201 hm2) ⟨61618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143897

namespace Row143898
local instance : Fact (Nat.Prime 771899) := ⟨Elkies28.K28Z014.datum205.prime⟩
noncomputable def split : SplitData 771899 where
  t0 := Elkies28.K28Z014.datum205.translatedRoot
  t1 := Elkies28.K28Z014.datum206.translatedRoot
  t2 := Elkies28.K28Z014.datum207.translatedRoot
  exponent := Elkies28.K28Z014.datum205.exponent
  root0 := Elkies28.K28Z014.datum205.root
  root1 := Elkies28.K28Z014.datum206.root
  root2 := Elkies28.K28Z014.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61622, by decide⟩ ⟨61623, by decide⟩ ⟨61624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143898) = [(61622, 2), (61623, 2), (61624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum205 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum206 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum207 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum205 (mem308 Elkies28.K28Z014.datum205 hm0) ⟨61622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum206 (mem308 Elkies28.K28Z014.datum206 hm1) ⟨61623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum207 (mem308 Elkies28.K28Z014.datum207 hm2) ⟨61624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143898

namespace Row143899
local instance : Fact (Nat.Prime 771937) := ⟨Elkies28.K28Z014.datum208.prime⟩
noncomputable def split : SplitData 771937 where
  t0 := Elkies28.K28Z014.datum208.translatedRoot
  t1 := Elkies28.K28Z014.datum209.translatedRoot
  t2 := Elkies28.K28Z014.datum210.translatedRoot
  exponent := Elkies28.K28Z014.datum208.exponent
  root0 := Elkies28.K28Z014.datum208.root
  root1 := Elkies28.K28Z014.datum209.root
  root2 := Elkies28.K28Z014.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61625, by decide⟩ ⟨61626, by decide⟩ ⟨61627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143899) = [(61625, 2), (61626, 2), (61627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum208 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum209 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum210 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum208 (mem308 Elkies28.K28Z014.datum208 hm0) ⟨61625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum209 (mem308 Elkies28.K28Z014.datum209 hm1) ⟨61626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum210 (mem308 Elkies28.K28Z014.datum210 hm2) ⟨61627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143899

namespace Row143900
local instance : Fact (Nat.Prime 772001) := ⟨Elkies28.K28Z014.datum214.prime⟩
noncomputable def split : SplitData 772001 where
  t0 := Elkies28.K28Z014.datum214.translatedRoot
  t1 := Elkies28.K28Z014.datum215.translatedRoot
  t2 := Elkies28.K28Z014.datum216.translatedRoot
  exponent := Elkies28.K28Z014.datum214.exponent
  root0 := Elkies28.K28Z014.datum214.root
  root1 := Elkies28.K28Z014.datum215.root
  root2 := Elkies28.K28Z014.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61631, by decide⟩ ⟨61632, by decide⟩ ⟨61633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143900) = [(61631, 2), (61632, 2), (61633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum214 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum215 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum216 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum214 (mem308 Elkies28.K28Z014.datum214 hm0) ⟨61631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum215 (mem308 Elkies28.K28Z014.datum215 hm1) ⟨61632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum216 (mem308 Elkies28.K28Z014.datum216 hm2) ⟨61633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143900

namespace Row143901
local instance : Fact (Nat.Prime 772003) := ⟨Elkies28.K28Z014.datum217.prime⟩
noncomputable def split : SplitData 772003 where
  t0 := Elkies28.K28Z014.datum217.translatedRoot
  t1 := Elkies28.K28Z014.datum218.translatedRoot
  t2 := Elkies28.K28Z014.datum219.translatedRoot
  exponent := Elkies28.K28Z014.datum217.exponent
  root0 := Elkies28.K28Z014.datum217.root
  root1 := Elkies28.K28Z014.datum218.root
  root2 := Elkies28.K28Z014.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61634, by decide⟩ ⟨61635, by decide⟩ ⟨61636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143901) = [(61634, 2), (61635, 2), (61636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum217 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum218 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum219 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum217 (mem308 Elkies28.K28Z014.datum217 hm0) ⟨61634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum218 (mem308 Elkies28.K28Z014.datum218 hm1) ⟨61635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum219 (mem308 Elkies28.K28Z014.datum219 hm2) ⟨61636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143901

namespace Row143902
local instance : Fact (Nat.Prime 772091) := ⟨Elkies28.K28Z014.datum222.prime⟩
noncomputable def split : SplitData 772091 where
  t0 := Elkies28.K28Z014.datum222.translatedRoot
  t1 := Elkies28.K28Z014.datum223.translatedRoot
  t2 := Elkies28.K28Z014.datum224.translatedRoot
  exponent := Elkies28.K28Z014.datum222.exponent
  root0 := Elkies28.K28Z014.datum222.root
  root1 := Elkies28.K28Z014.datum223.root
  root2 := Elkies28.K28Z014.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61639, by decide⟩ ⟨61640, by decide⟩ ⟨61641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143902) = [(61639, 2), (61640, 2), (61641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum222 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum223 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum224 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum222 (mem308 Elkies28.K28Z014.datum222 hm0) ⟨61639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum223 (mem308 Elkies28.K28Z014.datum223 hm1) ⟨61640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum224 (mem308 Elkies28.K28Z014.datum224 hm2) ⟨61641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143902

namespace Row143903
local instance : Fact (Nat.Prime 772333) := ⟨Elkies28.K28Z014.datum233.prime⟩
noncomputable def split : SplitData 772333 where
  t0 := Elkies28.K28Z014.datum233.translatedRoot
  t1 := Elkies28.K28Z014.datum234.translatedRoot
  t2 := Elkies28.K28Z014.datum235.translatedRoot
  exponent := Elkies28.K28Z014.datum233.exponent
  root0 := Elkies28.K28Z014.datum233.root
  root1 := Elkies28.K28Z014.datum234.root
  root2 := Elkies28.K28Z014.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61650, by decide⟩ ⟨61651, by decide⟩ ⟨61652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143903) = [(61650, 2), (61651, 2), (61652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum233 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum234 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum235 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum233 (mem308 Elkies28.K28Z014.datum233 hm0) ⟨61650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum234 (mem308 Elkies28.K28Z014.datum234 hm1) ⟨61651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum235 (mem308 Elkies28.K28Z014.datum235 hm2) ⟨61652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143903

namespace Row143904
local instance : Fact (Nat.Prime 772591) := ⟨Elkies28.K28Z014.datum248.prime⟩
noncomputable def split : SplitData 772591 where
  t0 := Elkies28.K28Z014.datum248.translatedRoot
  t1 := Elkies28.K28Z014.datum249.translatedRoot
  t2 := Elkies28.K28Z014.datum250.translatedRoot
  exponent := Elkies28.K28Z014.datum248.exponent
  root0 := Elkies28.K28Z014.datum248.root
  root1 := Elkies28.K28Z014.datum249.root
  root2 := Elkies28.K28Z014.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61665, by decide⟩ ⟨61666, by decide⟩ ⟨61667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143904) = [(61665, 2), (61666, 2), (61667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum248 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum249 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum250 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum248 (mem308 Elkies28.K28Z014.datum248 hm0) ⟨61665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum249 (mem308 Elkies28.K28Z014.datum249 hm1) ⟨61666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum250 (mem308 Elkies28.K28Z014.datum250 hm2) ⟨61667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143904

namespace Row143905
local instance : Fact (Nat.Prime 772631) := ⟨Elkies28.K28Z014.datum252.prime⟩
noncomputable def split : SplitData 772631 where
  t0 := Elkies28.K28Z014.datum252.translatedRoot
  t1 := Elkies28.K28Z014.datum253.translatedRoot
  t2 := Elkies28.K28Z014.datum254.translatedRoot
  exponent := Elkies28.K28Z014.datum252.exponent
  root0 := Elkies28.K28Z014.datum252.root
  root1 := Elkies28.K28Z014.datum253.root
  root2 := Elkies28.K28Z014.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61669, by decide⟩ ⟨61670, by decide⟩ ⟨61671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143905) = [(61669, 2), (61670, 2), (61671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum252 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum253 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum254 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum252 (mem308 Elkies28.K28Z014.datum252 hm0) ⟨61669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum253 (mem308 Elkies28.K28Z014.datum253 hm1) ⟨61670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum254 (mem308 Elkies28.K28Z014.datum254 hm2) ⟨61671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143905

namespace Row143906
local instance : Fact (Nat.Prime 772669) := ⟨Elkies28.K28Z014.datum259.prime⟩
noncomputable def split : SplitData 772669 where
  t0 := Elkies28.K28Z014.datum259.translatedRoot
  t1 := Elkies28.K28Z014.datum260.translatedRoot
  t2 := Elkies28.K28Z014.datum261.translatedRoot
  exponent := Elkies28.K28Z014.datum259.exponent
  root0 := Elkies28.K28Z014.datum259.root
  root1 := Elkies28.K28Z014.datum260.root
  root2 := Elkies28.K28Z014.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61676, by decide⟩ ⟨61677, by decide⟩ ⟨61678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143906) = [(61676, 2), (61677, 2), (61678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum259 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum260 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum261 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum259 (mem308 Elkies28.K28Z014.datum259 hm0) ⟨61676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum260 (mem308 Elkies28.K28Z014.datum260 hm1) ⟨61677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum261 (mem308 Elkies28.K28Z014.datum261 hm2) ⟨61678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143906

namespace Row143907
local instance : Fact (Nat.Prime 772847) := ⟨Elkies28.K28Z014.datum268.prime⟩
noncomputable def split : SplitData 772847 where
  t0 := Elkies28.K28Z014.datum268.translatedRoot
  t1 := Elkies28.K28Z014.datum269.translatedRoot
  t2 := Elkies28.K28Z014.datum270.translatedRoot
  exponent := Elkies28.K28Z014.datum268.exponent
  root0 := Elkies28.K28Z014.datum268.root
  root1 := Elkies28.K28Z014.datum269.root
  root2 := Elkies28.K28Z014.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61685, by decide⟩ ⟨61686, by decide⟩ ⟨61687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143907) = [(61685, 2), (61686, 2), (61687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum268 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum269 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum270 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum268 (mem308 Elkies28.K28Z014.datum268 hm0) ⟨61685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum269 (mem308 Elkies28.K28Z014.datum269 hm1) ⟨61686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum270 (mem308 Elkies28.K28Z014.datum270 hm2) ⟨61687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143907

namespace Row143908
local instance : Fact (Nat.Prime 772853) := ⟨Elkies28.K28Z014.datum271.prime⟩
noncomputable def split : SplitData 772853 where
  t0 := Elkies28.K28Z014.datum271.translatedRoot
  t1 := Elkies28.K28Z014.datum272.translatedRoot
  t2 := Elkies28.K28Z014.datum273.translatedRoot
  exponent := Elkies28.K28Z014.datum271.exponent
  root0 := Elkies28.K28Z014.datum271.root
  root1 := Elkies28.K28Z014.datum272.root
  root2 := Elkies28.K28Z014.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61688, by decide⟩ ⟨61689, by decide⟩ ⟨61690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143908) = [(61688, 2), (61689, 2), (61690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum271 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum272 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum273 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum271 (mem308 Elkies28.K28Z014.datum271 hm0) ⟨61688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum272 (mem308 Elkies28.K28Z014.datum272 hm1) ⟨61689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum273 (mem308 Elkies28.K28Z014.datum273 hm2) ⟨61690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143908

namespace Row143909
local instance : Fact (Nat.Prime 772987) := ⟨Elkies28.K28Z014.datum281.prime⟩
noncomputable def split : SplitData 772987 where
  t0 := Elkies28.K28Z014.datum281.translatedRoot
  t1 := Elkies28.K28Z014.datum282.translatedRoot
  t2 := Elkies28.K28Z014.datum283.translatedRoot
  exponent := Elkies28.K28Z014.datum281.exponent
  root0 := Elkies28.K28Z014.datum281.root
  root1 := Elkies28.K28Z014.datum282.root
  root2 := Elkies28.K28Z014.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61698, by decide⟩ ⟨61699, by decide⟩ ⟨61700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143909) = [(61698, 2), (61699, 2), (61700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum281 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum282 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum283 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum281 (mem308 Elkies28.K28Z014.datum281 hm0) ⟨61698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum282 (mem308 Elkies28.K28Z014.datum282 hm1) ⟨61699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum283 (mem308 Elkies28.K28Z014.datum283 hm2) ⟨61700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143909

namespace Row143910
local instance : Fact (Nat.Prime 773023) := ⟨Elkies28.K28Z014.datum284.prime⟩
noncomputable def split : SplitData 773023 where
  t0 := Elkies28.K28Z014.datum284.translatedRoot
  t1 := Elkies28.K28Z014.datum285.translatedRoot
  t2 := Elkies28.K28Z014.datum286.translatedRoot
  exponent := Elkies28.K28Z014.datum284.exponent
  root0 := Elkies28.K28Z014.datum284.root
  root1 := Elkies28.K28Z014.datum285.root
  root2 := Elkies28.K28Z014.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61701, by decide⟩ ⟨61702, by decide⟩ ⟨61703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143910) = [(61701, 2), (61702, 2), (61703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum284 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum285 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum286 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum284 (mem308 Elkies28.K28Z014.datum284 hm0) ⟨61701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum285 (mem308 Elkies28.K28Z014.datum285 hm1) ⟨61702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum286 (mem308 Elkies28.K28Z014.datum286 hm2) ⟨61703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143910

namespace Row143911
local instance : Fact (Nat.Prime 773063) := ⟨Elkies28.K28Z014.datum290.prime⟩
noncomputable def split : SplitData 773063 where
  t0 := Elkies28.K28Z014.datum290.translatedRoot
  t1 := Elkies28.K28Z014.datum291.translatedRoot
  t2 := Elkies28.K28Z014.datum292.translatedRoot
  exponent := Elkies28.K28Z014.datum290.exponent
  root0 := Elkies28.K28Z014.datum290.root
  root1 := Elkies28.K28Z014.datum291.root
  root2 := Elkies28.K28Z014.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61707, by decide⟩ ⟨61708, by decide⟩ ⟨61709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143911) = [(61707, 2), (61708, 2), (61709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum290 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum291 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum292 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum290 (mem308 Elkies28.K28Z014.datum290 hm0) ⟨61707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum291 (mem308 Elkies28.K28Z014.datum291 hm1) ⟨61708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum292 (mem308 Elkies28.K28Z014.datum292 hm2) ⟨61709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143911

namespace Row143912
local instance : Fact (Nat.Prime 773081) := ⟨Elkies28.K28Z014.datum293.prime⟩
noncomputable def split : SplitData 773081 where
  t0 := Elkies28.K28Z014.datum293.translatedRoot
  t1 := Elkies28.K28Z014.datum294.translatedRoot
  t2 := Elkies28.K28Z014.datum295.translatedRoot
  exponent := Elkies28.K28Z014.datum293.exponent
  root0 := Elkies28.K28Z014.datum293.root
  root1 := Elkies28.K28Z014.datum294.root
  root2 := Elkies28.K28Z014.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61710, by decide⟩ ⟨61711, by decide⟩ ⟨61712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143912) = [(61710, 2), (61711, 2), (61712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum293 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum294 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum295 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum293 (mem308 Elkies28.K28Z014.datum293 hm0) ⟨61710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum294 (mem308 Elkies28.K28Z014.datum294 hm1) ⟨61711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum295 (mem308 Elkies28.K28Z014.datum295 hm2) ⟨61712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143912

namespace Row143913
local instance : Fact (Nat.Prime 773239) := ⟨Elkies28.K28Z014.datum301.prime⟩
noncomputable def split : SplitData 773239 where
  t0 := Elkies28.K28Z014.datum301.translatedRoot
  t1 := Elkies28.K28Z014.datum302.translatedRoot
  t2 := Elkies28.K28Z014.datum303.translatedRoot
  exponent := Elkies28.K28Z014.datum301.exponent
  root0 := Elkies28.K28Z014.datum301.root
  root1 := Elkies28.K28Z014.datum302.root
  root2 := Elkies28.K28Z014.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61718, by decide⟩ ⟨61719, by decide⟩ ⟨61720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143913) = [(61718, 2), (61719, 2), (61720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum301 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum302 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum303 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum301 (mem308 Elkies28.K28Z014.datum301 hm0) ⟨61718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum302 (mem308 Elkies28.K28Z014.datum302 hm1) ⟨61719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum303 (mem308 Elkies28.K28Z014.datum303 hm2) ⟨61720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143913

namespace Row143914
local instance : Fact (Nat.Prime 773251) := ⟨Elkies28.K28Z014.datum305.prime⟩
noncomputable def split : SplitData 773251 where
  t0 := Elkies28.K28Z014.datum305.translatedRoot
  t1 := Elkies28.K28Z014.datum306.translatedRoot
  t2 := Elkies28.K28Z014.datum307.translatedRoot
  exponent := Elkies28.K28Z014.datum305.exponent
  root0 := Elkies28.K28Z014.datum305.root
  root1 := Elkies28.K28Z014.datum306.root
  root2 := Elkies28.K28Z014.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61722, by decide⟩ ⟨61723, by decide⟩ ⟨61724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143914) = [(61722, 2), (61723, 2), (61724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum305 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum306 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum307 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum305 (mem308 Elkies28.K28Z014.datum305 hm0) ⟨61722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum306 (mem308 Elkies28.K28Z014.datum306 hm1) ⟨61723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum307 (mem308 Elkies28.K28Z014.datum307 hm2) ⟨61724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143914

namespace Row143915
local instance : Fact (Nat.Prime 773273) := ⟨Elkies28.K28Z014.datum308.prime⟩
noncomputable def split : SplitData 773273 where
  t0 := Elkies28.K28Z014.datum308.translatedRoot
  t1 := Elkies28.K28Z014.datum309.translatedRoot
  t2 := Elkies28.K28Z014.datum310.translatedRoot
  exponent := Elkies28.K28Z014.datum308.exponent
  root0 := Elkies28.K28Z014.datum308.root
  root1 := Elkies28.K28Z014.datum309.root
  root2 := Elkies28.K28Z014.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61725, by decide⟩ ⟨61726, by decide⟩ ⟨61727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143915) = [(61725, 2), (61726, 2), (61727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum308 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum309 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum310 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum308 (mem308 Elkies28.K28Z014.datum308 hm0) ⟨61725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum309 (mem308 Elkies28.K28Z014.datum309 hm1) ⟨61726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum310 (mem308 Elkies28.K28Z014.datum310 hm2) ⟨61727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143915

namespace Row143916
local instance : Fact (Nat.Prime 773317) := ⟨Elkies28.K28Z014.datum311.prime⟩
noncomputable def split : SplitData 773317 where
  t0 := Elkies28.K28Z014.datum311.translatedRoot
  t1 := Elkies28.K28Z014.datum312.translatedRoot
  t2 := Elkies28.K28Z014.datum313.translatedRoot
  exponent := Elkies28.K28Z014.datum311.exponent
  root0 := Elkies28.K28Z014.datum311.root
  root1 := Elkies28.K28Z014.datum312.root
  root2 := Elkies28.K28Z014.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61728, by decide⟩ ⟨61729, by decide⟩ ⟨61730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143916) = [(61728, 2), (61729, 2), (61730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum311 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum312 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum313 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum311 (mem308 Elkies28.K28Z014.datum311 hm0) ⟨61728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum312 (mem308 Elkies28.K28Z014.datum312 hm1) ⟨61729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum313 (mem308 Elkies28.K28Z014.datum313 hm2) ⟨61730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143916

namespace Row143917
local instance : Fact (Nat.Prime 773341) := ⟨Elkies28.K28Z014.datum314.prime⟩
noncomputable def split : SplitData 773341 where
  t0 := Elkies28.K28Z014.datum314.translatedRoot
  t1 := Elkies28.K28Z014.datum315.translatedRoot
  t2 := Elkies28.K28Z014.datum316.translatedRoot
  exponent := Elkies28.K28Z014.datum314.exponent
  root0 := Elkies28.K28Z014.datum314.root
  root1 := Elkies28.K28Z014.datum315.root
  root2 := Elkies28.K28Z014.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61731, by decide⟩ ⟨61732, by decide⟩ ⟨61733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143917) = [(61731, 2), (61732, 2), (61733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum314 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum315 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum316 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum314 (mem308 Elkies28.K28Z014.datum314 hm0) ⟨61731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum315 (mem308 Elkies28.K28Z014.datum315 hm1) ⟨61732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum316 (mem308 Elkies28.K28Z014.datum316 hm2) ⟨61733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143917

namespace Row143918
local instance : Fact (Nat.Prime 773363) := ⟨Elkies28.K28Z014.datum317.prime⟩
noncomputable def split : SplitData 773363 where
  t0 := Elkies28.K28Z014.datum317.translatedRoot
  t1 := Elkies28.K28Z014.datum318.translatedRoot
  t2 := Elkies28.K28Z014.datum319.translatedRoot
  exponent := Elkies28.K28Z014.datum317.exponent
  root0 := Elkies28.K28Z014.datum317.root
  root1 := Elkies28.K28Z014.datum318.root
  root2 := Elkies28.K28Z014.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61734, by decide⟩ ⟨61735, by decide⟩ ⟨61736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143918) = [(61734, 2), (61735, 2), (61736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum317 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum318 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum319 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum317 (mem308 Elkies28.K28Z014.datum317 hm0) ⟨61734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum318 (mem308 Elkies28.K28Z014.datum318 hm1) ⟨61735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum319 (mem308 Elkies28.K28Z014.datum319 hm2) ⟨61736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143918

namespace Row143919
local instance : Fact (Nat.Prime 773407) := ⟨Elkies28.K28Z014.datum322.prime⟩
noncomputable def split : SplitData 773407 where
  t0 := Elkies28.K28Z014.datum322.translatedRoot
  t1 := Elkies28.K28Z014.datum323.translatedRoot
  t2 := Elkies28.K28Z014.datum324.translatedRoot
  exponent := Elkies28.K28Z014.datum322.exponent
  root0 := Elkies28.K28Z014.datum322.root
  root1 := Elkies28.K28Z014.datum323.root
  root2 := Elkies28.K28Z014.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61739, by decide⟩ ⟨61740, by decide⟩ ⟨61741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143919) = [(61739, 2), (61740, 2), (61741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum322 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum323 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum324 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum322 (mem308 Elkies28.K28Z014.datum322 hm0) ⟨61739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum323 (mem308 Elkies28.K28Z014.datum323 hm1) ⟨61740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum324 (mem308 Elkies28.K28Z014.datum324 hm2) ⟨61741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143919

namespace Row143920
local instance : Fact (Nat.Prime 773569) := ⟨Elkies28.K28Z014.datum331.prime⟩
noncomputable def split : SplitData 773569 where
  t0 := Elkies28.K28Z014.datum331.translatedRoot
  t1 := Elkies28.K28Z014.datum332.translatedRoot
  t2 := Elkies28.K28Z014.datum333.translatedRoot
  exponent := Elkies28.K28Z014.datum331.exponent
  root0 := Elkies28.K28Z014.datum331.root
  root1 := Elkies28.K28Z014.datum332.root
  root2 := Elkies28.K28Z014.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61748, by decide⟩ ⟨61749, by decide⟩ ⟨61750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143920) = [(61748, 2), (61749, 2), (61750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum331 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum332 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum333 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum331 (mem308 Elkies28.K28Z014.datum331 hm0) ⟨61748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum332 (mem308 Elkies28.K28Z014.datum332 hm1) ⟨61749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum333 (mem308 Elkies28.K28Z014.datum333 hm2) ⟨61750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143920

namespace Row143921
local instance : Fact (Nat.Prime 773603) := ⟨Elkies28.K28Z014.datum336.prime⟩
noncomputable def split : SplitData 773603 where
  t0 := Elkies28.K28Z014.datum336.translatedRoot
  t1 := Elkies28.K28Z014.datum337.translatedRoot
  t2 := Elkies28.K28Z014.datum338.translatedRoot
  exponent := Elkies28.K28Z014.datum336.exponent
  root0 := Elkies28.K28Z014.datum336.root
  root1 := Elkies28.K28Z014.datum337.root
  root2 := Elkies28.K28Z014.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61753, by decide⟩ ⟨61754, by decide⟩ ⟨61755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143921) = [(61753, 2), (61754, 2), (61755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum336 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum337 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum338 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum336 (mem308 Elkies28.K28Z014.datum336 hm0) ⟨61753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum337 (mem308 Elkies28.K28Z014.datum337 hm1) ⟨61754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum338 (mem308 Elkies28.K28Z014.datum338 hm2) ⟨61755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143921

namespace Row143922
local instance : Fact (Nat.Prime 773611) := ⟨Elkies28.K28Z014.datum340.prime⟩
noncomputable def split : SplitData 773611 where
  t0 := Elkies28.K28Z014.datum340.translatedRoot
  t1 := Elkies28.K28Z014.datum341.translatedRoot
  t2 := Elkies28.K28Z014.datum342.translatedRoot
  exponent := Elkies28.K28Z014.datum340.exponent
  root0 := Elkies28.K28Z014.datum340.root
  root1 := Elkies28.K28Z014.datum341.root
  root2 := Elkies28.K28Z014.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61757, by decide⟩ ⟨61758, by decide⟩ ⟨61759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143922) = [(61757, 2), (61758, 2), (61759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum340 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum341 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum342 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum340 (mem308 Elkies28.K28Z014.datum340 hm0) ⟨61757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum341 (mem308 Elkies28.K28Z014.datum341 hm1) ⟨61758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum342 (mem308 Elkies28.K28Z014.datum342 hm2) ⟨61759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143922

namespace Row143923
local instance : Fact (Nat.Prime 773767) := ⟨Elkies28.K28Z014.datum349.prime⟩
noncomputable def split : SplitData 773767 where
  t0 := Elkies28.K28Z014.datum349.translatedRoot
  t1 := Elkies28.K28Z014.datum350.translatedRoot
  t2 := Elkies28.K28Z014.datum351.translatedRoot
  exponent := Elkies28.K28Z014.datum349.exponent
  root0 := Elkies28.K28Z014.datum349.root
  root1 := Elkies28.K28Z014.datum350.root
  root2 := Elkies28.K28Z014.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61766, by decide⟩ ⟨61767, by decide⟩ ⟨61768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143923) = [(61766, 2), (61767, 2), (61768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum349 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum350 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum351 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum349 (mem308 Elkies28.K28Z014.datum349 hm0) ⟨61766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum350 (mem308 Elkies28.K28Z014.datum350 hm1) ⟨61767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum351 (mem308 Elkies28.K28Z014.datum351 hm2) ⟨61768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143923

namespace Row143924
local instance : Fact (Nat.Prime 773879) := ⟨Elkies28.K28Z014.datum355.prime⟩
noncomputable def split : SplitData 773879 where
  t0 := Elkies28.K28Z014.datum355.translatedRoot
  t1 := Elkies28.K28Z014.datum356.translatedRoot
  t2 := Elkies28.K28Z014.datum357.translatedRoot
  exponent := Elkies28.K28Z014.datum355.exponent
  root0 := Elkies28.K28Z014.datum355.root
  root1 := Elkies28.K28Z014.datum356.root
  root2 := Elkies28.K28Z014.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61772, by decide⟩ ⟨61773, by decide⟩ ⟨61774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143924) = [(61772, 2), (61773, 2), (61774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum355 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum356 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum357 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum355 (mem308 Elkies28.K28Z014.datum355 hm0) ⟨61772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum356 (mem308 Elkies28.K28Z014.datum356 hm1) ⟨61773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum357 (mem308 Elkies28.K28Z014.datum357 hm2) ⟨61774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143924

namespace Row143925
local instance : Fact (Nat.Prime 773897) := ⟨Elkies28.K28Z014.datum358.prime⟩
noncomputable def split : SplitData 773897 where
  t0 := Elkies28.K28Z014.datum358.translatedRoot
  t1 := Elkies28.K28Z014.datum359.translatedRoot
  t2 := Elkies28.K28Z014.datum360.translatedRoot
  exponent := Elkies28.K28Z014.datum358.exponent
  root0 := Elkies28.K28Z014.datum358.root
  root1 := Elkies28.K28Z014.datum359.root
  root2 := Elkies28.K28Z014.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61775, by decide⟩ ⟨61776, by decide⟩ ⟨61777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143925) = [(61775, 2), (61776, 2), (61777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum358 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum359 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum360 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum358 (mem308 Elkies28.K28Z014.datum358 hm0) ⟨61775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum359 (mem308 Elkies28.K28Z014.datum359 hm1) ⟨61776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum360 (mem308 Elkies28.K28Z014.datum360 hm2) ⟨61777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143925

namespace Row143926
local instance : Fact (Nat.Prime 774017) := ⟨Elkies28.K28Z014.datum367.prime⟩
noncomputable def split : SplitData 774017 where
  t0 := Elkies28.K28Z014.datum367.translatedRoot
  t1 := Elkies28.K28Z014.datum368.translatedRoot
  t2 := Elkies28.K28Z014.datum369.translatedRoot
  exponent := Elkies28.K28Z014.datum367.exponent
  root0 := Elkies28.K28Z014.datum367.root
  root1 := Elkies28.K28Z014.datum368.root
  root2 := Elkies28.K28Z014.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61784, by decide⟩ ⟨61785, by decide⟩ ⟨61786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143926) = [(61784, 2), (61785, 2), (61786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum367 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum368 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum369 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum367 (mem308 Elkies28.K28Z014.datum367 hm0) ⟨61784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum368 (mem308 Elkies28.K28Z014.datum368 hm1) ⟨61785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum369 (mem308 Elkies28.K28Z014.datum369 hm2) ⟨61786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143926

namespace Row143927
local instance : Fact (Nat.Prime 774047) := ⟨Elkies28.K28Z014.datum370.prime⟩
noncomputable def split : SplitData 774047 where
  t0 := Elkies28.K28Z014.datum370.translatedRoot
  t1 := Elkies28.K28Z014.datum371.translatedRoot
  t2 := Elkies28.K28Z014.datum372.translatedRoot
  exponent := Elkies28.K28Z014.datum370.exponent
  root0 := Elkies28.K28Z014.datum370.root
  root1 := Elkies28.K28Z014.datum371.root
  root2 := Elkies28.K28Z014.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61787, by decide⟩ ⟨61788, by decide⟩ ⟨61789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143927) = [(61787, 2), (61788, 2), (61789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum370 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum371 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum372 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum370 (mem308 Elkies28.K28Z014.datum370 hm0) ⟨61787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum371 (mem308 Elkies28.K28Z014.datum371 hm1) ⟨61788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum372 (mem308 Elkies28.K28Z014.datum372 hm2) ⟨61789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143927

namespace Row143928
local instance : Fact (Nat.Prime 774181) := ⟨Elkies28.K28Z014.datum378.prime⟩
noncomputable def split : SplitData 774181 where
  t0 := Elkies28.K28Z014.datum378.translatedRoot
  t1 := Elkies28.K28Z014.datum379.translatedRoot
  t2 := Elkies28.K28Z014.datum380.translatedRoot
  exponent := Elkies28.K28Z014.datum378.exponent
  root0 := Elkies28.K28Z014.datum378.root
  root1 := Elkies28.K28Z014.datum379.root
  root2 := Elkies28.K28Z014.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61795, by decide⟩ ⟨61796, by decide⟩ ⟨61797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143928) = [(61795, 2), (61796, 2), (61797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum378 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum379 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum380 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum378 (mem308 Elkies28.K28Z014.datum378 hm0) ⟨61795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum379 (mem308 Elkies28.K28Z014.datum379 hm1) ⟨61796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum380 (mem308 Elkies28.K28Z014.datum380 hm2) ⟨61797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143928

namespace Row143929
local instance : Fact (Nat.Prime 774217) := ⟨Elkies28.K28Z014.datum382.prime⟩
noncomputable def split : SplitData 774217 where
  t0 := Elkies28.K28Z014.datum382.translatedRoot
  t1 := Elkies28.K28Z014.datum383.translatedRoot
  t2 := Elkies28.K28Z014.datum384.translatedRoot
  exponent := Elkies28.K28Z014.datum382.exponent
  root0 := Elkies28.K28Z014.datum382.root
  root1 := Elkies28.K28Z014.datum383.root
  root2 := Elkies28.K28Z014.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61799, by decide⟩ ⟨61800, by decide⟩ ⟨61801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143929) = [(61799, 2), (61800, 2), (61801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum382 ∈ Elkies28.K28C308.rawData := by simp [Elkies28.K28C308.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum383 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum384 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum382 (mem308 Elkies28.K28Z014.datum382 hm0) ⟨61799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum383 (mem309 Elkies28.K28Z014.datum383 hm1) ⟨61800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum384 (mem309 Elkies28.K28Z014.datum384 hm2) ⟨61801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143929

namespace Row143930
local instance : Fact (Nat.Prime 774229) := ⟨Elkies28.K28Z014.datum386.prime⟩
noncomputable def split : SplitData 774229 where
  t0 := Elkies28.K28Z014.datum386.translatedRoot
  t1 := Elkies28.K28Z014.datum387.translatedRoot
  t2 := Elkies28.K28Z014.datum388.translatedRoot
  exponent := Elkies28.K28Z014.datum386.exponent
  root0 := Elkies28.K28Z014.datum386.root
  root1 := Elkies28.K28Z014.datum387.root
  root2 := Elkies28.K28Z014.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61803, by decide⟩ ⟨61804, by decide⟩ ⟨61805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143930) = [(61803, 2), (61804, 2), (61805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum386 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum387 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum388 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum386 (mem309 Elkies28.K28Z014.datum386 hm0) ⟨61803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum387 (mem309 Elkies28.K28Z014.datum387 hm1) ⟨61804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum388 (mem309 Elkies28.K28Z014.datum388 hm2) ⟨61805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143930

namespace Row143931
local instance : Fact (Nat.Prime 774467) := ⟨Elkies28.K28Z014.datum399.prime⟩
noncomputable def split : SplitData 774467 where
  t0 := Elkies28.K28Z014.datum399.translatedRoot
  t1 := Elkies28.K28Z014.datum400.translatedRoot
  t2 := Elkies28.K28Z014.datum401.translatedRoot
  exponent := Elkies28.K28Z014.datum399.exponent
  root0 := Elkies28.K28Z014.datum399.root
  root1 := Elkies28.K28Z014.datum400.root
  root2 := Elkies28.K28Z014.datum401.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61816, by decide⟩ ⟨61817, by decide⟩ ⟨61818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143931) = [(61816, 2), (61817, 2), (61818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum399 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum400 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum401 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum399 (mem309 Elkies28.K28Z014.datum399 hm0) ⟨61816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum400 (mem309 Elkies28.K28Z014.datum400 hm1) ⟨61817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum401 (mem309 Elkies28.K28Z014.datum401 hm2) ⟨61818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143931

namespace Row143932
local instance : Fact (Nat.Prime 774511) := ⟨Elkies28.K28Z014.datum403.prime⟩
noncomputable def split : SplitData 774511 where
  t0 := Elkies28.K28Z014.datum403.translatedRoot
  t1 := Elkies28.K28Z014.datum404.translatedRoot
  t2 := Elkies28.K28Z014.datum405.translatedRoot
  exponent := Elkies28.K28Z014.datum403.exponent
  root0 := Elkies28.K28Z014.datum403.root
  root1 := Elkies28.K28Z014.datum404.root
  root2 := Elkies28.K28Z014.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61820, by decide⟩ ⟨61821, by decide⟩ ⟨61822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143932) = [(61820, 2), (61821, 2), (61822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum403 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum404 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum405 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum403 (mem309 Elkies28.K28Z014.datum403 hm0) ⟨61820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum404 (mem309 Elkies28.K28Z014.datum404 hm1) ⟨61821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum405 (mem309 Elkies28.K28Z014.datum405 hm2) ⟨61822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143932

namespace Row143933
local instance : Fact (Nat.Prime 774551) := ⟨Elkies28.K28Z014.datum407.prime⟩
noncomputable def split : SplitData 774551 where
  t0 := Elkies28.K28Z014.datum407.translatedRoot
  t1 := Elkies28.K28Z014.datum408.translatedRoot
  t2 := Elkies28.K28Z014.datum409.translatedRoot
  exponent := Elkies28.K28Z014.datum407.exponent
  root0 := Elkies28.K28Z014.datum407.root
  root1 := Elkies28.K28Z014.datum408.root
  root2 := Elkies28.K28Z014.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61824, by decide⟩ ⟨61825, by decide⟩ ⟨61826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143933) = [(61824, 2), (61825, 2), (61826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum407 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum408 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum409 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum407 (mem309 Elkies28.K28Z014.datum407 hm0) ⟨61824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum408 (mem309 Elkies28.K28Z014.datum408 hm1) ⟨61825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum409 (mem309 Elkies28.K28Z014.datum409 hm2) ⟨61826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143933

namespace Row143934
local instance : Fact (Nat.Prime 774577) := ⟨Elkies28.K28Z014.datum410.prime⟩
noncomputable def split : SplitData 774577 where
  t0 := Elkies28.K28Z014.datum410.translatedRoot
  t1 := Elkies28.K28Z014.datum411.translatedRoot
  t2 := Elkies28.K28Z014.datum412.translatedRoot
  exponent := Elkies28.K28Z014.datum410.exponent
  root0 := Elkies28.K28Z014.datum410.root
  root1 := Elkies28.K28Z014.datum411.root
  root2 := Elkies28.K28Z014.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61827, by decide⟩ ⟨61828, by decide⟩ ⟨61829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143934) = [(61827, 2), (61828, 2), (61829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum410 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum411 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum412 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum410 (mem309 Elkies28.K28Z014.datum410 hm0) ⟨61827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum411 (mem309 Elkies28.K28Z014.datum411 hm1) ⟨61828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum412 (mem309 Elkies28.K28Z014.datum412 hm2) ⟨61829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143934

namespace Row143935
local instance : Fact (Nat.Prime 774593) := ⟨Elkies28.K28Z014.datum415.prime⟩
noncomputable def split : SplitData 774593 where
  t0 := Elkies28.K28Z014.datum415.translatedRoot
  t1 := Elkies28.K28Z014.datum416.translatedRoot
  t2 := Elkies28.K28Z014.datum417.translatedRoot
  exponent := Elkies28.K28Z014.datum415.exponent
  root0 := Elkies28.K28Z014.datum415.root
  root1 := Elkies28.K28Z014.datum416.root
  root2 := Elkies28.K28Z014.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61832, by decide⟩ ⟨61833, by decide⟩ ⟨61834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143935) = [(61832, 2), (61833, 2), (61834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum415 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum416 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum417 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum415 (mem309 Elkies28.K28Z014.datum415 hm0) ⟨61832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum416 (mem309 Elkies28.K28Z014.datum416 hm1) ⟨61833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum417 (mem309 Elkies28.K28Z014.datum417 hm2) ⟨61834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143935

namespace Row143936
local instance : Fact (Nat.Prime 774703) := ⟨Elkies28.K28Z014.datum423.prime⟩
noncomputable def split : SplitData 774703 where
  t0 := Elkies28.K28Z014.datum423.translatedRoot
  t1 := Elkies28.K28Z014.datum424.translatedRoot
  t2 := Elkies28.K28Z014.datum425.translatedRoot
  exponent := Elkies28.K28Z014.datum423.exponent
  root0 := Elkies28.K28Z014.datum423.root
  root1 := Elkies28.K28Z014.datum424.root
  root2 := Elkies28.K28Z014.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61840, by decide⟩ ⟨61841, by decide⟩ ⟨61842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143936) = [(61840, 2), (61841, 2), (61842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum423 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum424 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum425 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum423 (mem309 Elkies28.K28Z014.datum423 hm0) ⟨61840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum424 (mem309 Elkies28.K28Z014.datum424 hm1) ⟨61841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum425 (mem309 Elkies28.K28Z014.datum425 hm2) ⟨61842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143936

namespace Row143937
local instance : Fact (Nat.Prime 774791) := ⟨Elkies28.K28Z014.datum427.prime⟩
noncomputable def split : SplitData 774791 where
  t0 := Elkies28.K28Z014.datum427.translatedRoot
  t1 := Elkies28.K28Z014.datum428.translatedRoot
  t2 := Elkies28.K28Z014.datum429.translatedRoot
  exponent := Elkies28.K28Z014.datum427.exponent
  root0 := Elkies28.K28Z014.datum427.root
  root1 := Elkies28.K28Z014.datum428.root
  root2 := Elkies28.K28Z014.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61844, by decide⟩ ⟨61845, by decide⟩ ⟨61846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143937) = [(61844, 2), (61845, 2), (61846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum427 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum428 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum429 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum427 (mem309 Elkies28.K28Z014.datum427 hm0) ⟨61844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum428 (mem309 Elkies28.K28Z014.datum428 hm1) ⟨61845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum429 (mem309 Elkies28.K28Z014.datum429 hm2) ⟨61846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143937

namespace Row143938
local instance : Fact (Nat.Prime 774833) := ⟨Elkies28.K28Z014.datum431.prime⟩
noncomputable def split : SplitData 774833 where
  t0 := Elkies28.K28Z014.datum431.translatedRoot
  t1 := Elkies28.K28Z014.datum432.translatedRoot
  t2 := Elkies28.K28Z014.datum433.translatedRoot
  exponent := Elkies28.K28Z014.datum431.exponent
  root0 := Elkies28.K28Z014.datum431.root
  root1 := Elkies28.K28Z014.datum432.root
  root2 := Elkies28.K28Z014.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61848, by decide⟩ ⟨61849, by decide⟩ ⟨61850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143938) = [(61848, 2), (61849, 2), (61850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum431 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum432 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum433 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum431 (mem309 Elkies28.K28Z014.datum431 hm0) ⟨61848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum432 (mem309 Elkies28.K28Z014.datum432 hm1) ⟨61849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum433 (mem309 Elkies28.K28Z014.datum433 hm2) ⟨61850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143938

namespace Row143939
local instance : Fact (Nat.Prime 774863) := ⟨Elkies28.K28Z014.datum435.prime⟩
noncomputable def split : SplitData 774863 where
  t0 := Elkies28.K28Z014.datum435.translatedRoot
  t1 := Elkies28.K28Z014.datum436.translatedRoot
  t2 := Elkies28.K28Z014.datum437.translatedRoot
  exponent := Elkies28.K28Z014.datum435.exponent
  root0 := Elkies28.K28Z014.datum435.root
  root1 := Elkies28.K28Z014.datum436.root
  root2 := Elkies28.K28Z014.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61852, by decide⟩ ⟨61853, by decide⟩ ⟨61854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143939) = [(61852, 2), (61853, 2), (61854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum435 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum436 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum437 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum435 (mem309 Elkies28.K28Z014.datum435 hm0) ⟨61852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum436 (mem309 Elkies28.K28Z014.datum436 hm1) ⟨61853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum437 (mem309 Elkies28.K28Z014.datum437 hm2) ⟨61854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143939

namespace Row143940
local instance : Fact (Nat.Prime 774931) := ⟨Elkies28.K28Z014.datum441.prime⟩
noncomputable def split : SplitData 774931 where
  t0 := Elkies28.K28Z014.datum441.translatedRoot
  t1 := Elkies28.K28Z014.datum442.translatedRoot
  t2 := Elkies28.K28Z014.datum443.translatedRoot
  exponent := Elkies28.K28Z014.datum441.exponent
  root0 := Elkies28.K28Z014.datum441.root
  root1 := Elkies28.K28Z014.datum442.root
  root2 := Elkies28.K28Z014.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61858, by decide⟩ ⟨61859, by decide⟩ ⟨61860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143940) = [(61858, 2), (61859, 2), (61860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum441 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum442 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum443 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum441 (mem309 Elkies28.K28Z014.datum441 hm0) ⟨61858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum442 (mem309 Elkies28.K28Z014.datum442 hm1) ⟨61859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum443 (mem309 Elkies28.K28Z014.datum443 hm2) ⟨61860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143940

namespace Row143941
local instance : Fact (Nat.Prime 774997) := ⟨Elkies28.K28Z014.datum445.prime⟩
noncomputable def split : SplitData 774997 where
  t0 := Elkies28.K28Z014.datum445.translatedRoot
  t1 := Elkies28.K28Z014.datum446.translatedRoot
  t2 := Elkies28.K28Z014.datum447.translatedRoot
  exponent := Elkies28.K28Z014.datum445.exponent
  root0 := Elkies28.K28Z014.datum445.root
  root1 := Elkies28.K28Z014.datum446.root
  root2 := Elkies28.K28Z014.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61862, by decide⟩ ⟨61863, by decide⟩ ⟨61864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143941) = [(61862, 2), (61863, 2), (61864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum445 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum446 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum447 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum445 (mem309 Elkies28.K28Z014.datum445 hm0) ⟨61862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum446 (mem309 Elkies28.K28Z014.datum446 hm1) ⟨61863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum447 (mem309 Elkies28.K28Z014.datum447 hm2) ⟨61864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143941

namespace Row143942
local instance : Fact (Nat.Prime 775057) := ⟨Elkies28.K28Z014.datum449.prime⟩
noncomputable def split : SplitData 775057 where
  t0 := Elkies28.K28Z014.datum449.translatedRoot
  t1 := Elkies28.K28Z014.datum450.translatedRoot
  t2 := Elkies28.K28Z014.datum451.translatedRoot
  exponent := Elkies28.K28Z014.datum449.exponent
  root0 := Elkies28.K28Z014.datum449.root
  root1 := Elkies28.K28Z014.datum450.root
  root2 := Elkies28.K28Z014.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61866, by decide⟩ ⟨61867, by decide⟩ ⟨61868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143942) = [(61866, 2), (61867, 2), (61868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum449 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum450 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum451 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum449 (mem309 Elkies28.K28Z014.datum449 hm0) ⟨61866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum450 (mem309 Elkies28.K28Z014.datum450 hm1) ⟨61867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum451 (mem309 Elkies28.K28Z014.datum451 hm2) ⟨61868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143942

namespace Row143943
local instance : Fact (Nat.Prime 775079) := ⟨Elkies28.K28Z014.datum452.prime⟩
noncomputable def split : SplitData 775079 where
  t0 := Elkies28.K28Z014.datum452.translatedRoot
  t1 := Elkies28.K28Z014.datum453.translatedRoot
  t2 := Elkies28.K28Z014.datum454.translatedRoot
  exponent := Elkies28.K28Z014.datum452.exponent
  root0 := Elkies28.K28Z014.datum452.root
  root1 := Elkies28.K28Z014.datum453.root
  root2 := Elkies28.K28Z014.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61869, by decide⟩ ⟨61870, by decide⟩ ⟨61871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143943) = [(61869, 2), (61870, 2), (61871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum452 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum453 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum454 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum452 (mem309 Elkies28.K28Z014.datum452 hm0) ⟨61869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum453 (mem309 Elkies28.K28Z014.datum453 hm1) ⟨61870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum454 (mem309 Elkies28.K28Z014.datum454 hm2) ⟨61871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143943

namespace Row143944
local instance : Fact (Nat.Prime 775147) := ⟨Elkies28.K28Z014.datum458.prime⟩
noncomputable def split : SplitData 775147 where
  t0 := Elkies28.K28Z014.datum458.translatedRoot
  t1 := Elkies28.K28Z014.datum459.translatedRoot
  t2 := Elkies28.K28Z014.datum460.translatedRoot
  exponent := Elkies28.K28Z014.datum458.exponent
  root0 := Elkies28.K28Z014.datum458.root
  root1 := Elkies28.K28Z014.datum459.root
  root2 := Elkies28.K28Z014.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61875, by decide⟩ ⟨61876, by decide⟩ ⟨61877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143944) = [(61875, 2), (61876, 2), (61877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum458 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum459 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum460 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum458 (mem309 Elkies28.K28Z014.datum458 hm0) ⟨61875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum459 (mem309 Elkies28.K28Z014.datum459 hm1) ⟨61876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum460 (mem309 Elkies28.K28Z014.datum460 hm2) ⟨61877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143944

namespace Row143945
local instance : Fact (Nat.Prime 775273) := ⟨Elkies28.K28Z014.datum466.prime⟩
noncomputable def split : SplitData 775273 where
  t0 := Elkies28.K28Z014.datum466.translatedRoot
  t1 := Elkies28.K28Z014.datum467.translatedRoot
  t2 := Elkies28.K28Z014.datum468.translatedRoot
  exponent := Elkies28.K28Z014.datum466.exponent
  root0 := Elkies28.K28Z014.datum466.root
  root1 := Elkies28.K28Z014.datum467.root
  root2 := Elkies28.K28Z014.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61883, by decide⟩ ⟨61884, by decide⟩ ⟨61885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143945) = [(61883, 2), (61884, 2), (61885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum466 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum467 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum468 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum466 (mem309 Elkies28.K28Z014.datum466 hm0) ⟨61883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum467 (mem309 Elkies28.K28Z014.datum467 hm1) ⟨61884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum468 (mem309 Elkies28.K28Z014.datum468 hm2) ⟨61885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143945

namespace Row143946
local instance : Fact (Nat.Prime 775309) := ⟨Elkies28.K28Z014.datum469.prime⟩
noncomputable def split : SplitData 775309 where
  t0 := Elkies28.K28Z014.datum469.translatedRoot
  t1 := Elkies28.K28Z014.datum470.translatedRoot
  t2 := Elkies28.K28Z014.datum471.translatedRoot
  exponent := Elkies28.K28Z014.datum469.exponent
  root0 := Elkies28.K28Z014.datum469.root
  root1 := Elkies28.K28Z014.datum470.root
  root2 := Elkies28.K28Z014.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61886, by decide⟩ ⟨61887, by decide⟩ ⟨61888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143946) = [(61886, 2), (61887, 2), (61888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum469 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum470 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum471 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum469 (mem309 Elkies28.K28Z014.datum469 hm0) ⟨61886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum470 (mem309 Elkies28.K28Z014.datum470 hm1) ⟨61887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum471 (mem309 Elkies28.K28Z014.datum471 hm2) ⟨61888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143946

namespace Row143947
local instance : Fact (Nat.Prime 775361) := ⟨Elkies28.K28Z014.datum474.prime⟩
noncomputable def split : SplitData 775361 where
  t0 := Elkies28.K28Z014.datum474.translatedRoot
  t1 := Elkies28.K28Z014.datum475.translatedRoot
  t2 := Elkies28.K28Z014.datum476.translatedRoot
  exponent := Elkies28.K28Z014.datum474.exponent
  root0 := Elkies28.K28Z014.datum474.root
  root1 := Elkies28.K28Z014.datum475.root
  root2 := Elkies28.K28Z014.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61891, by decide⟩ ⟨61892, by decide⟩ ⟨61893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143947) = [(61891, 2), (61892, 2), (61893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum474 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum475 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum476 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum474 (mem309 Elkies28.K28Z014.datum474 hm0) ⟨61891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum475 (mem309 Elkies28.K28Z014.datum475 hm1) ⟨61892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum476 (mem309 Elkies28.K28Z014.datum476 hm2) ⟨61893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143947

def part000 : List (Fin 149155) := [rowFin 143848, rowFin 143849, rowFin 143850, rowFin 143851, rowFin 143852, rowFin 143853, rowFin 143854, rowFin 143855, rowFin 143856, rowFin 143857]

def part001 : List (Fin 149155) := [rowFin 143858, rowFin 143859, rowFin 143860, rowFin 143861, rowFin 143862, rowFin 143863, rowFin 143864, rowFin 143865, rowFin 143866, rowFin 143867]

def part002 : List (Fin 149155) := [rowFin 143868, rowFin 143869, rowFin 143870, rowFin 143871, rowFin 143872, rowFin 143873, rowFin 143874, rowFin 143875, rowFin 143876, rowFin 143877]

def part003 : List (Fin 149155) := [rowFin 143878, rowFin 143879, rowFin 143880, rowFin 143881, rowFin 143882, rowFin 143883, rowFin 143884, rowFin 143885, rowFin 143886, rowFin 143887]

def part004 : List (Fin 149155) := [rowFin 143888, rowFin 143889, rowFin 143890, rowFin 143891, rowFin 143892, rowFin 143893, rowFin 143894, rowFin 143895, rowFin 143896, rowFin 143897]

def part005 : List (Fin 149155) := [rowFin 143898, rowFin 143899, rowFin 143900, rowFin 143901, rowFin 143902, rowFin 143903, rowFin 143904, rowFin 143905, rowFin 143906, rowFin 143907]

def part006 : List (Fin 149155) := [rowFin 143908, rowFin 143909, rowFin 143910, rowFin 143911, rowFin 143912, rowFin 143913, rowFin 143914, rowFin 143915, rowFin 143916, rowFin 143917]

def part007 : List (Fin 149155) := [rowFin 143918, rowFin 143919, rowFin 143920, rowFin 143921, rowFin 143922, rowFin 143923, rowFin 143924, rowFin 143925, rowFin 143926, rowFin 143927]

def part008 : List (Fin 149155) := [rowFin 143928, rowFin 143929, rowFin 143930, rowFin 143931, rowFin 143932, rowFin 143933, rowFin 143934, rowFin 143935, rowFin 143936, rowFin 143937]

def part009 : List (Fin 149155) := [rowFin 143938, rowFin 143939, rowFin 143940, rowFin 143941, rowFin 143942, rowFin 143943, rowFin 143944, rowFin 143945, rowFin 143946, rowFin 143947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143848.done (And.intro Row143849.done (And.intro Row143850.done (And.intro Row143851.done (And.intro Row143852.done (And.intro Row143853.done (And.intro Row143854.done (And.intro Row143855.done (And.intro Row143856.done (Row143857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143858.done (And.intro Row143859.done (And.intro Row143860.done (And.intro Row143861.done (And.intro Row143862.done (And.intro Row143863.done (And.intro Row143864.done (And.intro Row143865.done (And.intro Row143866.done (Row143867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143868.done (And.intro Row143869.done (And.intro Row143870.done (And.intro Row143871.done (And.intro Row143872.done (And.intro Row143873.done (And.intro Row143874.done (And.intro Row143875.done (And.intro Row143876.done (Row143877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143878.done (And.intro Row143879.done (And.intro Row143880.done (And.intro Row143881.done (And.intro Row143882.done (And.intro Row143883.done (And.intro Row143884.done (And.intro Row143885.done (And.intro Row143886.done (Row143887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143888.done (And.intro Row143889.done (And.intro Row143890.done (And.intro Row143891.done (And.intro Row143892.done (And.intro Row143893.done (And.intro Row143894.done (And.intro Row143895.done (And.intro Row143896.done (Row143897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143898.done (And.intro Row143899.done (And.intro Row143900.done (And.intro Row143901.done (And.intro Row143902.done (And.intro Row143903.done (And.intro Row143904.done (And.intro Row143905.done (And.intro Row143906.done (Row143907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143908.done (And.intro Row143909.done (And.intro Row143910.done (And.intro Row143911.done (And.intro Row143912.done (And.intro Row143913.done (And.intro Row143914.done (And.intro Row143915.done (And.intro Row143916.done (Row143917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143918.done (And.intro Row143919.done (And.intro Row143920.done (And.intro Row143921.done (And.intro Row143922.done (And.intro Row143923.done (And.intro Row143924.done (And.intro Row143925.done (And.intro Row143926.done (Row143927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143928.done (And.intro Row143929.done (And.intro Row143930.done (And.intro Row143931.done (And.intro Row143932.done (And.intro Row143933.done (And.intro Row143934.done (And.intro Row143935.done (And.intro Row143936.done (Row143937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143938.done (And.intro Row143939.done (And.intro Row143940.done (And.intro Row143941.done (And.intro Row143942.done (And.intro Row143943.done (And.intro Row143944.done (And.intro Row143945.done (And.intro Row143946.done (Row143947.done)))))))))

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
end Elkies28.ScalarShards.G103
