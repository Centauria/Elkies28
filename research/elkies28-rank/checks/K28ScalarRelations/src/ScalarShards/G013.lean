import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R036
import roots.K28R037
import roots.K28R038

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G013
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem036 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C036.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem037 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C037.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem038 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C038.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row134848
local instance : Fact (Nat.Prime 73471) := ⟨Elkies28.K28R036.datum020.prime⟩
noncomputable def split : SplitData 73471 where
  t0 := Elkies28.K28R036.datum020.translatedRoot
  t1 := Elkies28.K28R036.datum021.translatedRoot
  t2 := Elkies28.K28R036.datum022.translatedRoot
  exponent := Elkies28.K28R036.datum020.exponent
  root0 := Elkies28.K28R036.datum020.root
  root1 := Elkies28.K28R036.datum021.root
  root2 := Elkies28.K28R036.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7237, by decide⟩ ⟨7238, by decide⟩ ⟨7239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134848) = [(7237, 2), (7238, 2), (7239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum020 (mem036 Elkies28.K28R036.datum020 hm0) ⟨7237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum021 (mem036 Elkies28.K28R036.datum021 hm1) ⟨7238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum022 (mem036 Elkies28.K28R036.datum022 hm2) ⟨7239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134848

namespace Row134849
local instance : Fact (Nat.Prime 73483) := ⟨Elkies28.K28R036.datum023.prime⟩
noncomputable def split : SplitData 73483 where
  t0 := Elkies28.K28R036.datum023.translatedRoot
  t1 := Elkies28.K28R036.datum024.translatedRoot
  t2 := Elkies28.K28R036.datum025.translatedRoot
  exponent := Elkies28.K28R036.datum023.exponent
  root0 := Elkies28.K28R036.datum023.root
  root1 := Elkies28.K28R036.datum024.root
  root2 := Elkies28.K28R036.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7240, by decide⟩ ⟨7241, by decide⟩ ⟨7242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134849) = [(7240, 2), (7241, 2), (7242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum023 (mem036 Elkies28.K28R036.datum023 hm0) ⟨7240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum024 (mem036 Elkies28.K28R036.datum024 hm1) ⟨7241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum025 (mem036 Elkies28.K28R036.datum025 hm2) ⟨7242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134849

namespace Row134850
local instance : Fact (Nat.Prime 73583) := ⟨Elkies28.K28R036.datum028.prime⟩
noncomputable def split : SplitData 73583 where
  t0 := Elkies28.K28R036.datum028.translatedRoot
  t1 := Elkies28.K28R036.datum029.translatedRoot
  t2 := Elkies28.K28R036.datum030.translatedRoot
  exponent := Elkies28.K28R036.datum028.exponent
  root0 := Elkies28.K28R036.datum028.root
  root1 := Elkies28.K28R036.datum029.root
  root2 := Elkies28.K28R036.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7245, by decide⟩ ⟨7246, by decide⟩ ⟨7247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134850) = [(7245, 2), (7246, 2), (7247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum028 (mem036 Elkies28.K28R036.datum028 hm0) ⟨7245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum029 (mem036 Elkies28.K28R036.datum029 hm1) ⟨7246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum030 (mem036 Elkies28.K28R036.datum030 hm2) ⟨7247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134850

namespace Row134851
local instance : Fact (Nat.Prime 73589) := ⟨Elkies28.K28R036.datum031.prime⟩
noncomputable def split : SplitData 73589 where
  t0 := Elkies28.K28R036.datum031.translatedRoot
  t1 := Elkies28.K28R036.datum032.translatedRoot
  t2 := Elkies28.K28R036.datum033.translatedRoot
  exponent := Elkies28.K28R036.datum031.exponent
  root0 := Elkies28.K28R036.datum031.root
  root1 := Elkies28.K28R036.datum032.root
  root2 := Elkies28.K28R036.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7248, by decide⟩ ⟨7249, by decide⟩ ⟨7250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134851) = [(7248, 2), (7249, 2), (7250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum031 (mem036 Elkies28.K28R036.datum031 hm0) ⟨7248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum032 (mem036 Elkies28.K28R036.datum032 hm1) ⟨7249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum033 (mem036 Elkies28.K28R036.datum033 hm2) ⟨7250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134851

namespace Row134852
local instance : Fact (Nat.Prime 73613) := ⟨Elkies28.K28R036.datum036.prime⟩
noncomputable def split : SplitData 73613 where
  t0 := Elkies28.K28R036.datum036.translatedRoot
  t1 := Elkies28.K28R036.datum037.translatedRoot
  t2 := Elkies28.K28R036.datum038.translatedRoot
  exponent := Elkies28.K28R036.datum036.exponent
  root0 := Elkies28.K28R036.datum036.root
  root1 := Elkies28.K28R036.datum037.root
  root2 := Elkies28.K28R036.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7253, by decide⟩ ⟨7254, by decide⟩ ⟨7255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134852) = [(7253, 2), (7254, 2), (7255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum036 (mem036 Elkies28.K28R036.datum036 hm0) ⟨7253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum037 (mem036 Elkies28.K28R036.datum037 hm1) ⟨7254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum038 (mem036 Elkies28.K28R036.datum038 hm2) ⟨7255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134852

namespace Row134853
local instance : Fact (Nat.Prime 73673) := ⟨Elkies28.K28R036.datum041.prime⟩
noncomputable def split : SplitData 73673 where
  t0 := Elkies28.K28R036.datum041.translatedRoot
  t1 := Elkies28.K28R036.datum042.translatedRoot
  t2 := Elkies28.K28R036.datum043.translatedRoot
  exponent := Elkies28.K28R036.datum041.exponent
  root0 := Elkies28.K28R036.datum041.root
  root1 := Elkies28.K28R036.datum042.root
  root2 := Elkies28.K28R036.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7258, by decide⟩ ⟨7259, by decide⟩ ⟨7260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134853) = [(7258, 2), (7259, 2), (7260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum041 (mem036 Elkies28.K28R036.datum041 hm0) ⟨7258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum042 (mem036 Elkies28.K28R036.datum042 hm1) ⟨7259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum043 (mem036 Elkies28.K28R036.datum043 hm2) ⟨7260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134853

namespace Row134854
local instance : Fact (Nat.Prime 73679) := ⟨Elkies28.K28R036.datum044.prime⟩
noncomputable def split : SplitData 73679 where
  t0 := Elkies28.K28R036.datum044.translatedRoot
  t1 := Elkies28.K28R036.datum045.translatedRoot
  t2 := Elkies28.K28R036.datum046.translatedRoot
  exponent := Elkies28.K28R036.datum044.exponent
  root0 := Elkies28.K28R036.datum044.root
  root1 := Elkies28.K28R036.datum045.root
  root2 := Elkies28.K28R036.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7261, by decide⟩ ⟨7262, by decide⟩ ⟨7263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134854) = [(7261, 2), (7262, 2), (7263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum044 (mem036 Elkies28.K28R036.datum044 hm0) ⟨7261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum045 (mem036 Elkies28.K28R036.datum045 hm1) ⟨7262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum046 (mem036 Elkies28.K28R036.datum046 hm2) ⟨7263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134854

namespace Row134855
local instance : Fact (Nat.Prime 73681) := ⟨Elkies28.K28R036.datum047.prime⟩
noncomputable def split : SplitData 73681 where
  t0 := Elkies28.K28R036.datum047.translatedRoot
  t1 := Elkies28.K28R036.datum048.translatedRoot
  t2 := Elkies28.K28R036.datum049.translatedRoot
  exponent := Elkies28.K28R036.datum047.exponent
  root0 := Elkies28.K28R036.datum047.root
  root1 := Elkies28.K28R036.datum048.root
  root2 := Elkies28.K28R036.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7264, by decide⟩ ⟨7265, by decide⟩ ⟨7266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134855) = [(7264, 2), (7265, 2), (7266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum047 (mem036 Elkies28.K28R036.datum047 hm0) ⟨7264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum048 (mem036 Elkies28.K28R036.datum048 hm1) ⟨7265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum049 (mem036 Elkies28.K28R036.datum049 hm2) ⟨7266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134855

namespace Row134856
local instance : Fact (Nat.Prime 73721) := ⟨Elkies28.K28R036.datum051.prime⟩
noncomputable def split : SplitData 73721 where
  t0 := Elkies28.K28R036.datum051.translatedRoot
  t1 := Elkies28.K28R036.datum052.translatedRoot
  t2 := Elkies28.K28R036.datum053.translatedRoot
  exponent := Elkies28.K28R036.datum051.exponent
  root0 := Elkies28.K28R036.datum051.root
  root1 := Elkies28.K28R036.datum052.root
  root2 := Elkies28.K28R036.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7268, by decide⟩ ⟨7269, by decide⟩ ⟨7270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134856) = [(7268, 2), (7269, 2), (7270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum051 (mem036 Elkies28.K28R036.datum051 hm0) ⟨7268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum052 (mem036 Elkies28.K28R036.datum052 hm1) ⟨7269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum053 (mem036 Elkies28.K28R036.datum053 hm2) ⟨7270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134856

namespace Row134857
local instance : Fact (Nat.Prime 73859) := ⟨Elkies28.K28R036.datum061.prime⟩
noncomputable def split : SplitData 73859 where
  t0 := Elkies28.K28R036.datum061.translatedRoot
  t1 := Elkies28.K28R036.datum062.translatedRoot
  t2 := Elkies28.K28R036.datum063.translatedRoot
  exponent := Elkies28.K28R036.datum061.exponent
  root0 := Elkies28.K28R036.datum061.root
  root1 := Elkies28.K28R036.datum062.root
  root2 := Elkies28.K28R036.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7278, by decide⟩ ⟨7279, by decide⟩ ⟨7280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134857) = [(7278, 2), (7279, 2), (7280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum061 (mem036 Elkies28.K28R036.datum061 hm0) ⟨7278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum062 (mem036 Elkies28.K28R036.datum062 hm1) ⟨7279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum063 (mem036 Elkies28.K28R036.datum063 hm2) ⟨7280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134857

namespace Row134858
local instance : Fact (Nat.Prime 73867) := ⟨Elkies28.K28R036.datum064.prime⟩
noncomputable def split : SplitData 73867 where
  t0 := Elkies28.K28R036.datum064.translatedRoot
  t1 := Elkies28.K28R036.datum065.translatedRoot
  t2 := Elkies28.K28R036.datum066.translatedRoot
  exponent := Elkies28.K28R036.datum064.exponent
  root0 := Elkies28.K28R036.datum064.root
  root1 := Elkies28.K28R036.datum065.root
  root2 := Elkies28.K28R036.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7281, by decide⟩ ⟨7282, by decide⟩ ⟨7283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134858) = [(7281, 2), (7282, 2), (7283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum064 (mem036 Elkies28.K28R036.datum064 hm0) ⟨7281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum065 (mem036 Elkies28.K28R036.datum065 hm1) ⟨7282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum066 (mem036 Elkies28.K28R036.datum066 hm2) ⟨7283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134858

namespace Row134859
local instance : Fact (Nat.Prime 73973) := ⟨Elkies28.K28R036.datum072.prime⟩
noncomputable def split : SplitData 73973 where
  t0 := Elkies28.K28R036.datum072.translatedRoot
  t1 := Elkies28.K28R036.datum073.translatedRoot
  t2 := Elkies28.K28R036.datum074.translatedRoot
  exponent := Elkies28.K28R036.datum072.exponent
  root0 := Elkies28.K28R036.datum072.root
  root1 := Elkies28.K28R036.datum073.root
  root2 := Elkies28.K28R036.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7289, by decide⟩ ⟨7290, by decide⟩ ⟨7291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134859) = [(7289, 2), (7290, 2), (7291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum072 (mem036 Elkies28.K28R036.datum072 hm0) ⟨7289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum073 (mem036 Elkies28.K28R036.datum073 hm1) ⟨7290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum074 (mem036 Elkies28.K28R036.datum074 hm2) ⟨7291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134859

namespace Row134860
local instance : Fact (Nat.Prime 74047) := ⟨Elkies28.K28R036.datum078.prime⟩
noncomputable def split : SplitData 74047 where
  t0 := Elkies28.K28R036.datum078.translatedRoot
  t1 := Elkies28.K28R036.datum079.translatedRoot
  t2 := Elkies28.K28R036.datum080.translatedRoot
  exponent := Elkies28.K28R036.datum078.exponent
  root0 := Elkies28.K28R036.datum078.root
  root1 := Elkies28.K28R036.datum079.root
  root2 := Elkies28.K28R036.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7295, by decide⟩ ⟨7296, by decide⟩ ⟨7297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134860) = [(7295, 2), (7296, 2), (7297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum078 (mem036 Elkies28.K28R036.datum078 hm0) ⟨7295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum079 (mem036 Elkies28.K28R036.datum079 hm1) ⟨7296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum080 (mem036 Elkies28.K28R036.datum080 hm2) ⟨7297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134860

namespace Row134861
local instance : Fact (Nat.Prime 74093) := ⟨Elkies28.K28R036.datum083.prime⟩
noncomputable def split : SplitData 74093 where
  t0 := Elkies28.K28R036.datum083.translatedRoot
  t1 := Elkies28.K28R036.datum084.translatedRoot
  t2 := Elkies28.K28R036.datum085.translatedRoot
  exponent := Elkies28.K28R036.datum083.exponent
  root0 := Elkies28.K28R036.datum083.root
  root1 := Elkies28.K28R036.datum084.root
  root2 := Elkies28.K28R036.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7300, by decide⟩ ⟨7301, by decide⟩ ⟨7302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134861) = [(7300, 2), (7301, 2), (7302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum083 (mem036 Elkies28.K28R036.datum083 hm0) ⟨7300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum084 (mem036 Elkies28.K28R036.datum084 hm1) ⟨7301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum085 (mem036 Elkies28.K28R036.datum085 hm2) ⟨7302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134861

namespace Row134862
local instance : Fact (Nat.Prime 74131) := ⟨Elkies28.K28R036.datum087.prime⟩
noncomputable def split : SplitData 74131 where
  t0 := Elkies28.K28R036.datum087.translatedRoot
  t1 := Elkies28.K28R036.datum088.translatedRoot
  t2 := Elkies28.K28R036.datum089.translatedRoot
  exponent := Elkies28.K28R036.datum087.exponent
  root0 := Elkies28.K28R036.datum087.root
  root1 := Elkies28.K28R036.datum088.root
  root2 := Elkies28.K28R036.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7304, by decide⟩ ⟨7305, by decide⟩ ⟨7306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134862) = [(7304, 2), (7305, 2), (7306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum087 (mem036 Elkies28.K28R036.datum087 hm0) ⟨7304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum088 (mem036 Elkies28.K28R036.datum088 hm1) ⟨7305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum089 (mem036 Elkies28.K28R036.datum089 hm2) ⟨7306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134862

namespace Row134863
local instance : Fact (Nat.Prime 74177) := ⟨Elkies28.K28R036.datum095.prime⟩
noncomputable def split : SplitData 74177 where
  t0 := Elkies28.K28R036.datum095.translatedRoot
  t1 := Elkies28.K28R036.datum096.translatedRoot
  t2 := Elkies28.K28R036.datum097.translatedRoot
  exponent := Elkies28.K28R036.datum095.exponent
  root0 := Elkies28.K28R036.datum095.root
  root1 := Elkies28.K28R036.datum096.root
  root2 := Elkies28.K28R036.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7312, by decide⟩ ⟨7313, by decide⟩ ⟨7314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134863) = [(7312, 2), (7313, 2), (7314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum095 (mem036 Elkies28.K28R036.datum095 hm0) ⟨7312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum096 (mem036 Elkies28.K28R036.datum096 hm1) ⟨7313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum097 (mem036 Elkies28.K28R036.datum097 hm2) ⟨7314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134863

namespace Row134864
local instance : Fact (Nat.Prime 74197) := ⟨Elkies28.K28R036.datum099.prime⟩
noncomputable def split : SplitData 74197 where
  t0 := Elkies28.K28R036.datum099.translatedRoot
  t1 := Elkies28.K28R036.datum100.translatedRoot
  t2 := Elkies28.K28R036.datum101.translatedRoot
  exponent := Elkies28.K28R036.datum099.exponent
  root0 := Elkies28.K28R036.datum099.root
  root1 := Elkies28.K28R036.datum100.root
  root2 := Elkies28.K28R036.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7316, by decide⟩ ⟨7317, by decide⟩ ⟨7318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134864) = [(7316, 2), (7317, 2), (7318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum099 (mem036 Elkies28.K28R036.datum099 hm0) ⟨7316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum100 (mem036 Elkies28.K28R036.datum100 hm1) ⟨7317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum101 (mem036 Elkies28.K28R036.datum101 hm2) ⟨7318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134864

namespace Row134865
local instance : Fact (Nat.Prime 74363) := ⟨Elkies28.K28R036.datum111.prime⟩
noncomputable def split : SplitData 74363 where
  t0 := Elkies28.K28R036.datum111.translatedRoot
  t1 := Elkies28.K28R036.datum112.translatedRoot
  t2 := Elkies28.K28R036.datum113.translatedRoot
  exponent := Elkies28.K28R036.datum111.exponent
  root0 := Elkies28.K28R036.datum111.root
  root1 := Elkies28.K28R036.datum112.root
  root2 := Elkies28.K28R036.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7328, by decide⟩ ⟨7329, by decide⟩ ⟨7330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134865) = [(7328, 2), (7329, 2), (7330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum111 (mem036 Elkies28.K28R036.datum111 hm0) ⟨7328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum112 (mem036 Elkies28.K28R036.datum112 hm1) ⟨7329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum113 (mem036 Elkies28.K28R036.datum113 hm2) ⟨7330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134865

namespace Row134866
local instance : Fact (Nat.Prime 74383) := ⟨Elkies28.K28R036.datum114.prime⟩
noncomputable def split : SplitData 74383 where
  t0 := Elkies28.K28R036.datum114.translatedRoot
  t1 := Elkies28.K28R036.datum115.translatedRoot
  t2 := Elkies28.K28R036.datum116.translatedRoot
  exponent := Elkies28.K28R036.datum114.exponent
  root0 := Elkies28.K28R036.datum114.root
  root1 := Elkies28.K28R036.datum115.root
  root2 := Elkies28.K28R036.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7331, by decide⟩ ⟨7332, by decide⟩ ⟨7333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134866) = [(7331, 2), (7332, 2), (7333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum114 (mem036 Elkies28.K28R036.datum114 hm0) ⟨7331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum115 (mem036 Elkies28.K28R036.datum115 hm1) ⟨7332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum116 (mem036 Elkies28.K28R036.datum116 hm2) ⟨7333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134866

namespace Row134867
local instance : Fact (Nat.Prime 74413) := ⟨Elkies28.K28R036.datum118.prime⟩
noncomputable def split : SplitData 74413 where
  t0 := Elkies28.K28R036.datum118.translatedRoot
  t1 := Elkies28.K28R036.datum119.translatedRoot
  t2 := Elkies28.K28R036.datum120.translatedRoot
  exponent := Elkies28.K28R036.datum118.exponent
  root0 := Elkies28.K28R036.datum118.root
  root1 := Elkies28.K28R036.datum119.root
  root2 := Elkies28.K28R036.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7335, by decide⟩ ⟨7336, by decide⟩ ⟨7337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134867) = [(7335, 2), (7336, 2), (7337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum118 (mem036 Elkies28.K28R036.datum118 hm0) ⟨7335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum119 (mem036 Elkies28.K28R036.datum119 hm1) ⟨7336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum120 (mem036 Elkies28.K28R036.datum120 hm2) ⟨7337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134867

namespace Row134868
local instance : Fact (Nat.Prime 74441) := ⟨Elkies28.K28R036.datum122.prime⟩
noncomputable def split : SplitData 74441 where
  t0 := Elkies28.K28R036.datum122.translatedRoot
  t1 := Elkies28.K28R036.datum123.translatedRoot
  t2 := Elkies28.K28R036.datum124.translatedRoot
  exponent := Elkies28.K28R036.datum122.exponent
  root0 := Elkies28.K28R036.datum122.root
  root1 := Elkies28.K28R036.datum123.root
  root2 := Elkies28.K28R036.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7339, by decide⟩ ⟨7340, by decide⟩ ⟨7341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134868) = [(7339, 2), (7340, 2), (7341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum122 (mem036 Elkies28.K28R036.datum122 hm0) ⟨7339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum123 (mem036 Elkies28.K28R036.datum123 hm1) ⟨7340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum124 (mem036 Elkies28.K28R036.datum124 hm2) ⟨7341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134868

namespace Row134869
local instance : Fact (Nat.Prime 74449) := ⟨Elkies28.K28R036.datum125.prime⟩
noncomputable def split : SplitData 74449 where
  t0 := Elkies28.K28R036.datum125.translatedRoot
  t1 := Elkies28.K28R036.datum126.translatedRoot
  t2 := Elkies28.K28R036.datum127.translatedRoot
  exponent := Elkies28.K28R036.datum125.exponent
  root0 := Elkies28.K28R036.datum125.root
  root1 := Elkies28.K28R036.datum126.root
  root2 := Elkies28.K28R036.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7342, by decide⟩ ⟨7343, by decide⟩ ⟨7344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134869) = [(7342, 2), (7343, 2), (7344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum125 (mem036 Elkies28.K28R036.datum125 hm0) ⟨7342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum126 (mem036 Elkies28.K28R036.datum126 hm1) ⟨7343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum127 (mem036 Elkies28.K28R036.datum127 hm2) ⟨7344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134869

namespace Row134870
local instance : Fact (Nat.Prime 74471) := ⟨Elkies28.K28R036.datum129.prime⟩
noncomputable def split : SplitData 74471 where
  t0 := Elkies28.K28R036.datum129.translatedRoot
  t1 := Elkies28.K28R036.datum130.translatedRoot
  t2 := Elkies28.K28R036.datum131.translatedRoot
  exponent := Elkies28.K28R036.datum129.exponent
  root0 := Elkies28.K28R036.datum129.root
  root1 := Elkies28.K28R036.datum130.root
  root2 := Elkies28.K28R036.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7346, by decide⟩ ⟨7347, by decide⟩ ⟨7348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134870) = [(7346, 2), (7347, 2), (7348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum129 (mem036 Elkies28.K28R036.datum129 hm0) ⟨7346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum130 (mem036 Elkies28.K28R036.datum130 hm1) ⟨7347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum131 (mem036 Elkies28.K28R036.datum131 hm2) ⟨7348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134870

namespace Row134871
local instance : Fact (Nat.Prime 74531) := ⟨Elkies28.K28R036.datum134.prime⟩
noncomputable def split : SplitData 74531 where
  t0 := Elkies28.K28R036.datum134.translatedRoot
  t1 := Elkies28.K28R036.datum135.translatedRoot
  t2 := Elkies28.K28R036.datum136.translatedRoot
  exponent := Elkies28.K28R036.datum134.exponent
  root0 := Elkies28.K28R036.datum134.root
  root1 := Elkies28.K28R036.datum135.root
  root2 := Elkies28.K28R036.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7351, by decide⟩ ⟨7352, by decide⟩ ⟨7353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134871) = [(7351, 2), (7352, 2), (7353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum134 (mem036 Elkies28.K28R036.datum134 hm0) ⟨7351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum135 (mem036 Elkies28.K28R036.datum135 hm1) ⟨7352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum136 (mem036 Elkies28.K28R036.datum136 hm2) ⟨7353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134871

namespace Row134872
local instance : Fact (Nat.Prime 74707) := ⟨Elkies28.K28R036.datum146.prime⟩
noncomputable def split : SplitData 74707 where
  t0 := Elkies28.K28R036.datum146.translatedRoot
  t1 := Elkies28.K28R036.datum147.translatedRoot
  t2 := Elkies28.K28R036.datum148.translatedRoot
  exponent := Elkies28.K28R036.datum146.exponent
  root0 := Elkies28.K28R036.datum146.root
  root1 := Elkies28.K28R036.datum147.root
  root2 := Elkies28.K28R036.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7363, by decide⟩ ⟨7364, by decide⟩ ⟨7365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134872) = [(7363, 2), (7364, 2), (7365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum146 (mem036 Elkies28.K28R036.datum146 hm0) ⟨7363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum147 (mem036 Elkies28.K28R036.datum147 hm1) ⟨7364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum148 (mem036 Elkies28.K28R036.datum148 hm2) ⟨7365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134872

namespace Row134873
local instance : Fact (Nat.Prime 74731) := ⟨Elkies28.K28R036.datum151.prime⟩
noncomputable def split : SplitData 74731 where
  t0 := Elkies28.K28R036.datum151.translatedRoot
  t1 := Elkies28.K28R036.datum152.translatedRoot
  t2 := Elkies28.K28R036.datum153.translatedRoot
  exponent := Elkies28.K28R036.datum151.exponent
  root0 := Elkies28.K28R036.datum151.root
  root1 := Elkies28.K28R036.datum152.root
  root2 := Elkies28.K28R036.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7368, by decide⟩ ⟨7369, by decide⟩ ⟨7370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134873) = [(7368, 2), (7369, 2), (7370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum151 (mem036 Elkies28.K28R036.datum151 hm0) ⟨7368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum152 (mem036 Elkies28.K28R036.datum152 hm1) ⟨7369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum153 (mem036 Elkies28.K28R036.datum153 hm2) ⟨7370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134873

namespace Row134874
local instance : Fact (Nat.Prime 74759) := ⟨Elkies28.K28R036.datum155.prime⟩
noncomputable def split : SplitData 74759 where
  t0 := Elkies28.K28R036.datum155.translatedRoot
  t1 := Elkies28.K28R036.datum156.translatedRoot
  t2 := Elkies28.K28R036.datum157.translatedRoot
  exponent := Elkies28.K28R036.datum155.exponent
  root0 := Elkies28.K28R036.datum155.root
  root1 := Elkies28.K28R036.datum156.root
  root2 := Elkies28.K28R036.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7372, by decide⟩ ⟨7373, by decide⟩ ⟨7374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134874) = [(7372, 2), (7373, 2), (7374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum155 (mem036 Elkies28.K28R036.datum155 hm0) ⟨7372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum156 (mem036 Elkies28.K28R036.datum156 hm1) ⟨7373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum157 (mem036 Elkies28.K28R036.datum157 hm2) ⟨7374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134874

namespace Row134875
local instance : Fact (Nat.Prime 74779) := ⟨Elkies28.K28R036.datum159.prime⟩
noncomputable def split : SplitData 74779 where
  t0 := Elkies28.K28R036.datum159.translatedRoot
  t1 := Elkies28.K28R036.datum160.translatedRoot
  t2 := Elkies28.K28R036.datum161.translatedRoot
  exponent := Elkies28.K28R036.datum159.exponent
  root0 := Elkies28.K28R036.datum159.root
  root1 := Elkies28.K28R036.datum160.root
  root2 := Elkies28.K28R036.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7376, by decide⟩ ⟨7377, by decide⟩ ⟨7378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134875) = [(7376, 2), (7377, 2), (7378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum159 (mem036 Elkies28.K28R036.datum159 hm0) ⟨7376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum160 (mem036 Elkies28.K28R036.datum160 hm1) ⟨7377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum161 (mem036 Elkies28.K28R036.datum161 hm2) ⟨7378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134875

namespace Row134876
local instance : Fact (Nat.Prime 74821) := ⟨Elkies28.K28R036.datum162.prime⟩
noncomputable def split : SplitData 74821 where
  t0 := Elkies28.K28R036.datum162.translatedRoot
  t1 := Elkies28.K28R036.datum163.translatedRoot
  t2 := Elkies28.K28R036.datum164.translatedRoot
  exponent := Elkies28.K28R036.datum162.exponent
  root0 := Elkies28.K28R036.datum162.root
  root1 := Elkies28.K28R036.datum163.root
  root2 := Elkies28.K28R036.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7379, by decide⟩ ⟨7380, by decide⟩ ⟨7381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134876) = [(7379, 2), (7380, 2), (7381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum162 (mem036 Elkies28.K28R036.datum162 hm0) ⟨7379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum163 (mem036 Elkies28.K28R036.datum163 hm1) ⟨7380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum164 (mem036 Elkies28.K28R036.datum164 hm2) ⟨7381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134876

namespace Row134877
local instance : Fact (Nat.Prime 74873) := ⟨Elkies28.K28R036.datum167.prime⟩
noncomputable def split : SplitData 74873 where
  t0 := Elkies28.K28R036.datum167.translatedRoot
  t1 := Elkies28.K28R036.datum168.translatedRoot
  t2 := Elkies28.K28R036.datum169.translatedRoot
  exponent := Elkies28.K28R036.datum167.exponent
  root0 := Elkies28.K28R036.datum167.root
  root1 := Elkies28.K28R036.datum168.root
  root2 := Elkies28.K28R036.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7384, by decide⟩ ⟨7385, by decide⟩ ⟨7386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134877) = [(7384, 2), (7385, 2), (7386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum167 (mem036 Elkies28.K28R036.datum167 hm0) ⟨7384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum168 (mem036 Elkies28.K28R036.datum168 hm1) ⟨7385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum169 (mem036 Elkies28.K28R036.datum169 hm2) ⟨7386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134877

namespace Row134878
local instance : Fact (Nat.Prime 74941) := ⟨Elkies28.K28R036.datum174.prime⟩
noncomputable def split : SplitData 74941 where
  t0 := Elkies28.K28R036.datum174.translatedRoot
  t1 := Elkies28.K28R036.datum175.translatedRoot
  t2 := Elkies28.K28R036.datum176.translatedRoot
  exponent := Elkies28.K28R036.datum174.exponent
  root0 := Elkies28.K28R036.datum174.root
  root1 := Elkies28.K28R036.datum175.root
  root2 := Elkies28.K28R036.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7391, by decide⟩ ⟨7392, by decide⟩ ⟨7393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134878) = [(7391, 2), (7392, 2), (7393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum174 (mem036 Elkies28.K28R036.datum174 hm0) ⟨7391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum175 (mem036 Elkies28.K28R036.datum175 hm1) ⟨7392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum176 (mem036 Elkies28.K28R036.datum176 hm2) ⟨7393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134878

namespace Row134879
local instance : Fact (Nat.Prime 75037) := ⟨Elkies28.K28R036.datum181.prime⟩
noncomputable def split : SplitData 75037 where
  t0 := Elkies28.K28R036.datum181.translatedRoot
  t1 := Elkies28.K28R036.datum182.translatedRoot
  t2 := Elkies28.K28R036.datum183.translatedRoot
  exponent := Elkies28.K28R036.datum181.exponent
  root0 := Elkies28.K28R036.datum181.root
  root1 := Elkies28.K28R036.datum182.root
  root2 := Elkies28.K28R036.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7398, by decide⟩ ⟨7399, by decide⟩ ⟨7400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134879) = [(7398, 2), (7399, 2), (7400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum181 (mem036 Elkies28.K28R036.datum181 hm0) ⟨7398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum182 (mem036 Elkies28.K28R036.datum182 hm1) ⟨7399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum183 (mem037 Elkies28.K28R036.datum183 hm2) ⟨7400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134879

namespace Row134880
local instance : Fact (Nat.Prime 75079) := ⟨Elkies28.K28R036.datum185.prime⟩
noncomputable def split : SplitData 75079 where
  t0 := Elkies28.K28R036.datum185.translatedRoot
  t1 := Elkies28.K28R036.datum186.translatedRoot
  t2 := Elkies28.K28R036.datum187.translatedRoot
  exponent := Elkies28.K28R036.datum185.exponent
  root0 := Elkies28.K28R036.datum185.root
  root1 := Elkies28.K28R036.datum186.root
  root2 := Elkies28.K28R036.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7402, by decide⟩ ⟨7403, by decide⟩ ⟨7404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134880) = [(7402, 2), (7403, 2), (7404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum185 (mem037 Elkies28.K28R036.datum185 hm0) ⟨7402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum186 (mem037 Elkies28.K28R036.datum186 hm1) ⟨7403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum187 (mem037 Elkies28.K28R036.datum187 hm2) ⟨7404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134880

namespace Row134881
local instance : Fact (Nat.Prime 75161) := ⟨Elkies28.K28R036.datum190.prime⟩
noncomputable def split : SplitData 75161 where
  t0 := Elkies28.K28R036.datum190.translatedRoot
  t1 := Elkies28.K28R036.datum191.translatedRoot
  t2 := Elkies28.K28R036.datum192.translatedRoot
  exponent := Elkies28.K28R036.datum190.exponent
  root0 := Elkies28.K28R036.datum190.root
  root1 := Elkies28.K28R036.datum191.root
  root2 := Elkies28.K28R036.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7407, by decide⟩ ⟨7408, by decide⟩ ⟨7409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134881) = [(7407, 2), (7408, 2), (7409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum190 (mem037 Elkies28.K28R036.datum190 hm0) ⟨7407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum191 (mem037 Elkies28.K28R036.datum191 hm1) ⟨7408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum192 (mem037 Elkies28.K28R036.datum192 hm2) ⟨7409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134881

namespace Row134882
local instance : Fact (Nat.Prime 75169) := ⟨Elkies28.K28R036.datum194.prime⟩
noncomputable def split : SplitData 75169 where
  t0 := Elkies28.K28R036.datum194.translatedRoot
  t1 := Elkies28.K28R036.datum195.translatedRoot
  t2 := Elkies28.K28R036.datum196.translatedRoot
  exponent := Elkies28.K28R036.datum194.exponent
  root0 := Elkies28.K28R036.datum194.root
  root1 := Elkies28.K28R036.datum195.root
  root2 := Elkies28.K28R036.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7411, by decide⟩ ⟨7412, by decide⟩ ⟨7413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134882) = [(7411, 2), (7412, 2), (7413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum194 (mem037 Elkies28.K28R036.datum194 hm0) ⟨7411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum195 (mem037 Elkies28.K28R036.datum195 hm1) ⟨7412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum196 (mem037 Elkies28.K28R036.datum196 hm2) ⟨7413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134882

namespace Row134883
local instance : Fact (Nat.Prime 75209) := ⟨Elkies28.K28R036.datum199.prime⟩
noncomputable def split : SplitData 75209 where
  t0 := Elkies28.K28R036.datum199.translatedRoot
  t1 := Elkies28.K28R037.datum000.translatedRoot
  t2 := Elkies28.K28R037.datum001.translatedRoot
  exponent := Elkies28.K28R036.datum199.exponent
  root0 := Elkies28.K28R036.datum199.root
  root1 := Elkies28.K28R037.datum000.root
  root2 := Elkies28.K28R037.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7416, by decide⟩ ⟨7417, by decide⟩ ⟨7418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134883) = [(7416, 2), (7417, 2), (7418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum199 (mem037 Elkies28.K28R036.datum199 hm0) ⟨7416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum000 (mem037 Elkies28.K28R037.datum000 hm1) ⟨7417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum001 (mem037 Elkies28.K28R037.datum001 hm2) ⟨7418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134883

namespace Row134884
local instance : Fact (Nat.Prime 75323) := ⟨Elkies28.K28R037.datum008.prime⟩
noncomputable def split : SplitData 75323 where
  t0 := Elkies28.K28R037.datum008.translatedRoot
  t1 := Elkies28.K28R037.datum009.translatedRoot
  t2 := Elkies28.K28R037.datum010.translatedRoot
  exponent := Elkies28.K28R037.datum008.exponent
  root0 := Elkies28.K28R037.datum008.root
  root1 := Elkies28.K28R037.datum009.root
  root2 := Elkies28.K28R037.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7425, by decide⟩ ⟨7426, by decide⟩ ⟨7427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134884) = [(7425, 2), (7426, 2), (7427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum008 (mem037 Elkies28.K28R037.datum008 hm0) ⟨7425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum009 (mem037 Elkies28.K28R037.datum009 hm1) ⟨7426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum010 (mem037 Elkies28.K28R037.datum010 hm2) ⟨7427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134884

namespace Row134885
local instance : Fact (Nat.Prime 75403) := ⟨Elkies28.K28R037.datum017.prime⟩
noncomputable def split : SplitData 75403 where
  t0 := Elkies28.K28R037.datum017.translatedRoot
  t1 := Elkies28.K28R037.datum018.translatedRoot
  t2 := Elkies28.K28R037.datum019.translatedRoot
  exponent := Elkies28.K28R037.datum017.exponent
  root0 := Elkies28.K28R037.datum017.root
  root1 := Elkies28.K28R037.datum018.root
  root2 := Elkies28.K28R037.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7434, by decide⟩ ⟨7435, by decide⟩ ⟨7436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134885) = [(7434, 2), (7435, 2), (7436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum017 (mem037 Elkies28.K28R037.datum017 hm0) ⟨7434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum018 (mem037 Elkies28.K28R037.datum018 hm1) ⟨7435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum019 (mem037 Elkies28.K28R037.datum019 hm2) ⟨7436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134885

namespace Row134886
local instance : Fact (Nat.Prime 75431) := ⟨Elkies28.K28R037.datum020.prime⟩
noncomputable def split : SplitData 75431 where
  t0 := Elkies28.K28R037.datum020.translatedRoot
  t1 := Elkies28.K28R037.datum021.translatedRoot
  t2 := Elkies28.K28R037.datum022.translatedRoot
  exponent := Elkies28.K28R037.datum020.exponent
  root0 := Elkies28.K28R037.datum020.root
  root1 := Elkies28.K28R037.datum021.root
  root2 := Elkies28.K28R037.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7437, by decide⟩ ⟨7438, by decide⟩ ⟨7439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134886) = [(7437, 2), (7438, 2), (7439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum020 (mem037 Elkies28.K28R037.datum020 hm0) ⟨7437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum021 (mem037 Elkies28.K28R037.datum021 hm1) ⟨7438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum022 (mem037 Elkies28.K28R037.datum022 hm2) ⟨7439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134886

namespace Row134887
local instance : Fact (Nat.Prime 75437) := ⟨Elkies28.K28R037.datum023.prime⟩
noncomputable def split : SplitData 75437 where
  t0 := Elkies28.K28R037.datum023.translatedRoot
  t1 := Elkies28.K28R037.datum024.translatedRoot
  t2 := Elkies28.K28R037.datum025.translatedRoot
  exponent := Elkies28.K28R037.datum023.exponent
  root0 := Elkies28.K28R037.datum023.root
  root1 := Elkies28.K28R037.datum024.root
  root2 := Elkies28.K28R037.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7440, by decide⟩ ⟨7441, by decide⟩ ⟨7442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134887) = [(7440, 2), (7441, 2), (7442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum023 (mem037 Elkies28.K28R037.datum023 hm0) ⟨7440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum024 (mem037 Elkies28.K28R037.datum024 hm1) ⟨7441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum025 (mem037 Elkies28.K28R037.datum025 hm2) ⟨7442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134887

namespace Row134888
local instance : Fact (Nat.Prime 75503) := ⟨Elkies28.K28R037.datum026.prime⟩
noncomputable def split : SplitData 75503 where
  t0 := Elkies28.K28R037.datum026.translatedRoot
  t1 := Elkies28.K28R037.datum027.translatedRoot
  t2 := Elkies28.K28R037.datum028.translatedRoot
  exponent := Elkies28.K28R037.datum026.exponent
  root0 := Elkies28.K28R037.datum026.root
  root1 := Elkies28.K28R037.datum027.root
  root2 := Elkies28.K28R037.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7443, by decide⟩ ⟨7444, by decide⟩ ⟨7445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134888) = [(7443, 2), (7444, 2), (7445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum026 (mem037 Elkies28.K28R037.datum026 hm0) ⟨7443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum027 (mem037 Elkies28.K28R037.datum027 hm1) ⟨7444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum028 (mem037 Elkies28.K28R037.datum028 hm2) ⟨7445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134888

namespace Row134889
local instance : Fact (Nat.Prime 75553) := ⟨Elkies28.K28R037.datum032.prime⟩
noncomputable def split : SplitData 75553 where
  t0 := Elkies28.K28R037.datum032.translatedRoot
  t1 := Elkies28.K28R037.datum033.translatedRoot
  t2 := Elkies28.K28R037.datum034.translatedRoot
  exponent := Elkies28.K28R037.datum032.exponent
  root0 := Elkies28.K28R037.datum032.root
  root1 := Elkies28.K28R037.datum033.root
  root2 := Elkies28.K28R037.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7449, by decide⟩ ⟨7450, by decide⟩ ⟨7451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134889) = [(7449, 2), (7450, 2), (7451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum032 (mem037 Elkies28.K28R037.datum032 hm0) ⟨7449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum033 (mem037 Elkies28.K28R037.datum033 hm1) ⟨7450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum034 (mem037 Elkies28.K28R037.datum034 hm2) ⟨7451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134889

namespace Row134890
local instance : Fact (Nat.Prime 75659) := ⟨Elkies28.K28R037.datum041.prime⟩
noncomputable def split : SplitData 75659 where
  t0 := Elkies28.K28R037.datum041.translatedRoot
  t1 := Elkies28.K28R037.datum042.translatedRoot
  t2 := Elkies28.K28R037.datum043.translatedRoot
  exponent := Elkies28.K28R037.datum041.exponent
  root0 := Elkies28.K28R037.datum041.root
  root1 := Elkies28.K28R037.datum042.root
  root2 := Elkies28.K28R037.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7458, by decide⟩ ⟨7459, by decide⟩ ⟨7460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134890) = [(7458, 2), (7459, 2), (7460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum041 (mem037 Elkies28.K28R037.datum041 hm0) ⟨7458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum042 (mem037 Elkies28.K28R037.datum042 hm1) ⟨7459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum043 (mem037 Elkies28.K28R037.datum043 hm2) ⟨7460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134890

namespace Row134891
local instance : Fact (Nat.Prime 75707) := ⟨Elkies28.K28R037.datum046.prime⟩
noncomputable def split : SplitData 75707 where
  t0 := Elkies28.K28R037.datum046.translatedRoot
  t1 := Elkies28.K28R037.datum047.translatedRoot
  t2 := Elkies28.K28R037.datum048.translatedRoot
  exponent := Elkies28.K28R037.datum046.exponent
  root0 := Elkies28.K28R037.datum046.root
  root1 := Elkies28.K28R037.datum047.root
  root2 := Elkies28.K28R037.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7463, by decide⟩ ⟨7464, by decide⟩ ⟨7465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134891) = [(7463, 2), (7464, 2), (7465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum046 (mem037 Elkies28.K28R037.datum046 hm0) ⟨7463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum047 (mem037 Elkies28.K28R037.datum047 hm1) ⟨7464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum048 (mem037 Elkies28.K28R037.datum048 hm2) ⟨7465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134891

namespace Row134892
local instance : Fact (Nat.Prime 75721) := ⟨Elkies28.K28R037.datum050.prime⟩
noncomputable def split : SplitData 75721 where
  t0 := Elkies28.K28R037.datum050.translatedRoot
  t1 := Elkies28.K28R037.datum051.translatedRoot
  t2 := Elkies28.K28R037.datum052.translatedRoot
  exponent := Elkies28.K28R037.datum050.exponent
  root0 := Elkies28.K28R037.datum050.root
  root1 := Elkies28.K28R037.datum051.root
  root2 := Elkies28.K28R037.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7467, by decide⟩ ⟨7468, by decide⟩ ⟨7469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134892) = [(7467, 2), (7468, 2), (7469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum050 (mem037 Elkies28.K28R037.datum050 hm0) ⟨7467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum051 (mem037 Elkies28.K28R037.datum051 hm1) ⟨7468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum052 (mem037 Elkies28.K28R037.datum052 hm2) ⟨7469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134892

namespace Row134893
local instance : Fact (Nat.Prime 75821) := ⟨Elkies28.K28R037.datum061.prime⟩
noncomputable def split : SplitData 75821 where
  t0 := Elkies28.K28R037.datum061.translatedRoot
  t1 := Elkies28.K28R037.datum062.translatedRoot
  t2 := Elkies28.K28R037.datum063.translatedRoot
  exponent := Elkies28.K28R037.datum061.exponent
  root0 := Elkies28.K28R037.datum061.root
  root1 := Elkies28.K28R037.datum062.root
  root2 := Elkies28.K28R037.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7478, by decide⟩ ⟨7479, by decide⟩ ⟨7480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134893) = [(7478, 2), (7479, 2), (7480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum061 (mem037 Elkies28.K28R037.datum061 hm0) ⟨7478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum062 (mem037 Elkies28.K28R037.datum062 hm1) ⟨7479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum063 (mem037 Elkies28.K28R037.datum063 hm2) ⟨7480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134893

namespace Row134894
local instance : Fact (Nat.Prime 75913) := ⟨Elkies28.K28R037.datum067.prime⟩
noncomputable def split : SplitData 75913 where
  t0 := Elkies28.K28R037.datum067.translatedRoot
  t1 := Elkies28.K28R037.datum068.translatedRoot
  t2 := Elkies28.K28R037.datum069.translatedRoot
  exponent := Elkies28.K28R037.datum067.exponent
  root0 := Elkies28.K28R037.datum067.root
  root1 := Elkies28.K28R037.datum068.root
  root2 := Elkies28.K28R037.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7484, by decide⟩ ⟨7485, by decide⟩ ⟨7486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134894) = [(7484, 2), (7485, 2), (7486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum067 (mem037 Elkies28.K28R037.datum067 hm0) ⟨7484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum068 (mem037 Elkies28.K28R037.datum068 hm1) ⟨7485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum069 (mem037 Elkies28.K28R037.datum069 hm2) ⟨7486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134894

namespace Row134895
local instance : Fact (Nat.Prime 75989) := ⟨Elkies28.K28R037.datum071.prime⟩
noncomputable def split : SplitData 75989 where
  t0 := Elkies28.K28R037.datum071.translatedRoot
  t1 := Elkies28.K28R037.datum072.translatedRoot
  t2 := Elkies28.K28R037.datum073.translatedRoot
  exponent := Elkies28.K28R037.datum071.exponent
  root0 := Elkies28.K28R037.datum071.root
  root1 := Elkies28.K28R037.datum072.root
  root2 := Elkies28.K28R037.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7488, by decide⟩ ⟨7489, by decide⟩ ⟨7490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134895) = [(7488, 2), (7489, 2), (7490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum071 (mem037 Elkies28.K28R037.datum071 hm0) ⟨7488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum072 (mem037 Elkies28.K28R037.datum072 hm1) ⟨7489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum073 (mem037 Elkies28.K28R037.datum073 hm2) ⟨7490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134895

namespace Row134896
local instance : Fact (Nat.Prime 76001) := ⟨Elkies28.K28R037.datum075.prime⟩
noncomputable def split : SplitData 76001 where
  t0 := Elkies28.K28R037.datum075.translatedRoot
  t1 := Elkies28.K28R037.datum076.translatedRoot
  t2 := Elkies28.K28R037.datum077.translatedRoot
  exponent := Elkies28.K28R037.datum075.exponent
  root0 := Elkies28.K28R037.datum075.root
  root1 := Elkies28.K28R037.datum076.root
  root2 := Elkies28.K28R037.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7492, by decide⟩ ⟨7493, by decide⟩ ⟨7494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134896) = [(7492, 2), (7493, 2), (7494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum075 (mem037 Elkies28.K28R037.datum075 hm0) ⟨7492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum076 (mem037 Elkies28.K28R037.datum076 hm1) ⟨7493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum077 (mem037 Elkies28.K28R037.datum077 hm2) ⟨7494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134896

namespace Row134897
local instance : Fact (Nat.Prime 76079) := ⟨Elkies28.K28R037.datum079.prime⟩
noncomputable def split : SplitData 76079 where
  t0 := Elkies28.K28R037.datum079.translatedRoot
  t1 := Elkies28.K28R037.datum080.translatedRoot
  t2 := Elkies28.K28R037.datum081.translatedRoot
  exponent := Elkies28.K28R037.datum079.exponent
  root0 := Elkies28.K28R037.datum079.root
  root1 := Elkies28.K28R037.datum080.root
  root2 := Elkies28.K28R037.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7496, by decide⟩ ⟨7497, by decide⟩ ⟨7498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134897) = [(7496, 2), (7497, 2), (7498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum079 (mem037 Elkies28.K28R037.datum079 hm0) ⟨7496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum080 (mem037 Elkies28.K28R037.datum080 hm1) ⟨7497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum081 (mem037 Elkies28.K28R037.datum081 hm2) ⟨7498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134897

namespace Row134898
local instance : Fact (Nat.Prime 76099) := ⟨Elkies28.K28R037.datum083.prime⟩
noncomputable def split : SplitData 76099 where
  t0 := Elkies28.K28R037.datum083.translatedRoot
  t1 := Elkies28.K28R037.datum084.translatedRoot
  t2 := Elkies28.K28R037.datum085.translatedRoot
  exponent := Elkies28.K28R037.datum083.exponent
  root0 := Elkies28.K28R037.datum083.root
  root1 := Elkies28.K28R037.datum084.root
  root2 := Elkies28.K28R037.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7500, by decide⟩ ⟨7501, by decide⟩ ⟨7502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134898) = [(7500, 2), (7501, 2), (7502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum083 (mem037 Elkies28.K28R037.datum083 hm0) ⟨7500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum084 (mem037 Elkies28.K28R037.datum084 hm1) ⟨7501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum085 (mem037 Elkies28.K28R037.datum085 hm2) ⟨7502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134898

namespace Row134899
local instance : Fact (Nat.Prime 76157) := ⟨Elkies28.K28R037.datum089.prime⟩
noncomputable def split : SplitData 76157 where
  t0 := Elkies28.K28R037.datum089.translatedRoot
  t1 := Elkies28.K28R037.datum090.translatedRoot
  t2 := Elkies28.K28R037.datum091.translatedRoot
  exponent := Elkies28.K28R037.datum089.exponent
  root0 := Elkies28.K28R037.datum089.root
  root1 := Elkies28.K28R037.datum090.root
  root2 := Elkies28.K28R037.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7506, by decide⟩ ⟨7507, by decide⟩ ⟨7508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134899) = [(7506, 2), (7507, 2), (7508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum089 (mem037 Elkies28.K28R037.datum089 hm0) ⟨7506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum090 (mem037 Elkies28.K28R037.datum090 hm1) ⟨7507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum091 (mem037 Elkies28.K28R037.datum091 hm2) ⟨7508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134899

namespace Row134900
local instance : Fact (Nat.Prime 76259) := ⟨Elkies28.K28R037.datum097.prime⟩
noncomputable def split : SplitData 76259 where
  t0 := Elkies28.K28R037.datum097.translatedRoot
  t1 := Elkies28.K28R037.datum098.translatedRoot
  t2 := Elkies28.K28R037.datum099.translatedRoot
  exponent := Elkies28.K28R037.datum097.exponent
  root0 := Elkies28.K28R037.datum097.root
  root1 := Elkies28.K28R037.datum098.root
  root2 := Elkies28.K28R037.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7514, by decide⟩ ⟨7515, by decide⟩ ⟨7516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134900) = [(7514, 2), (7515, 2), (7516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum097 (mem037 Elkies28.K28R037.datum097 hm0) ⟨7514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum098 (mem037 Elkies28.K28R037.datum098 hm1) ⟨7515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum099 (mem037 Elkies28.K28R037.datum099 hm2) ⟨7516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134900

namespace Row134901
local instance : Fact (Nat.Prime 76261) := ⟨Elkies28.K28R037.datum100.prime⟩
noncomputable def split : SplitData 76261 where
  t0 := Elkies28.K28R037.datum100.translatedRoot
  t1 := Elkies28.K28R037.datum101.translatedRoot
  t2 := Elkies28.K28R037.datum102.translatedRoot
  exponent := Elkies28.K28R037.datum100.exponent
  root0 := Elkies28.K28R037.datum100.root
  root1 := Elkies28.K28R037.datum101.root
  root2 := Elkies28.K28R037.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7517, by decide⟩ ⟨7518, by decide⟩ ⟨7519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134901) = [(7517, 2), (7518, 2), (7519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum100 (mem037 Elkies28.K28R037.datum100 hm0) ⟨7517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum101 (mem037 Elkies28.K28R037.datum101 hm1) ⟨7518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum102 (mem037 Elkies28.K28R037.datum102 hm2) ⟨7519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134901

namespace Row134902
local instance : Fact (Nat.Prime 76403) := ⟨Elkies28.K28R037.datum111.prime⟩
noncomputable def split : SplitData 76403 where
  t0 := Elkies28.K28R037.datum111.translatedRoot
  t1 := Elkies28.K28R037.datum112.translatedRoot
  t2 := Elkies28.K28R037.datum113.translatedRoot
  exponent := Elkies28.K28R037.datum111.exponent
  root0 := Elkies28.K28R037.datum111.root
  root1 := Elkies28.K28R037.datum112.root
  root2 := Elkies28.K28R037.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7528, by decide⟩ ⟨7529, by decide⟩ ⟨7530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134902) = [(7528, 2), (7529, 2), (7530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum111 (mem037 Elkies28.K28R037.datum111 hm0) ⟨7528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum112 (mem037 Elkies28.K28R037.datum112 hm1) ⟨7529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum113 (mem037 Elkies28.K28R037.datum113 hm2) ⟨7530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134902

namespace Row134903
local instance : Fact (Nat.Prime 76481) := ⟨Elkies28.K28R037.datum118.prime⟩
noncomputable def split : SplitData 76481 where
  t0 := Elkies28.K28R037.datum118.translatedRoot
  t1 := Elkies28.K28R037.datum119.translatedRoot
  t2 := Elkies28.K28R037.datum120.translatedRoot
  exponent := Elkies28.K28R037.datum118.exponent
  root0 := Elkies28.K28R037.datum118.root
  root1 := Elkies28.K28R037.datum119.root
  root2 := Elkies28.K28R037.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7535, by decide⟩ ⟨7536, by decide⟩ ⟨7537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134903) = [(7535, 2), (7536, 2), (7537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum118 (mem037 Elkies28.K28R037.datum118 hm0) ⟨7535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum119 (mem037 Elkies28.K28R037.datum119 hm1) ⟨7536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum120 (mem037 Elkies28.K28R037.datum120 hm2) ⟨7537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134903

namespace Row134904
local instance : Fact (Nat.Prime 76757) := ⟨Elkies28.K28R037.datum132.prime⟩
noncomputable def split : SplitData 76757 where
  t0 := Elkies28.K28R037.datum132.translatedRoot
  t1 := Elkies28.K28R037.datum133.translatedRoot
  t2 := Elkies28.K28R037.datum134.translatedRoot
  exponent := Elkies28.K28R037.datum132.exponent
  root0 := Elkies28.K28R037.datum132.root
  root1 := Elkies28.K28R037.datum133.root
  root2 := Elkies28.K28R037.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7549, by decide⟩ ⟨7550, by decide⟩ ⟨7551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134904) = [(7549, 2), (7550, 2), (7551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum132 (mem037 Elkies28.K28R037.datum132 hm0) ⟨7549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum133 (mem037 Elkies28.K28R037.datum133 hm1) ⟨7550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum134 (mem037 Elkies28.K28R037.datum134 hm2) ⟨7551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134904

namespace Row134905
local instance : Fact (Nat.Prime 76847) := ⟨Elkies28.K28R037.datum139.prime⟩
noncomputable def split : SplitData 76847 where
  t0 := Elkies28.K28R037.datum139.translatedRoot
  t1 := Elkies28.K28R037.datum140.translatedRoot
  t2 := Elkies28.K28R037.datum141.translatedRoot
  exponent := Elkies28.K28R037.datum139.exponent
  root0 := Elkies28.K28R037.datum139.root
  root1 := Elkies28.K28R037.datum140.root
  root2 := Elkies28.K28R037.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7556, by decide⟩ ⟨7557, by decide⟩ ⟨7558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134905) = [(7556, 2), (7557, 2), (7558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum139 (mem037 Elkies28.K28R037.datum139 hm0) ⟨7556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum140 (mem037 Elkies28.K28R037.datum140 hm1) ⟨7557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum141 (mem037 Elkies28.K28R037.datum141 hm2) ⟨7558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134905

namespace Row134906
local instance : Fact (Nat.Prime 77003) := ⟨Elkies28.K28R037.datum147.prime⟩
noncomputable def split : SplitData 77003 where
  t0 := Elkies28.K28R037.datum147.translatedRoot
  t1 := Elkies28.K28R037.datum148.translatedRoot
  t2 := Elkies28.K28R037.datum149.translatedRoot
  exponent := Elkies28.K28R037.datum147.exponent
  root0 := Elkies28.K28R037.datum147.root
  root1 := Elkies28.K28R037.datum148.root
  root2 := Elkies28.K28R037.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7564, by decide⟩ ⟨7565, by decide⟩ ⟨7566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134906) = [(7564, 2), (7565, 2), (7566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum147 (mem037 Elkies28.K28R037.datum147 hm0) ⟨7564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum148 (mem037 Elkies28.K28R037.datum148 hm1) ⟨7565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum149 (mem037 Elkies28.K28R037.datum149 hm2) ⟨7566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134906

namespace Row134907
local instance : Fact (Nat.Prime 77081) := ⟨Elkies28.K28R037.datum154.prime⟩
noncomputable def split : SplitData 77081 where
  t0 := Elkies28.K28R037.datum154.translatedRoot
  t1 := Elkies28.K28R037.datum155.translatedRoot
  t2 := Elkies28.K28R037.datum156.translatedRoot
  exponent := Elkies28.K28R037.datum154.exponent
  root0 := Elkies28.K28R037.datum154.root
  root1 := Elkies28.K28R037.datum155.root
  root2 := Elkies28.K28R037.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7571, by decide⟩ ⟨7572, by decide⟩ ⟨7573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134907) = [(7571, 2), (7572, 2), (7573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum154 (mem037 Elkies28.K28R037.datum154 hm0) ⟨7571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum155 (mem037 Elkies28.K28R037.datum155 hm1) ⟨7572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum156 (mem037 Elkies28.K28R037.datum156 hm2) ⟨7573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134907

namespace Row134908
local instance : Fact (Nat.Prime 77101) := ⟨Elkies28.K28R037.datum157.prime⟩
noncomputable def split : SplitData 77101 where
  t0 := Elkies28.K28R037.datum157.translatedRoot
  t1 := Elkies28.K28R037.datum158.translatedRoot
  t2 := Elkies28.K28R037.datum159.translatedRoot
  exponent := Elkies28.K28R037.datum157.exponent
  root0 := Elkies28.K28R037.datum157.root
  root1 := Elkies28.K28R037.datum158.root
  root2 := Elkies28.K28R037.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7574, by decide⟩ ⟨7575, by decide⟩ ⟨7576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134908) = [(7574, 2), (7575, 2), (7576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum157 (mem037 Elkies28.K28R037.datum157 hm0) ⟨7574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum158 (mem037 Elkies28.K28R037.datum158 hm1) ⟨7575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum159 (mem037 Elkies28.K28R037.datum159 hm2) ⟨7576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134908

namespace Row134909
local instance : Fact (Nat.Prime 77141) := ⟨Elkies28.K28R037.datum161.prime⟩
noncomputable def split : SplitData 77141 where
  t0 := Elkies28.K28R037.datum161.translatedRoot
  t1 := Elkies28.K28R037.datum162.translatedRoot
  t2 := Elkies28.K28R037.datum163.translatedRoot
  exponent := Elkies28.K28R037.datum161.exponent
  root0 := Elkies28.K28R037.datum161.root
  root1 := Elkies28.K28R037.datum162.root
  root2 := Elkies28.K28R037.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7578, by decide⟩ ⟨7579, by decide⟩ ⟨7580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134909) = [(7578, 2), (7579, 2), (7580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum161 (mem037 Elkies28.K28R037.datum161 hm0) ⟨7578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum162 (mem037 Elkies28.K28R037.datum162 hm1) ⟨7579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum163 (mem037 Elkies28.K28R037.datum163 hm2) ⟨7580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134909

namespace Row134910
local instance : Fact (Nat.Prime 77213) := ⟨Elkies28.K28R037.datum169.prime⟩
noncomputable def split : SplitData 77213 where
  t0 := Elkies28.K28R037.datum169.translatedRoot
  t1 := Elkies28.K28R037.datum170.translatedRoot
  t2 := Elkies28.K28R037.datum171.translatedRoot
  exponent := Elkies28.K28R037.datum169.exponent
  root0 := Elkies28.K28R037.datum169.root
  root1 := Elkies28.K28R037.datum170.root
  root2 := Elkies28.K28R037.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7586, by decide⟩ ⟨7587, by decide⟩ ⟨7588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134910) = [(7586, 2), (7587, 2), (7588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum169 (mem037 Elkies28.K28R037.datum169 hm0) ⟨7586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum170 (mem037 Elkies28.K28R037.datum170 hm1) ⟨7587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum171 (mem037 Elkies28.K28R037.datum171 hm2) ⟨7588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134910

namespace Row134911
local instance : Fact (Nat.Prime 77243) := ⟨Elkies28.K28R037.datum174.prime⟩
noncomputable def split : SplitData 77243 where
  t0 := Elkies28.K28R037.datum174.translatedRoot
  t1 := Elkies28.K28R037.datum175.translatedRoot
  t2 := Elkies28.K28R037.datum176.translatedRoot
  exponent := Elkies28.K28R037.datum174.exponent
  root0 := Elkies28.K28R037.datum174.root
  root1 := Elkies28.K28R037.datum175.root
  root2 := Elkies28.K28R037.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7591, by decide⟩ ⟨7592, by decide⟩ ⟨7593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134911) = [(7591, 2), (7592, 2), (7593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum174 (mem037 Elkies28.K28R037.datum174 hm0) ⟨7591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum175 (mem037 Elkies28.K28R037.datum175 hm1) ⟨7592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum176 (mem037 Elkies28.K28R037.datum176 hm2) ⟨7593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134911

namespace Row134912
local instance : Fact (Nat.Prime 77269) := ⟨Elkies28.K28R037.datum179.prime⟩
noncomputable def split : SplitData 77269 where
  t0 := Elkies28.K28R037.datum179.translatedRoot
  t1 := Elkies28.K28R037.datum180.translatedRoot
  t2 := Elkies28.K28R037.datum181.translatedRoot
  exponent := Elkies28.K28R037.datum179.exponent
  root0 := Elkies28.K28R037.datum179.root
  root1 := Elkies28.K28R037.datum180.root
  root2 := Elkies28.K28R037.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7596, by decide⟩ ⟨7597, by decide⟩ ⟨7598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134912) = [(7596, 2), (7597, 2), (7598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ Elkies28.K28C037.rawData := by simp [Elkies28.K28C037.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum179 (mem037 Elkies28.K28R037.datum179 hm0) ⟨7596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum180 (mem037 Elkies28.K28R037.datum180 hm1) ⟨7597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum181 (mem037 Elkies28.K28R037.datum181 hm2) ⟨7598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134912

namespace Row134913
local instance : Fact (Nat.Prime 77383) := ⟨Elkies28.K28R037.datum189.prime⟩
noncomputable def split : SplitData 77383 where
  t0 := Elkies28.K28R037.datum189.translatedRoot
  t1 := Elkies28.K28R037.datum190.translatedRoot
  t2 := Elkies28.K28R037.datum191.translatedRoot
  exponent := Elkies28.K28R037.datum189.exponent
  root0 := Elkies28.K28R037.datum189.root
  root1 := Elkies28.K28R037.datum190.root
  root2 := Elkies28.K28R037.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7606, by decide⟩ ⟨7607, by decide⟩ ⟨7608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134913) = [(7606, 2), (7607, 2), (7608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum189 (mem038 Elkies28.K28R037.datum189 hm0) ⟨7606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum190 (mem038 Elkies28.K28R037.datum190 hm1) ⟨7607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum191 (mem038 Elkies28.K28R037.datum191 hm2) ⟨7608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134913

namespace Row134914
local instance : Fact (Nat.Prime 77479) := ⟨Elkies28.K28R037.datum198.prime⟩
noncomputable def split : SplitData 77479 where
  t0 := Elkies28.K28R037.datum198.translatedRoot
  t1 := Elkies28.K28R037.datum199.translatedRoot
  t2 := Elkies28.K28R038.datum000.translatedRoot
  exponent := Elkies28.K28R037.datum198.exponent
  root0 := Elkies28.K28R037.datum198.root
  root1 := Elkies28.K28R037.datum199.root
  root2 := Elkies28.K28R038.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7615, by decide⟩ ⟨7616, by decide⟩ ⟨7617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134914) = [(7615, 2), (7616, 2), (7617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R037.datum198 (mem038 Elkies28.K28R037.datum198 hm0) ⟨7615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R037.datum199 (mem038 Elkies28.K28R037.datum199 hm1) ⟨7616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum000 (mem038 Elkies28.K28R038.datum000 hm2) ⟨7617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134914

namespace Row134915
local instance : Fact (Nat.Prime 77513) := ⟨Elkies28.K28R038.datum002.prime⟩
noncomputable def split : SplitData 77513 where
  t0 := Elkies28.K28R038.datum002.translatedRoot
  t1 := Elkies28.K28R038.datum003.translatedRoot
  t2 := Elkies28.K28R038.datum004.translatedRoot
  exponent := Elkies28.K28R038.datum002.exponent
  root0 := Elkies28.K28R038.datum002.root
  root1 := Elkies28.K28R038.datum003.root
  root2 := Elkies28.K28R038.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7619, by decide⟩ ⟨7620, by decide⟩ ⟨7621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134915) = [(7619, 2), (7620, 2), (7621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum002 (mem038 Elkies28.K28R038.datum002 hm0) ⟨7619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum003 (mem038 Elkies28.K28R038.datum003 hm1) ⟨7620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum004 (mem038 Elkies28.K28R038.datum004 hm2) ⟨7621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134915

namespace Row134916
local instance : Fact (Nat.Prime 77543) := ⟨Elkies28.K28R038.datum006.prime⟩
noncomputable def split : SplitData 77543 where
  t0 := Elkies28.K28R038.datum006.translatedRoot
  t1 := Elkies28.K28R038.datum007.translatedRoot
  t2 := Elkies28.K28R038.datum008.translatedRoot
  exponent := Elkies28.K28R038.datum006.exponent
  root0 := Elkies28.K28R038.datum006.root
  root1 := Elkies28.K28R038.datum007.root
  root2 := Elkies28.K28R038.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7623, by decide⟩ ⟨7624, by decide⟩ ⟨7625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134916) = [(7623, 2), (7624, 2), (7625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum006 (mem038 Elkies28.K28R038.datum006 hm0) ⟨7623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum007 (mem038 Elkies28.K28R038.datum007 hm1) ⟨7624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum008 (mem038 Elkies28.K28R038.datum008 hm2) ⟨7625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134916

namespace Row134917
local instance : Fact (Nat.Prime 77551) := ⟨Elkies28.K28R038.datum010.prime⟩
noncomputable def split : SplitData 77551 where
  t0 := Elkies28.K28R038.datum010.translatedRoot
  t1 := Elkies28.K28R038.datum011.translatedRoot
  t2 := Elkies28.K28R038.datum012.translatedRoot
  exponent := Elkies28.K28R038.datum010.exponent
  root0 := Elkies28.K28R038.datum010.root
  root1 := Elkies28.K28R038.datum011.root
  root2 := Elkies28.K28R038.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7627, by decide⟩ ⟨7628, by decide⟩ ⟨7629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134917) = [(7627, 2), (7628, 2), (7629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum010 (mem038 Elkies28.K28R038.datum010 hm0) ⟨7627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum011 (mem038 Elkies28.K28R038.datum011 hm1) ⟨7628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum012 (mem038 Elkies28.K28R038.datum012 hm2) ⟨7629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134917

namespace Row134918
local instance : Fact (Nat.Prime 77557) := ⟨Elkies28.K28R038.datum013.prime⟩
noncomputable def split : SplitData 77557 where
  t0 := Elkies28.K28R038.datum013.translatedRoot
  t1 := Elkies28.K28R038.datum014.translatedRoot
  t2 := Elkies28.K28R038.datum015.translatedRoot
  exponent := Elkies28.K28R038.datum013.exponent
  root0 := Elkies28.K28R038.datum013.root
  root1 := Elkies28.K28R038.datum014.root
  root2 := Elkies28.K28R038.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7630, by decide⟩ ⟨7631, by decide⟩ ⟨7632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134918) = [(7630, 2), (7631, 2), (7632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum013 (mem038 Elkies28.K28R038.datum013 hm0) ⟨7630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum014 (mem038 Elkies28.K28R038.datum014 hm1) ⟨7631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum015 (mem038 Elkies28.K28R038.datum015 hm2) ⟨7632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134918

namespace Row134919
local instance : Fact (Nat.Prime 77587) := ⟨Elkies28.K28R038.datum018.prime⟩
noncomputable def split : SplitData 77587 where
  t0 := Elkies28.K28R038.datum018.translatedRoot
  t1 := Elkies28.K28R038.datum019.translatedRoot
  t2 := Elkies28.K28R038.datum020.translatedRoot
  exponent := Elkies28.K28R038.datum018.exponent
  root0 := Elkies28.K28R038.datum018.root
  root1 := Elkies28.K28R038.datum019.root
  root2 := Elkies28.K28R038.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7635, by decide⟩ ⟨7636, by decide⟩ ⟨7637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134919) = [(7635, 2), (7636, 2), (7637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum018 (mem038 Elkies28.K28R038.datum018 hm0) ⟨7635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum019 (mem038 Elkies28.K28R038.datum019 hm1) ⟨7636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum020 (mem038 Elkies28.K28R038.datum020 hm2) ⟨7637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134919

namespace Row134920
local instance : Fact (Nat.Prime 77611) := ⟨Elkies28.K28R038.datum021.prime⟩
noncomputable def split : SplitData 77611 where
  t0 := Elkies28.K28R038.datum021.translatedRoot
  t1 := Elkies28.K28R038.datum022.translatedRoot
  t2 := Elkies28.K28R038.datum023.translatedRoot
  exponent := Elkies28.K28R038.datum021.exponent
  root0 := Elkies28.K28R038.datum021.root
  root1 := Elkies28.K28R038.datum022.root
  root2 := Elkies28.K28R038.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7638, by decide⟩ ⟨7639, by decide⟩ ⟨7640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134920) = [(7638, 2), (7639, 2), (7640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum021 (mem038 Elkies28.K28R038.datum021 hm0) ⟨7638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum022 (mem038 Elkies28.K28R038.datum022 hm1) ⟨7639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum023 (mem038 Elkies28.K28R038.datum023 hm2) ⟨7640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134920

namespace Row134921
local instance : Fact (Nat.Prime 77621) := ⟨Elkies28.K28R038.datum024.prime⟩
noncomputable def split : SplitData 77621 where
  t0 := Elkies28.K28R038.datum024.translatedRoot
  t1 := Elkies28.K28R038.datum025.translatedRoot
  t2 := Elkies28.K28R038.datum026.translatedRoot
  exponent := Elkies28.K28R038.datum024.exponent
  root0 := Elkies28.K28R038.datum024.root
  root1 := Elkies28.K28R038.datum025.root
  root2 := Elkies28.K28R038.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7641, by decide⟩ ⟨7642, by decide⟩ ⟨7643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134921) = [(7641, 2), (7642, 2), (7643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum024 (mem038 Elkies28.K28R038.datum024 hm0) ⟨7641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum025 (mem038 Elkies28.K28R038.datum025 hm1) ⟨7642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum026 (mem038 Elkies28.K28R038.datum026 hm2) ⟨7643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134921

namespace Row134922
local instance : Fact (Nat.Prime 77687) := ⟨Elkies28.K28R038.datum031.prime⟩
noncomputable def split : SplitData 77687 where
  t0 := Elkies28.K28R038.datum031.translatedRoot
  t1 := Elkies28.K28R038.datum032.translatedRoot
  t2 := Elkies28.K28R038.datum033.translatedRoot
  exponent := Elkies28.K28R038.datum031.exponent
  root0 := Elkies28.K28R038.datum031.root
  root1 := Elkies28.K28R038.datum032.root
  root2 := Elkies28.K28R038.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7648, by decide⟩ ⟨7649, by decide⟩ ⟨7650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134922) = [(7648, 2), (7649, 2), (7650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum031 (mem038 Elkies28.K28R038.datum031 hm0) ⟨7648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum032 (mem038 Elkies28.K28R038.datum032 hm1) ⟨7649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum033 (mem038 Elkies28.K28R038.datum033 hm2) ⟨7650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134922

namespace Row134923
local instance : Fact (Nat.Prime 77699) := ⟨Elkies28.K28R038.datum034.prime⟩
noncomputable def split : SplitData 77699 where
  t0 := Elkies28.K28R038.datum034.translatedRoot
  t1 := Elkies28.K28R038.datum035.translatedRoot
  t2 := Elkies28.K28R038.datum036.translatedRoot
  exponent := Elkies28.K28R038.datum034.exponent
  root0 := Elkies28.K28R038.datum034.root
  root1 := Elkies28.K28R038.datum035.root
  root2 := Elkies28.K28R038.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7651, by decide⟩ ⟨7652, by decide⟩ ⟨7653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134923) = [(7651, 2), (7652, 2), (7653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum034 (mem038 Elkies28.K28R038.datum034 hm0) ⟨7651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum035 (mem038 Elkies28.K28R038.datum035 hm1) ⟨7652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum036 (mem038 Elkies28.K28R038.datum036 hm2) ⟨7653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134923

namespace Row134924
local instance : Fact (Nat.Prime 77723) := ⟨Elkies28.K28R038.datum039.prime⟩
noncomputable def split : SplitData 77723 where
  t0 := Elkies28.K28R038.datum039.translatedRoot
  t1 := Elkies28.K28R038.datum040.translatedRoot
  t2 := Elkies28.K28R038.datum041.translatedRoot
  exponent := Elkies28.K28R038.datum039.exponent
  root0 := Elkies28.K28R038.datum039.root
  root1 := Elkies28.K28R038.datum040.root
  root2 := Elkies28.K28R038.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7656, by decide⟩ ⟨7657, by decide⟩ ⟨7658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134924) = [(7656, 2), (7657, 2), (7658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum039 (mem038 Elkies28.K28R038.datum039 hm0) ⟨7656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum040 (mem038 Elkies28.K28R038.datum040 hm1) ⟨7657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum041 (mem038 Elkies28.K28R038.datum041 hm2) ⟨7658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134924

namespace Row134925
local instance : Fact (Nat.Prime 77783) := ⟨Elkies28.K28R038.datum046.prime⟩
noncomputable def split : SplitData 77783 where
  t0 := Elkies28.K28R038.datum046.translatedRoot
  t1 := Elkies28.K28R038.datum047.translatedRoot
  t2 := Elkies28.K28R038.datum048.translatedRoot
  exponent := Elkies28.K28R038.datum046.exponent
  root0 := Elkies28.K28R038.datum046.root
  root1 := Elkies28.K28R038.datum047.root
  root2 := Elkies28.K28R038.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7663, by decide⟩ ⟨7664, by decide⟩ ⟨7665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134925) = [(7663, 2), (7664, 2), (7665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum046 (mem038 Elkies28.K28R038.datum046 hm0) ⟨7663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum047 (mem038 Elkies28.K28R038.datum047 hm1) ⟨7664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum048 (mem038 Elkies28.K28R038.datum048 hm2) ⟨7665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134925

namespace Row134926
local instance : Fact (Nat.Prime 77801) := ⟨Elkies28.K28R038.datum050.prime⟩
noncomputable def split : SplitData 77801 where
  t0 := Elkies28.K28R038.datum050.translatedRoot
  t1 := Elkies28.K28R038.datum051.translatedRoot
  t2 := Elkies28.K28R038.datum052.translatedRoot
  exponent := Elkies28.K28R038.datum050.exponent
  root0 := Elkies28.K28R038.datum050.root
  root1 := Elkies28.K28R038.datum051.root
  root2 := Elkies28.K28R038.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7667, by decide⟩ ⟨7668, by decide⟩ ⟨7669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134926) = [(7667, 2), (7668, 2), (7669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum050 (mem038 Elkies28.K28R038.datum050 hm0) ⟨7667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum051 (mem038 Elkies28.K28R038.datum051 hm1) ⟨7668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum052 (mem038 Elkies28.K28R038.datum052 hm2) ⟨7669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134926

namespace Row134927
local instance : Fact (Nat.Prime 77863) := ⟨Elkies28.K28R038.datum054.prime⟩
noncomputable def split : SplitData 77863 where
  t0 := Elkies28.K28R038.datum054.translatedRoot
  t1 := Elkies28.K28R038.datum055.translatedRoot
  t2 := Elkies28.K28R038.datum056.translatedRoot
  exponent := Elkies28.K28R038.datum054.exponent
  root0 := Elkies28.K28R038.datum054.root
  root1 := Elkies28.K28R038.datum055.root
  root2 := Elkies28.K28R038.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7671, by decide⟩ ⟨7672, by decide⟩ ⟨7673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134927) = [(7671, 2), (7672, 2), (7673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum054 (mem038 Elkies28.K28R038.datum054 hm0) ⟨7671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum055 (mem038 Elkies28.K28R038.datum055 hm1) ⟨7672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum056 (mem038 Elkies28.K28R038.datum056 hm2) ⟨7673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134927

namespace Row134928
local instance : Fact (Nat.Prime 77969) := ⟨Elkies28.K28R038.datum061.prime⟩
noncomputable def split : SplitData 77969 where
  t0 := Elkies28.K28R038.datum061.translatedRoot
  t1 := Elkies28.K28R038.datum062.translatedRoot
  t2 := Elkies28.K28R038.datum063.translatedRoot
  exponent := Elkies28.K28R038.datum061.exponent
  root0 := Elkies28.K28R038.datum061.root
  root1 := Elkies28.K28R038.datum062.root
  root2 := Elkies28.K28R038.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7678, by decide⟩ ⟨7679, by decide⟩ ⟨7680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134928) = [(7678, 2), (7679, 2), (7680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum061 (mem038 Elkies28.K28R038.datum061 hm0) ⟨7678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum062 (mem038 Elkies28.K28R038.datum062 hm1) ⟨7679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum063 (mem038 Elkies28.K28R038.datum063 hm2) ⟨7680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134928

namespace Row134929
local instance : Fact (Nat.Prime 77999) := ⟨Elkies28.K28R038.datum064.prime⟩
noncomputable def split : SplitData 77999 where
  t0 := Elkies28.K28R038.datum064.translatedRoot
  t1 := Elkies28.K28R038.datum065.translatedRoot
  t2 := Elkies28.K28R038.datum066.translatedRoot
  exponent := Elkies28.K28R038.datum064.exponent
  root0 := Elkies28.K28R038.datum064.root
  root1 := Elkies28.K28R038.datum065.root
  root2 := Elkies28.K28R038.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7681, by decide⟩ ⟨7682, by decide⟩ ⟨7683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134929) = [(7681, 2), (7682, 2), (7683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum064 (mem038 Elkies28.K28R038.datum064 hm0) ⟨7681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum065 (mem038 Elkies28.K28R038.datum065 hm1) ⟨7682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum066 (mem038 Elkies28.K28R038.datum066 hm2) ⟨7683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134929

namespace Row134930
local instance : Fact (Nat.Prime 78049) := ⟨Elkies28.K28R038.datum070.prime⟩
noncomputable def split : SplitData 78049 where
  t0 := Elkies28.K28R038.datum070.translatedRoot
  t1 := Elkies28.K28R038.datum071.translatedRoot
  t2 := Elkies28.K28R038.datum072.translatedRoot
  exponent := Elkies28.K28R038.datum070.exponent
  root0 := Elkies28.K28R038.datum070.root
  root1 := Elkies28.K28R038.datum071.root
  root2 := Elkies28.K28R038.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7687, by decide⟩ ⟨7688, by decide⟩ ⟨7689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134930) = [(7687, 2), (7688, 2), (7689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum070 (mem038 Elkies28.K28R038.datum070 hm0) ⟨7687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum071 (mem038 Elkies28.K28R038.datum071 hm1) ⟨7688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum072 (mem038 Elkies28.K28R038.datum072 hm2) ⟨7689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134930

namespace Row134931
local instance : Fact (Nat.Prime 78059) := ⟨Elkies28.K28R038.datum073.prime⟩
noncomputable def split : SplitData 78059 where
  t0 := Elkies28.K28R038.datum073.translatedRoot
  t1 := Elkies28.K28R038.datum074.translatedRoot
  t2 := Elkies28.K28R038.datum075.translatedRoot
  exponent := Elkies28.K28R038.datum073.exponent
  root0 := Elkies28.K28R038.datum073.root
  root1 := Elkies28.K28R038.datum074.root
  root2 := Elkies28.K28R038.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7690, by decide⟩ ⟨7691, by decide⟩ ⟨7692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134931) = [(7690, 2), (7691, 2), (7692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum073 (mem038 Elkies28.K28R038.datum073 hm0) ⟨7690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum074 (mem038 Elkies28.K28R038.datum074 hm1) ⟨7691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum075 (mem038 Elkies28.K28R038.datum075 hm2) ⟨7692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134931

namespace Row134932
local instance : Fact (Nat.Prime 78157) := ⟨Elkies28.K28R038.datum080.prime⟩
noncomputable def split : SplitData 78157 where
  t0 := Elkies28.K28R038.datum080.translatedRoot
  t1 := Elkies28.K28R038.datum081.translatedRoot
  t2 := Elkies28.K28R038.datum082.translatedRoot
  exponent := Elkies28.K28R038.datum080.exponent
  root0 := Elkies28.K28R038.datum080.root
  root1 := Elkies28.K28R038.datum081.root
  root2 := Elkies28.K28R038.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7697, by decide⟩ ⟨7698, by decide⟩ ⟨7699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134932) = [(7697, 2), (7698, 2), (7699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum080 (mem038 Elkies28.K28R038.datum080 hm0) ⟨7697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum081 (mem038 Elkies28.K28R038.datum081 hm1) ⟨7698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum082 (mem038 Elkies28.K28R038.datum082 hm2) ⟨7699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134932

namespace Row134933
local instance : Fact (Nat.Prime 78173) := ⟨Elkies28.K28R038.datum085.prime⟩
noncomputable def split : SplitData 78173 where
  t0 := Elkies28.K28R038.datum085.translatedRoot
  t1 := Elkies28.K28R038.datum086.translatedRoot
  t2 := Elkies28.K28R038.datum087.translatedRoot
  exponent := Elkies28.K28R038.datum085.exponent
  root0 := Elkies28.K28R038.datum085.root
  root1 := Elkies28.K28R038.datum086.root
  root2 := Elkies28.K28R038.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7702, by decide⟩ ⟨7703, by decide⟩ ⟨7704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134933) = [(7702, 2), (7703, 2), (7704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum085 (mem038 Elkies28.K28R038.datum085 hm0) ⟨7702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum086 (mem038 Elkies28.K28R038.datum086 hm1) ⟨7703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum087 (mem038 Elkies28.K28R038.datum087 hm2) ⟨7704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134933

namespace Row134934
local instance : Fact (Nat.Prime 78277) := ⟨Elkies28.K28R038.datum092.prime⟩
noncomputable def split : SplitData 78277 where
  t0 := Elkies28.K28R038.datum092.translatedRoot
  t1 := Elkies28.K28R038.datum093.translatedRoot
  t2 := Elkies28.K28R038.datum094.translatedRoot
  exponent := Elkies28.K28R038.datum092.exponent
  root0 := Elkies28.K28R038.datum092.root
  root1 := Elkies28.K28R038.datum093.root
  root2 := Elkies28.K28R038.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7709, by decide⟩ ⟨7710, by decide⟩ ⟨7711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134934) = [(7709, 2), (7710, 2), (7711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum092 (mem038 Elkies28.K28R038.datum092 hm0) ⟨7709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum093 (mem038 Elkies28.K28R038.datum093 hm1) ⟨7710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum094 (mem038 Elkies28.K28R038.datum094 hm2) ⟨7711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134934

namespace Row134935
local instance : Fact (Nat.Prime 78283) := ⟨Elkies28.K28R038.datum095.prime⟩
noncomputable def split : SplitData 78283 where
  t0 := Elkies28.K28R038.datum095.translatedRoot
  t1 := Elkies28.K28R038.datum096.translatedRoot
  t2 := Elkies28.K28R038.datum097.translatedRoot
  exponent := Elkies28.K28R038.datum095.exponent
  root0 := Elkies28.K28R038.datum095.root
  root1 := Elkies28.K28R038.datum096.root
  root2 := Elkies28.K28R038.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7712, by decide⟩ ⟨7713, by decide⟩ ⟨7714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134935) = [(7712, 2), (7713, 2), (7714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum095 (mem038 Elkies28.K28R038.datum095 hm0) ⟨7712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum096 (mem038 Elkies28.K28R038.datum096 hm1) ⟨7713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum097 (mem038 Elkies28.K28R038.datum097 hm2) ⟨7714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134935

namespace Row134936
local instance : Fact (Nat.Prime 78317) := ⟨Elkies28.K28R038.datum100.prime⟩
noncomputable def split : SplitData 78317 where
  t0 := Elkies28.K28R038.datum100.translatedRoot
  t1 := Elkies28.K28R038.datum101.translatedRoot
  t2 := Elkies28.K28R038.datum102.translatedRoot
  exponent := Elkies28.K28R038.datum100.exponent
  root0 := Elkies28.K28R038.datum100.root
  root1 := Elkies28.K28R038.datum101.root
  root2 := Elkies28.K28R038.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7717, by decide⟩ ⟨7718, by decide⟩ ⟨7719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134936) = [(7717, 2), (7718, 2), (7719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum100 (mem038 Elkies28.K28R038.datum100 hm0) ⟨7717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum101 (mem038 Elkies28.K28R038.datum101 hm1) ⟨7718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum102 (mem038 Elkies28.K28R038.datum102 hm2) ⟨7719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134936

namespace Row134937
local instance : Fact (Nat.Prime 78367) := ⟨Elkies28.K28R038.datum103.prime⟩
noncomputable def split : SplitData 78367 where
  t0 := Elkies28.K28R038.datum103.translatedRoot
  t1 := Elkies28.K28R038.datum104.translatedRoot
  t2 := Elkies28.K28R038.datum105.translatedRoot
  exponent := Elkies28.K28R038.datum103.exponent
  root0 := Elkies28.K28R038.datum103.root
  root1 := Elkies28.K28R038.datum104.root
  root2 := Elkies28.K28R038.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7720, by decide⟩ ⟨7721, by decide⟩ ⟨7722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134937) = [(7720, 2), (7721, 2), (7722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum103 (mem038 Elkies28.K28R038.datum103 hm0) ⟨7720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum104 (mem038 Elkies28.K28R038.datum104 hm1) ⟨7721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum105 (mem038 Elkies28.K28R038.datum105 hm2) ⟨7722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134937

namespace Row134938
local instance : Fact (Nat.Prime 78479) := ⟨Elkies28.K28R038.datum108.prime⟩
noncomputable def split : SplitData 78479 where
  t0 := Elkies28.K28R038.datum108.translatedRoot
  t1 := Elkies28.K28R038.datum109.translatedRoot
  t2 := Elkies28.K28R038.datum110.translatedRoot
  exponent := Elkies28.K28R038.datum108.exponent
  root0 := Elkies28.K28R038.datum108.root
  root1 := Elkies28.K28R038.datum109.root
  root2 := Elkies28.K28R038.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7725, by decide⟩ ⟨7726, by decide⟩ ⟨7727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134938) = [(7725, 2), (7726, 2), (7727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum108 (mem038 Elkies28.K28R038.datum108 hm0) ⟨7725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum109 (mem038 Elkies28.K28R038.datum109 hm1) ⟨7726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum110 (mem038 Elkies28.K28R038.datum110 hm2) ⟨7727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134938

namespace Row134939
local instance : Fact (Nat.Prime 78511) := ⟨Elkies28.K28R038.datum113.prime⟩
noncomputable def split : SplitData 78511 where
  t0 := Elkies28.K28R038.datum113.translatedRoot
  t1 := Elkies28.K28R038.datum114.translatedRoot
  t2 := Elkies28.K28R038.datum115.translatedRoot
  exponent := Elkies28.K28R038.datum113.exponent
  root0 := Elkies28.K28R038.datum113.root
  root1 := Elkies28.K28R038.datum114.root
  root2 := Elkies28.K28R038.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7730, by decide⟩ ⟨7731, by decide⟩ ⟨7732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134939) = [(7730, 2), (7731, 2), (7732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum113 (mem038 Elkies28.K28R038.datum113 hm0) ⟨7730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum114 (mem038 Elkies28.K28R038.datum114 hm1) ⟨7731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum115 (mem038 Elkies28.K28R038.datum115 hm2) ⟨7732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134939

namespace Row134940
local instance : Fact (Nat.Prime 78569) := ⟨Elkies28.K28R038.datum119.prime⟩
noncomputable def split : SplitData 78569 where
  t0 := Elkies28.K28R038.datum119.translatedRoot
  t1 := Elkies28.K28R038.datum120.translatedRoot
  t2 := Elkies28.K28R038.datum121.translatedRoot
  exponent := Elkies28.K28R038.datum119.exponent
  root0 := Elkies28.K28R038.datum119.root
  root1 := Elkies28.K28R038.datum120.root
  root2 := Elkies28.K28R038.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7736, by decide⟩ ⟨7737, by decide⟩ ⟨7738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134940) = [(7736, 2), (7737, 2), (7738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum119 (mem038 Elkies28.K28R038.datum119 hm0) ⟨7736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum120 (mem038 Elkies28.K28R038.datum120 hm1) ⟨7737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum121 (mem038 Elkies28.K28R038.datum121 hm2) ⟨7738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134940

namespace Row134941
local instance : Fact (Nat.Prime 78607) := ⟨Elkies28.K28R038.datum125.prime⟩
noncomputable def split : SplitData 78607 where
  t0 := Elkies28.K28R038.datum125.translatedRoot
  t1 := Elkies28.K28R038.datum126.translatedRoot
  t2 := Elkies28.K28R038.datum127.translatedRoot
  exponent := Elkies28.K28R038.datum125.exponent
  root0 := Elkies28.K28R038.datum125.root
  root1 := Elkies28.K28R038.datum126.root
  root2 := Elkies28.K28R038.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7742, by decide⟩ ⟨7743, by decide⟩ ⟨7744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134941) = [(7742, 2), (7743, 2), (7744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum125 (mem038 Elkies28.K28R038.datum125 hm0) ⟨7742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum126 (mem038 Elkies28.K28R038.datum126 hm1) ⟨7743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum127 (mem038 Elkies28.K28R038.datum127 hm2) ⟨7744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134941

namespace Row134942
local instance : Fact (Nat.Prime 78649) := ⟨Elkies28.K28R038.datum129.prime⟩
noncomputable def split : SplitData 78649 where
  t0 := Elkies28.K28R038.datum129.translatedRoot
  t1 := Elkies28.K28R038.datum130.translatedRoot
  t2 := Elkies28.K28R038.datum131.translatedRoot
  exponent := Elkies28.K28R038.datum129.exponent
  root0 := Elkies28.K28R038.datum129.root
  root1 := Elkies28.K28R038.datum130.root
  root2 := Elkies28.K28R038.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7746, by decide⟩ ⟨7747, by decide⟩ ⟨7748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134942) = [(7746, 2), (7747, 2), (7748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum129 (mem038 Elkies28.K28R038.datum129 hm0) ⟨7746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum130 (mem038 Elkies28.K28R038.datum130 hm1) ⟨7747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum131 (mem038 Elkies28.K28R038.datum131 hm2) ⟨7748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134942

namespace Row134943
local instance : Fact (Nat.Prime 78653) := ⟨Elkies28.K28R038.datum132.prime⟩
noncomputable def split : SplitData 78653 where
  t0 := Elkies28.K28R038.datum132.translatedRoot
  t1 := Elkies28.K28R038.datum133.translatedRoot
  t2 := Elkies28.K28R038.datum134.translatedRoot
  exponent := Elkies28.K28R038.datum132.exponent
  root0 := Elkies28.K28R038.datum132.root
  root1 := Elkies28.K28R038.datum133.root
  root2 := Elkies28.K28R038.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7749, by decide⟩ ⟨7750, by decide⟩ ⟨7751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134943) = [(7749, 2), (7750, 2), (7751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum132 (mem038 Elkies28.K28R038.datum132 hm0) ⟨7749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum133 (mem038 Elkies28.K28R038.datum133 hm1) ⟨7750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum134 (mem038 Elkies28.K28R038.datum134 hm2) ⟨7751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134943

namespace Row134944
local instance : Fact (Nat.Prime 78823) := ⟨Elkies28.K28R038.datum141.prime⟩
noncomputable def split : SplitData 78823 where
  t0 := Elkies28.K28R038.datum141.translatedRoot
  t1 := Elkies28.K28R038.datum142.translatedRoot
  t2 := Elkies28.K28R038.datum143.translatedRoot
  exponent := Elkies28.K28R038.datum141.exponent
  root0 := Elkies28.K28R038.datum141.root
  root1 := Elkies28.K28R038.datum142.root
  root2 := Elkies28.K28R038.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7758, by decide⟩ ⟨7759, by decide⟩ ⟨7760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134944) = [(7758, 2), (7759, 2), (7760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum141 (mem038 Elkies28.K28R038.datum141 hm0) ⟨7758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum142 (mem038 Elkies28.K28R038.datum142 hm1) ⟨7759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum143 (mem038 Elkies28.K28R038.datum143 hm2) ⟨7760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134944

namespace Row134945
local instance : Fact (Nat.Prime 78853) := ⟨Elkies28.K28R038.datum145.prime⟩
noncomputable def split : SplitData 78853 where
  t0 := Elkies28.K28R038.datum145.translatedRoot
  t1 := Elkies28.K28R038.datum146.translatedRoot
  t2 := Elkies28.K28R038.datum147.translatedRoot
  exponent := Elkies28.K28R038.datum145.exponent
  root0 := Elkies28.K28R038.datum145.root
  root1 := Elkies28.K28R038.datum146.root
  root2 := Elkies28.K28R038.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7762, by decide⟩ ⟨7763, by decide⟩ ⟨7764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134945) = [(7762, 2), (7763, 2), (7764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum145 (mem038 Elkies28.K28R038.datum145 hm0) ⟨7762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum146 (mem038 Elkies28.K28R038.datum146 hm1) ⟨7763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum147 (mem038 Elkies28.K28R038.datum147 hm2) ⟨7764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134945

namespace Row134946
local instance : Fact (Nat.Prime 78977) := ⟨Elkies28.K28R038.datum154.prime⟩
noncomputable def split : SplitData 78977 where
  t0 := Elkies28.K28R038.datum154.translatedRoot
  t1 := Elkies28.K28R038.datum155.translatedRoot
  t2 := Elkies28.K28R038.datum156.translatedRoot
  exponent := Elkies28.K28R038.datum154.exponent
  root0 := Elkies28.K28R038.datum154.root
  root1 := Elkies28.K28R038.datum155.root
  root2 := Elkies28.K28R038.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7771, by decide⟩ ⟨7772, by decide⟩ ⟨7773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134946) = [(7771, 2), (7772, 2), (7773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum154 (mem038 Elkies28.K28R038.datum154 hm0) ⟨7771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum155 (mem038 Elkies28.K28R038.datum155 hm1) ⟨7772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum156 (mem038 Elkies28.K28R038.datum156 hm2) ⟨7773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134946

namespace Row134947
local instance : Fact (Nat.Prime 79087) := ⟨Elkies28.K28R038.datum161.prime⟩
noncomputable def split : SplitData 79087 where
  t0 := Elkies28.K28R038.datum161.translatedRoot
  t1 := Elkies28.K28R038.datum162.translatedRoot
  t2 := Elkies28.K28R038.datum163.translatedRoot
  exponent := Elkies28.K28R038.datum161.exponent
  root0 := Elkies28.K28R038.datum161.root
  root1 := Elkies28.K28R038.datum162.root
  root2 := Elkies28.K28R038.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7778, by decide⟩ ⟨7779, by decide⟩ ⟨7780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134947) = [(7778, 2), (7779, 2), (7780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum161 (mem038 Elkies28.K28R038.datum161 hm0) ⟨7778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum162 (mem038 Elkies28.K28R038.datum162 hm1) ⟨7779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum163 (mem038 Elkies28.K28R038.datum163 hm2) ⟨7780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134947

def part000 : List (Fin 149155) := [rowFin 134848, rowFin 134849, rowFin 134850, rowFin 134851, rowFin 134852, rowFin 134853, rowFin 134854, rowFin 134855, rowFin 134856, rowFin 134857]

def part001 : List (Fin 149155) := [rowFin 134858, rowFin 134859, rowFin 134860, rowFin 134861, rowFin 134862, rowFin 134863, rowFin 134864, rowFin 134865, rowFin 134866, rowFin 134867]

def part002 : List (Fin 149155) := [rowFin 134868, rowFin 134869, rowFin 134870, rowFin 134871, rowFin 134872, rowFin 134873, rowFin 134874, rowFin 134875, rowFin 134876, rowFin 134877]

def part003 : List (Fin 149155) := [rowFin 134878, rowFin 134879, rowFin 134880, rowFin 134881, rowFin 134882, rowFin 134883, rowFin 134884, rowFin 134885, rowFin 134886, rowFin 134887]

def part004 : List (Fin 149155) := [rowFin 134888, rowFin 134889, rowFin 134890, rowFin 134891, rowFin 134892, rowFin 134893, rowFin 134894, rowFin 134895, rowFin 134896, rowFin 134897]

def part005 : List (Fin 149155) := [rowFin 134898, rowFin 134899, rowFin 134900, rowFin 134901, rowFin 134902, rowFin 134903, rowFin 134904, rowFin 134905, rowFin 134906, rowFin 134907]

def part006 : List (Fin 149155) := [rowFin 134908, rowFin 134909, rowFin 134910, rowFin 134911, rowFin 134912, rowFin 134913, rowFin 134914, rowFin 134915, rowFin 134916, rowFin 134917]

def part007 : List (Fin 149155) := [rowFin 134918, rowFin 134919, rowFin 134920, rowFin 134921, rowFin 134922, rowFin 134923, rowFin 134924, rowFin 134925, rowFin 134926, rowFin 134927]

def part008 : List (Fin 149155) := [rowFin 134928, rowFin 134929, rowFin 134930, rowFin 134931, rowFin 134932, rowFin 134933, rowFin 134934, rowFin 134935, rowFin 134936, rowFin 134937]

def part009 : List (Fin 149155) := [rowFin 134938, rowFin 134939, rowFin 134940, rowFin 134941, rowFin 134942, rowFin 134943, rowFin 134944, rowFin 134945, rowFin 134946, rowFin 134947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134848.done (And.intro Row134849.done (And.intro Row134850.done (And.intro Row134851.done (And.intro Row134852.done (And.intro Row134853.done (And.intro Row134854.done (And.intro Row134855.done (And.intro Row134856.done (Row134857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134858.done (And.intro Row134859.done (And.intro Row134860.done (And.intro Row134861.done (And.intro Row134862.done (And.intro Row134863.done (And.intro Row134864.done (And.intro Row134865.done (And.intro Row134866.done (Row134867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134868.done (And.intro Row134869.done (And.intro Row134870.done (And.intro Row134871.done (And.intro Row134872.done (And.intro Row134873.done (And.intro Row134874.done (And.intro Row134875.done (And.intro Row134876.done (Row134877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134878.done (And.intro Row134879.done (And.intro Row134880.done (And.intro Row134881.done (And.intro Row134882.done (And.intro Row134883.done (And.intro Row134884.done (And.intro Row134885.done (And.intro Row134886.done (Row134887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134888.done (And.intro Row134889.done (And.intro Row134890.done (And.intro Row134891.done (And.intro Row134892.done (And.intro Row134893.done (And.intro Row134894.done (And.intro Row134895.done (And.intro Row134896.done (Row134897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134898.done (And.intro Row134899.done (And.intro Row134900.done (And.intro Row134901.done (And.intro Row134902.done (And.intro Row134903.done (And.intro Row134904.done (And.intro Row134905.done (And.intro Row134906.done (Row134907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134908.done (And.intro Row134909.done (And.intro Row134910.done (And.intro Row134911.done (And.intro Row134912.done (And.intro Row134913.done (And.intro Row134914.done (And.intro Row134915.done (And.intro Row134916.done (Row134917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134918.done (And.intro Row134919.done (And.intro Row134920.done (And.intro Row134921.done (And.intro Row134922.done (And.intro Row134923.done (And.intro Row134924.done (And.intro Row134925.done (And.intro Row134926.done (Row134927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134928.done (And.intro Row134929.done (And.intro Row134930.done (And.intro Row134931.done (And.intro Row134932.done (And.intro Row134933.done (And.intro Row134934.done (And.intro Row134935.done (And.intro Row134936.done (Row134937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134938.done (And.intro Row134939.done (And.intro Row134940.done (And.intro Row134941.done (And.intro Row134942.done (And.intro Row134943.done (And.intro Row134944.done (And.intro Row134945.done (And.intro Row134946.done (Row134947.done)))))))))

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
end Elkies28.ScalarShards.G013
