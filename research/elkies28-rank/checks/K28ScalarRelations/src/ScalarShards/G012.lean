import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R033
import roots.K28R034
import roots.K28R035
import roots.K28R036

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G012
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem033 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C033.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem034 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C034.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem035 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C035.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem036 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C036.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row134748
local instance : Fact (Nat.Prime 67477) := ⟨Elkies28.K28R033.datum051.prime⟩
noncomputable def split : SplitData 67477 where
  t0 := Elkies28.K28R033.datum051.translatedRoot
  t1 := Elkies28.K28R033.datum052.translatedRoot
  t2 := Elkies28.K28R033.datum053.translatedRoot
  exponent := Elkies28.K28R033.datum051.exponent
  root0 := Elkies28.K28R033.datum051.root
  root1 := Elkies28.K28R033.datum052.root
  root2 := Elkies28.K28R033.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6668, by decide⟩ ⟨6669, by decide⟩ ⟨6670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134748) = [(6668, 2), (6669, 2), (6670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum051 (mem033 Elkies28.K28R033.datum051 hm0) ⟨6668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum052 (mem033 Elkies28.K28R033.datum052 hm1) ⟨6669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum053 (mem033 Elkies28.K28R033.datum053 hm2) ⟨6670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134748

namespace Row134749
local instance : Fact (Nat.Prime 67489) := ⟨Elkies28.K28R033.datum055.prime⟩
noncomputable def split : SplitData 67489 where
  t0 := Elkies28.K28R033.datum055.translatedRoot
  t1 := Elkies28.K28R033.datum056.translatedRoot
  t2 := Elkies28.K28R033.datum057.translatedRoot
  exponent := Elkies28.K28R033.datum055.exponent
  root0 := Elkies28.K28R033.datum055.root
  root1 := Elkies28.K28R033.datum056.root
  root2 := Elkies28.K28R033.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6672, by decide⟩ ⟨6673, by decide⟩ ⟨6674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134749) = [(6672, 2), (6673, 2), (6674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum055 (mem033 Elkies28.K28R033.datum055 hm0) ⟨6672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum056 (mem033 Elkies28.K28R033.datum056 hm1) ⟨6673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum057 (mem033 Elkies28.K28R033.datum057 hm2) ⟨6674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134749

namespace Row134750
local instance : Fact (Nat.Prime 67547) := ⟨Elkies28.K28R033.datum063.prime⟩
noncomputable def split : SplitData 67547 where
  t0 := Elkies28.K28R033.datum063.translatedRoot
  t1 := Elkies28.K28R033.datum064.translatedRoot
  t2 := Elkies28.K28R033.datum065.translatedRoot
  exponent := Elkies28.K28R033.datum063.exponent
  root0 := Elkies28.K28R033.datum063.root
  root1 := Elkies28.K28R033.datum064.root
  root2 := Elkies28.K28R033.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6680, by decide⟩ ⟨6681, by decide⟩ ⟨6682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134750) = [(6680, 2), (6681, 2), (6682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum063 (mem033 Elkies28.K28R033.datum063 hm0) ⟨6680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum064 (mem033 Elkies28.K28R033.datum064 hm1) ⟨6681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum065 (mem033 Elkies28.K28R033.datum065 hm2) ⟨6682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134750

namespace Row134751
local instance : Fact (Nat.Prime 67567) := ⟨Elkies28.K28R033.datum067.prime⟩
noncomputable def split : SplitData 67567 where
  t0 := Elkies28.K28R033.datum067.translatedRoot
  t1 := Elkies28.K28R033.datum068.translatedRoot
  t2 := Elkies28.K28R033.datum069.translatedRoot
  exponent := Elkies28.K28R033.datum067.exponent
  root0 := Elkies28.K28R033.datum067.root
  root1 := Elkies28.K28R033.datum068.root
  root2 := Elkies28.K28R033.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6684, by decide⟩ ⟨6685, by decide⟩ ⟨6686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134751) = [(6684, 2), (6685, 2), (6686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum067 (mem033 Elkies28.K28R033.datum067 hm0) ⟨6684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum068 (mem033 Elkies28.K28R033.datum068 hm1) ⟨6685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum069 (mem033 Elkies28.K28R033.datum069 hm2) ⟨6686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134751

namespace Row134752
local instance : Fact (Nat.Prime 67589) := ⟨Elkies28.K28R033.datum071.prime⟩
noncomputable def split : SplitData 67589 where
  t0 := Elkies28.K28R033.datum071.translatedRoot
  t1 := Elkies28.K28R033.datum072.translatedRoot
  t2 := Elkies28.K28R033.datum073.translatedRoot
  exponent := Elkies28.K28R033.datum071.exponent
  root0 := Elkies28.K28R033.datum071.root
  root1 := Elkies28.K28R033.datum072.root
  root2 := Elkies28.K28R033.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6688, by decide⟩ ⟨6689, by decide⟩ ⟨6690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134752) = [(6688, 2), (6689, 2), (6690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum071 (mem033 Elkies28.K28R033.datum071 hm0) ⟨6688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum072 (mem033 Elkies28.K28R033.datum072 hm1) ⟨6689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum073 (mem033 Elkies28.K28R033.datum073 hm2) ⟨6690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134752

namespace Row134753
local instance : Fact (Nat.Prime 67783) := ⟨Elkies28.K28R033.datum084.prime⟩
noncomputable def split : SplitData 67783 where
  t0 := Elkies28.K28R033.datum084.translatedRoot
  t1 := Elkies28.K28R033.datum085.translatedRoot
  t2 := Elkies28.K28R033.datum086.translatedRoot
  exponent := Elkies28.K28R033.datum084.exponent
  root0 := Elkies28.K28R033.datum084.root
  root1 := Elkies28.K28R033.datum085.root
  root2 := Elkies28.K28R033.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6701, by decide⟩ ⟨6702, by decide⟩ ⟨6703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134753) = [(6701, 2), (6702, 2), (6703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum084 (mem033 Elkies28.K28R033.datum084 hm0) ⟨6701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum085 (mem033 Elkies28.K28R033.datum085 hm1) ⟨6702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum086 (mem033 Elkies28.K28R033.datum086 hm2) ⟨6703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134753

namespace Row134754
local instance : Fact (Nat.Prime 67807) := ⟨Elkies28.K28R033.datum087.prime⟩
noncomputable def split : SplitData 67807 where
  t0 := Elkies28.K28R033.datum087.translatedRoot
  t1 := Elkies28.K28R033.datum088.translatedRoot
  t2 := Elkies28.K28R033.datum089.translatedRoot
  exponent := Elkies28.K28R033.datum087.exponent
  root0 := Elkies28.K28R033.datum087.root
  root1 := Elkies28.K28R033.datum088.root
  root2 := Elkies28.K28R033.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6704, by decide⟩ ⟨6705, by decide⟩ ⟨6706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134754) = [(6704, 2), (6705, 2), (6706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum087 (mem033 Elkies28.K28R033.datum087 hm0) ⟨6704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum088 (mem033 Elkies28.K28R033.datum088 hm1) ⟨6705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum089 (mem033 Elkies28.K28R033.datum089 hm2) ⟨6706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134754

namespace Row134755
local instance : Fact (Nat.Prime 67927) := ⟨Elkies28.K28R033.datum094.prime⟩
noncomputable def split : SplitData 67927 where
  t0 := Elkies28.K28R033.datum094.translatedRoot
  t1 := Elkies28.K28R033.datum095.translatedRoot
  t2 := Elkies28.K28R033.datum096.translatedRoot
  exponent := Elkies28.K28R033.datum094.exponent
  root0 := Elkies28.K28R033.datum094.root
  root1 := Elkies28.K28R033.datum095.root
  root2 := Elkies28.K28R033.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6711, by decide⟩ ⟨6712, by decide⟩ ⟨6713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134755) = [(6711, 2), (6712, 2), (6713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum094 (mem033 Elkies28.K28R033.datum094 hm0) ⟨6711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum095 (mem033 Elkies28.K28R033.datum095 hm1) ⟨6712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum096 (mem033 Elkies28.K28R033.datum096 hm2) ⟨6713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134755

namespace Row134756
local instance : Fact (Nat.Prime 67939) := ⟨Elkies28.K28R033.datum099.prime⟩
noncomputable def split : SplitData 67939 where
  t0 := Elkies28.K28R033.datum099.translatedRoot
  t1 := Elkies28.K28R033.datum100.translatedRoot
  t2 := Elkies28.K28R033.datum101.translatedRoot
  exponent := Elkies28.K28R033.datum099.exponent
  root0 := Elkies28.K28R033.datum099.root
  root1 := Elkies28.K28R033.datum100.root
  root2 := Elkies28.K28R033.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6716, by decide⟩ ⟨6717, by decide⟩ ⟨6718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134756) = [(6716, 2), (6717, 2), (6718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum099 (mem033 Elkies28.K28R033.datum099 hm0) ⟨6716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum100 (mem033 Elkies28.K28R033.datum100 hm1) ⟨6717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum101 (mem033 Elkies28.K28R033.datum101 hm2) ⟨6718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134756

namespace Row134757
local instance : Fact (Nat.Prime 67957) := ⟨Elkies28.K28R033.datum103.prime⟩
noncomputable def split : SplitData 67957 where
  t0 := Elkies28.K28R033.datum103.translatedRoot
  t1 := Elkies28.K28R033.datum104.translatedRoot
  t2 := Elkies28.K28R033.datum105.translatedRoot
  exponent := Elkies28.K28R033.datum103.exponent
  root0 := Elkies28.K28R033.datum103.root
  root1 := Elkies28.K28R033.datum104.root
  root2 := Elkies28.K28R033.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6720, by decide⟩ ⟨6721, by decide⟩ ⟨6722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134757) = [(6720, 2), (6721, 2), (6722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum103 (mem033 Elkies28.K28R033.datum103 hm0) ⟨6720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum104 (mem033 Elkies28.K28R033.datum104 hm1) ⟨6721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum105 (mem033 Elkies28.K28R033.datum105 hm2) ⟨6722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134757

namespace Row134758
local instance : Fact (Nat.Prime 67993) := ⟨Elkies28.K28R033.datum109.prime⟩
noncomputable def split : SplitData 67993 where
  t0 := Elkies28.K28R033.datum109.translatedRoot
  t1 := Elkies28.K28R033.datum110.translatedRoot
  t2 := Elkies28.K28R033.datum111.translatedRoot
  exponent := Elkies28.K28R033.datum109.exponent
  root0 := Elkies28.K28R033.datum109.root
  root1 := Elkies28.K28R033.datum110.root
  root2 := Elkies28.K28R033.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6726, by decide⟩ ⟨6727, by decide⟩ ⟨6728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134758) = [(6726, 2), (6727, 2), (6728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum109 (mem033 Elkies28.K28R033.datum109 hm0) ⟨6726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum110 (mem033 Elkies28.K28R033.datum110 hm1) ⟨6727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum111 (mem033 Elkies28.K28R033.datum111 hm2) ⟨6728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134758

namespace Row134759
local instance : Fact (Nat.Prime 68099) := ⟨Elkies28.K28R033.datum117.prime⟩
noncomputable def split : SplitData 68099 where
  t0 := Elkies28.K28R033.datum117.translatedRoot
  t1 := Elkies28.K28R033.datum118.translatedRoot
  t2 := Elkies28.K28R033.datum119.translatedRoot
  exponent := Elkies28.K28R033.datum117.exponent
  root0 := Elkies28.K28R033.datum117.root
  root1 := Elkies28.K28R033.datum118.root
  root2 := Elkies28.K28R033.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6734, by decide⟩ ⟨6735, by decide⟩ ⟨6736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134759) = [(6734, 2), (6735, 2), (6736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum117 (mem033 Elkies28.K28R033.datum117 hm0) ⟨6734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum118 (mem033 Elkies28.K28R033.datum118 hm1) ⟨6735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum119 (mem033 Elkies28.K28R033.datum119 hm2) ⟨6736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134759

namespace Row134760
local instance : Fact (Nat.Prime 68141) := ⟨Elkies28.K28R033.datum121.prime⟩
noncomputable def split : SplitData 68141 where
  t0 := Elkies28.K28R033.datum121.translatedRoot
  t1 := Elkies28.K28R033.datum122.translatedRoot
  t2 := Elkies28.K28R033.datum123.translatedRoot
  exponent := Elkies28.K28R033.datum121.exponent
  root0 := Elkies28.K28R033.datum121.root
  root1 := Elkies28.K28R033.datum122.root
  root2 := Elkies28.K28R033.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6738, by decide⟩ ⟨6739, by decide⟩ ⟨6740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134760) = [(6738, 2), (6739, 2), (6740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum121 (mem033 Elkies28.K28R033.datum121 hm0) ⟨6738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum122 (mem033 Elkies28.K28R033.datum122 hm1) ⟨6739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum123 (mem033 Elkies28.K28R033.datum123 hm2) ⟨6740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134760

namespace Row134761
local instance : Fact (Nat.Prime 68161) := ⟨Elkies28.K28R033.datum125.prime⟩
noncomputable def split : SplitData 68161 where
  t0 := Elkies28.K28R033.datum125.translatedRoot
  t1 := Elkies28.K28R033.datum126.translatedRoot
  t2 := Elkies28.K28R033.datum127.translatedRoot
  exponent := Elkies28.K28R033.datum125.exponent
  root0 := Elkies28.K28R033.datum125.root
  root1 := Elkies28.K28R033.datum126.root
  root2 := Elkies28.K28R033.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6742, by decide⟩ ⟨6743, by decide⟩ ⟨6744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134761) = [(6742, 2), (6743, 2), (6744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum125 (mem033 Elkies28.K28R033.datum125 hm0) ⟨6742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum126 (mem033 Elkies28.K28R033.datum126 hm1) ⟨6743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum127 (mem033 Elkies28.K28R033.datum127 hm2) ⟨6744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134761

namespace Row134762
local instance : Fact (Nat.Prime 68227) := ⟨Elkies28.K28R033.datum131.prime⟩
noncomputable def split : SplitData 68227 where
  t0 := Elkies28.K28R033.datum131.translatedRoot
  t1 := Elkies28.K28R033.datum132.translatedRoot
  t2 := Elkies28.K28R033.datum133.translatedRoot
  exponent := Elkies28.K28R033.datum131.exponent
  root0 := Elkies28.K28R033.datum131.root
  root1 := Elkies28.K28R033.datum132.root
  root2 := Elkies28.K28R033.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6748, by decide⟩ ⟨6749, by decide⟩ ⟨6750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134762) = [(6748, 2), (6749, 2), (6750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum131 (mem033 Elkies28.K28R033.datum131 hm0) ⟨6748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum132 (mem033 Elkies28.K28R033.datum132 hm1) ⟨6749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum133 (mem033 Elkies28.K28R033.datum133 hm2) ⟨6750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134762

namespace Row134763
local instance : Fact (Nat.Prime 68261) := ⟨Elkies28.K28R033.datum135.prime⟩
noncomputable def split : SplitData 68261 where
  t0 := Elkies28.K28R033.datum135.translatedRoot
  t1 := Elkies28.K28R033.datum136.translatedRoot
  t2 := Elkies28.K28R033.datum137.translatedRoot
  exponent := Elkies28.K28R033.datum135.exponent
  root0 := Elkies28.K28R033.datum135.root
  root1 := Elkies28.K28R033.datum136.root
  root2 := Elkies28.K28R033.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6752, by decide⟩ ⟨6753, by decide⟩ ⟨6754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134763) = [(6752, 2), (6753, 2), (6754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum135 (mem033 Elkies28.K28R033.datum135 hm0) ⟨6752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum136 (mem033 Elkies28.K28R033.datum136 hm1) ⟨6753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum137 (mem033 Elkies28.K28R033.datum137 hm2) ⟨6754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134763

namespace Row134764
local instance : Fact (Nat.Prime 68281) := ⟨Elkies28.K28R033.datum139.prime⟩
noncomputable def split : SplitData 68281 where
  t0 := Elkies28.K28R033.datum139.translatedRoot
  t1 := Elkies28.K28R033.datum140.translatedRoot
  t2 := Elkies28.K28R033.datum141.translatedRoot
  exponent := Elkies28.K28R033.datum139.exponent
  root0 := Elkies28.K28R033.datum139.root
  root1 := Elkies28.K28R033.datum140.root
  root2 := Elkies28.K28R033.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6756, by decide⟩ ⟨6757, by decide⟩ ⟨6758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134764) = [(6756, 2), (6757, 2), (6758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum139 (mem033 Elkies28.K28R033.datum139 hm0) ⟨6756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum140 (mem033 Elkies28.K28R033.datum140 hm1) ⟨6757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum141 (mem033 Elkies28.K28R033.datum141 hm2) ⟨6758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134764

namespace Row134765
local instance : Fact (Nat.Prime 68399) := ⟨Elkies28.K28R033.datum144.prime⟩
noncomputable def split : SplitData 68399 where
  t0 := Elkies28.K28R033.datum144.translatedRoot
  t1 := Elkies28.K28R033.datum145.translatedRoot
  t2 := Elkies28.K28R033.datum146.translatedRoot
  exponent := Elkies28.K28R033.datum144.exponent
  root0 := Elkies28.K28R033.datum144.root
  root1 := Elkies28.K28R033.datum145.root
  root2 := Elkies28.K28R033.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6761, by decide⟩ ⟨6762, by decide⟩ ⟨6763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134765) = [(6761, 2), (6762, 2), (6763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum144 (mem033 Elkies28.K28R033.datum144 hm0) ⟨6761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum145 (mem033 Elkies28.K28R033.datum145 hm1) ⟨6762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum146 (mem033 Elkies28.K28R033.datum146 hm2) ⟨6763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134765

namespace Row134766
local instance : Fact (Nat.Prime 68543) := ⟨Elkies28.K28R033.datum155.prime⟩
noncomputable def split : SplitData 68543 where
  t0 := Elkies28.K28R033.datum155.translatedRoot
  t1 := Elkies28.K28R033.datum156.translatedRoot
  t2 := Elkies28.K28R033.datum157.translatedRoot
  exponent := Elkies28.K28R033.datum155.exponent
  root0 := Elkies28.K28R033.datum155.root
  root1 := Elkies28.K28R033.datum156.root
  root2 := Elkies28.K28R033.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6772, by decide⟩ ⟨6773, by decide⟩ ⟨6774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134766) = [(6772, 2), (6773, 2), (6774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum155 (mem033 Elkies28.K28R033.datum155 hm0) ⟨6772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum156 (mem033 Elkies28.K28R033.datum156 hm1) ⟨6773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum157 (mem033 Elkies28.K28R033.datum157 hm2) ⟨6774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134766

namespace Row134767
local instance : Fact (Nat.Prime 68597) := ⟨Elkies28.K28R033.datum159.prime⟩
noncomputable def split : SplitData 68597 where
  t0 := Elkies28.K28R033.datum159.translatedRoot
  t1 := Elkies28.K28R033.datum160.translatedRoot
  t2 := Elkies28.K28R033.datum161.translatedRoot
  exponent := Elkies28.K28R033.datum159.exponent
  root0 := Elkies28.K28R033.datum159.root
  root1 := Elkies28.K28R033.datum160.root
  root2 := Elkies28.K28R033.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6776, by decide⟩ ⟨6777, by decide⟩ ⟨6778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134767) = [(6776, 2), (6777, 2), (6778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum159 (mem033 Elkies28.K28R033.datum159 hm0) ⟨6776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum160 (mem033 Elkies28.K28R033.datum160 hm1) ⟨6777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum161 (mem033 Elkies28.K28R033.datum161 hm2) ⟨6778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134767

namespace Row134768
local instance : Fact (Nat.Prime 68659) := ⟨Elkies28.K28R033.datum163.prime⟩
noncomputable def split : SplitData 68659 where
  t0 := Elkies28.K28R033.datum163.translatedRoot
  t1 := Elkies28.K28R033.datum164.translatedRoot
  t2 := Elkies28.K28R033.datum165.translatedRoot
  exponent := Elkies28.K28R033.datum163.exponent
  root0 := Elkies28.K28R033.datum163.root
  root1 := Elkies28.K28R033.datum164.root
  root2 := Elkies28.K28R033.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6780, by decide⟩ ⟨6781, by decide⟩ ⟨6782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134768) = [(6780, 2), (6781, 2), (6782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum163 (mem033 Elkies28.K28R033.datum163 hm0) ⟨6780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum164 (mem033 Elkies28.K28R033.datum164 hm1) ⟨6781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum165 (mem033 Elkies28.K28R033.datum165 hm2) ⟨6782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134768

namespace Row134769
local instance : Fact (Nat.Prime 68737) := ⟨Elkies28.K28R033.datum171.prime⟩
noncomputable def split : SplitData 68737 where
  t0 := Elkies28.K28R033.datum171.translatedRoot
  t1 := Elkies28.K28R033.datum172.translatedRoot
  t2 := Elkies28.K28R033.datum173.translatedRoot
  exponent := Elkies28.K28R033.datum171.exponent
  root0 := Elkies28.K28R033.datum171.root
  root1 := Elkies28.K28R033.datum172.root
  root2 := Elkies28.K28R033.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6788, by decide⟩ ⟨6789, by decide⟩ ⟨6790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134769) = [(6788, 2), (6789, 2), (6790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum171 (mem033 Elkies28.K28R033.datum171 hm0) ⟨6788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum172 (mem033 Elkies28.K28R033.datum172 hm1) ⟨6789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum173 (mem033 Elkies28.K28R033.datum173 hm2) ⟨6790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134769

namespace Row134770
local instance : Fact (Nat.Prime 68903) := ⟨Elkies28.K28R033.datum183.prime⟩
noncomputable def split : SplitData 68903 where
  t0 := Elkies28.K28R033.datum183.translatedRoot
  t1 := Elkies28.K28R033.datum184.translatedRoot
  t2 := Elkies28.K28R033.datum185.translatedRoot
  exponent := Elkies28.K28R033.datum183.exponent
  root0 := Elkies28.K28R033.datum183.root
  root1 := Elkies28.K28R033.datum184.root
  root2 := Elkies28.K28R033.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6800, by decide⟩ ⟨6801, by decide⟩ ⟨6802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134770) = [(6800, 2), (6801, 2), (6802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum183 (mem034 Elkies28.K28R033.datum183 hm0) ⟨6800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum184 (mem034 Elkies28.K28R033.datum184 hm1) ⟨6801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum185 (mem034 Elkies28.K28R033.datum185 hm2) ⟨6802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134770

namespace Row134771
local instance : Fact (Nat.Prime 68947) := ⟨Elkies28.K28R033.datum188.prime⟩
noncomputable def split : SplitData 68947 where
  t0 := Elkies28.K28R033.datum188.translatedRoot
  t1 := Elkies28.K28R033.datum189.translatedRoot
  t2 := Elkies28.K28R033.datum190.translatedRoot
  exponent := Elkies28.K28R033.datum188.exponent
  root0 := Elkies28.K28R033.datum188.root
  root1 := Elkies28.K28R033.datum189.root
  root2 := Elkies28.K28R033.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6805, by decide⟩ ⟨6806, by decide⟩ ⟨6807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134771) = [(6805, 2), (6806, 2), (6807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum188 (mem034 Elkies28.K28R033.datum188 hm0) ⟨6805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum189 (mem034 Elkies28.K28R033.datum189 hm1) ⟨6806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum190 (mem034 Elkies28.K28R033.datum190 hm2) ⟨6807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134771

namespace Row134772
local instance : Fact (Nat.Prime 69061) := ⟨Elkies28.K28R033.datum196.prime⟩
noncomputable def split : SplitData 69061 where
  t0 := Elkies28.K28R033.datum196.translatedRoot
  t1 := Elkies28.K28R033.datum197.translatedRoot
  t2 := Elkies28.K28R033.datum198.translatedRoot
  exponent := Elkies28.K28R033.datum196.exponent
  root0 := Elkies28.K28R033.datum196.root
  root1 := Elkies28.K28R033.datum197.root
  root2 := Elkies28.K28R033.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6813, by decide⟩ ⟨6814, by decide⟩ ⟨6815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134772) = [(6813, 2), (6814, 2), (6815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum196 (mem034 Elkies28.K28R033.datum196 hm0) ⟨6813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum197 (mem034 Elkies28.K28R033.datum197 hm1) ⟨6814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum198 (mem034 Elkies28.K28R033.datum198 hm2) ⟨6815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134772

namespace Row134773
local instance : Fact (Nat.Prime 69151) := ⟨Elkies28.K28R034.datum004.prime⟩
noncomputable def split : SplitData 69151 where
  t0 := Elkies28.K28R034.datum004.translatedRoot
  t1 := Elkies28.K28R034.datum005.translatedRoot
  t2 := Elkies28.K28R034.datum006.translatedRoot
  exponent := Elkies28.K28R034.datum004.exponent
  root0 := Elkies28.K28R034.datum004.root
  root1 := Elkies28.K28R034.datum005.root
  root2 := Elkies28.K28R034.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6821, by decide⟩ ⟨6822, by decide⟩ ⟨6823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134773) = [(6821, 2), (6822, 2), (6823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum004 (mem034 Elkies28.K28R034.datum004 hm0) ⟨6821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum005 (mem034 Elkies28.K28R034.datum005 hm1) ⟨6822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum006 (mem034 Elkies28.K28R034.datum006 hm2) ⟨6823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134773

namespace Row134774
local instance : Fact (Nat.Prime 69263) := ⟨Elkies28.K28R034.datum015.prime⟩
noncomputable def split : SplitData 69263 where
  t0 := Elkies28.K28R034.datum015.translatedRoot
  t1 := Elkies28.K28R034.datum016.translatedRoot
  t2 := Elkies28.K28R034.datum017.translatedRoot
  exponent := Elkies28.K28R034.datum015.exponent
  root0 := Elkies28.K28R034.datum015.root
  root1 := Elkies28.K28R034.datum016.root
  root2 := Elkies28.K28R034.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6832, by decide⟩ ⟨6833, by decide⟩ ⟨6834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134774) = [(6832, 2), (6833, 2), (6834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum015 (mem034 Elkies28.K28R034.datum015 hm0) ⟨6832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum016 (mem034 Elkies28.K28R034.datum016 hm1) ⟨6833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum017 (mem034 Elkies28.K28R034.datum017 hm2) ⟨6834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134774

namespace Row134775
local instance : Fact (Nat.Prime 69313) := ⟨Elkies28.K28R034.datum018.prime⟩
noncomputable def split : SplitData 69313 where
  t0 := Elkies28.K28R034.datum018.translatedRoot
  t1 := Elkies28.K28R034.datum019.translatedRoot
  t2 := Elkies28.K28R034.datum020.translatedRoot
  exponent := Elkies28.K28R034.datum018.exponent
  root0 := Elkies28.K28R034.datum018.root
  root1 := Elkies28.K28R034.datum019.root
  root2 := Elkies28.K28R034.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6835, by decide⟩ ⟨6836, by decide⟩ ⟨6837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134775) = [(6835, 2), (6836, 2), (6837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum018 (mem034 Elkies28.K28R034.datum018 hm0) ⟨6835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum019 (mem034 Elkies28.K28R034.datum019 hm1) ⟨6836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum020 (mem034 Elkies28.K28R034.datum020 hm2) ⟨6837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134775

namespace Row134776
local instance : Fact (Nat.Prime 69379) := ⟨Elkies28.K28R034.datum025.prime⟩
noncomputable def split : SplitData 69379 where
  t0 := Elkies28.K28R034.datum025.translatedRoot
  t1 := Elkies28.K28R034.datum026.translatedRoot
  t2 := Elkies28.K28R034.datum027.translatedRoot
  exponent := Elkies28.K28R034.datum025.exponent
  root0 := Elkies28.K28R034.datum025.root
  root1 := Elkies28.K28R034.datum026.root
  root2 := Elkies28.K28R034.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6842, by decide⟩ ⟨6843, by decide⟩ ⟨6844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134776) = [(6842, 2), (6843, 2), (6844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum025 (mem034 Elkies28.K28R034.datum025 hm0) ⟨6842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum026 (mem034 Elkies28.K28R034.datum026 hm1) ⟨6843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum027 (mem034 Elkies28.K28R034.datum027 hm2) ⟨6844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134776

namespace Row134777
local instance : Fact (Nat.Prime 69383) := ⟨Elkies28.K28R034.datum028.prime⟩
noncomputable def split : SplitData 69383 where
  t0 := Elkies28.K28R034.datum028.translatedRoot
  t1 := Elkies28.K28R034.datum029.translatedRoot
  t2 := Elkies28.K28R034.datum030.translatedRoot
  exponent := Elkies28.K28R034.datum028.exponent
  root0 := Elkies28.K28R034.datum028.root
  root1 := Elkies28.K28R034.datum029.root
  root2 := Elkies28.K28R034.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6845, by decide⟩ ⟨6846, by decide⟩ ⟨6847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134777) = [(6845, 2), (6846, 2), (6847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum028 (mem034 Elkies28.K28R034.datum028 hm0) ⟨6845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum029 (mem034 Elkies28.K28R034.datum029 hm1) ⟨6846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum030 (mem034 Elkies28.K28R034.datum030 hm2) ⟨6847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134777

namespace Row134778
local instance : Fact (Nat.Prime 69427) := ⟨Elkies28.K28R034.datum033.prime⟩
noncomputable def split : SplitData 69427 where
  t0 := Elkies28.K28R034.datum033.translatedRoot
  t1 := Elkies28.K28R034.datum034.translatedRoot
  t2 := Elkies28.K28R034.datum035.translatedRoot
  exponent := Elkies28.K28R034.datum033.exponent
  root0 := Elkies28.K28R034.datum033.root
  root1 := Elkies28.K28R034.datum034.root
  root2 := Elkies28.K28R034.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6850, by decide⟩ ⟨6851, by decide⟩ ⟨6852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134778) = [(6850, 2), (6851, 2), (6852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum033 (mem034 Elkies28.K28R034.datum033 hm0) ⟨6850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum034 (mem034 Elkies28.K28R034.datum034 hm1) ⟨6851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum035 (mem034 Elkies28.K28R034.datum035 hm2) ⟨6852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134778

namespace Row134779
local instance : Fact (Nat.Prime 69439) := ⟨Elkies28.K28R034.datum037.prime⟩
noncomputable def split : SplitData 69439 where
  t0 := Elkies28.K28R034.datum037.translatedRoot
  t1 := Elkies28.K28R034.datum038.translatedRoot
  t2 := Elkies28.K28R034.datum039.translatedRoot
  exponent := Elkies28.K28R034.datum037.exponent
  root0 := Elkies28.K28R034.datum037.root
  root1 := Elkies28.K28R034.datum038.root
  root2 := Elkies28.K28R034.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6854, by decide⟩ ⟨6855, by decide⟩ ⟨6856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134779) = [(6854, 2), (6855, 2), (6856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum037 (mem034 Elkies28.K28R034.datum037 hm0) ⟨6854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum038 (mem034 Elkies28.K28R034.datum038 hm1) ⟨6855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum039 (mem034 Elkies28.K28R034.datum039 hm2) ⟨6856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134779

namespace Row134780
local instance : Fact (Nat.Prime 69463) := ⟨Elkies28.K28R034.datum041.prime⟩
noncomputable def split : SplitData 69463 where
  t0 := Elkies28.K28R034.datum041.translatedRoot
  t1 := Elkies28.K28R034.datum042.translatedRoot
  t2 := Elkies28.K28R034.datum043.translatedRoot
  exponent := Elkies28.K28R034.datum041.exponent
  root0 := Elkies28.K28R034.datum041.root
  root1 := Elkies28.K28R034.datum042.root
  root2 := Elkies28.K28R034.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6858, by decide⟩ ⟨6859, by decide⟩ ⟨6860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134780) = [(6858, 2), (6859, 2), (6860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum041 (mem034 Elkies28.K28R034.datum041 hm0) ⟨6858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum042 (mem034 Elkies28.K28R034.datum042 hm1) ⟨6859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum043 (mem034 Elkies28.K28R034.datum043 hm2) ⟨6860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134780

namespace Row134781
local instance : Fact (Nat.Prime 69473) := ⟨Elkies28.K28R034.datum045.prime⟩
noncomputable def split : SplitData 69473 where
  t0 := Elkies28.K28R034.datum045.translatedRoot
  t1 := Elkies28.K28R034.datum046.translatedRoot
  t2 := Elkies28.K28R034.datum047.translatedRoot
  exponent := Elkies28.K28R034.datum045.exponent
  root0 := Elkies28.K28R034.datum045.root
  root1 := Elkies28.K28R034.datum046.root
  root2 := Elkies28.K28R034.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6862, by decide⟩ ⟨6863, by decide⟩ ⟨6864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134781) = [(6862, 2), (6863, 2), (6864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum045 (mem034 Elkies28.K28R034.datum045 hm0) ⟨6862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum046 (mem034 Elkies28.K28R034.datum046 hm1) ⟨6863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum047 (mem034 Elkies28.K28R034.datum047 hm2) ⟨6864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134781

namespace Row134782
local instance : Fact (Nat.Prime 69481) := ⟨Elkies28.K28R034.datum048.prime⟩
noncomputable def split : SplitData 69481 where
  t0 := Elkies28.K28R034.datum048.translatedRoot
  t1 := Elkies28.K28R034.datum049.translatedRoot
  t2 := Elkies28.K28R034.datum050.translatedRoot
  exponent := Elkies28.K28R034.datum048.exponent
  root0 := Elkies28.K28R034.datum048.root
  root1 := Elkies28.K28R034.datum049.root
  root2 := Elkies28.K28R034.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6865, by decide⟩ ⟨6866, by decide⟩ ⟨6867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134782) = [(6865, 2), (6866, 2), (6867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum048 (mem034 Elkies28.K28R034.datum048 hm0) ⟨6865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum049 (mem034 Elkies28.K28R034.datum049 hm1) ⟨6866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum050 (mem034 Elkies28.K28R034.datum050 hm2) ⟨6867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134782

namespace Row134783
local instance : Fact (Nat.Prime 69557) := ⟨Elkies28.K28R034.datum054.prime⟩
noncomputable def split : SplitData 69557 where
  t0 := Elkies28.K28R034.datum054.translatedRoot
  t1 := Elkies28.K28R034.datum055.translatedRoot
  t2 := Elkies28.K28R034.datum056.translatedRoot
  exponent := Elkies28.K28R034.datum054.exponent
  root0 := Elkies28.K28R034.datum054.root
  root1 := Elkies28.K28R034.datum055.root
  root2 := Elkies28.K28R034.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6871, by decide⟩ ⟨6872, by decide⟩ ⟨6873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134783) = [(6871, 2), (6872, 2), (6873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum054 (mem034 Elkies28.K28R034.datum054 hm0) ⟨6871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum055 (mem034 Elkies28.K28R034.datum055 hm1) ⟨6872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum056 (mem034 Elkies28.K28R034.datum056 hm2) ⟨6873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134783

namespace Row134784
local instance : Fact (Nat.Prime 69661) := ⟨Elkies28.K28R034.datum059.prime⟩
noncomputable def split : SplitData 69661 where
  t0 := Elkies28.K28R034.datum059.translatedRoot
  t1 := Elkies28.K28R034.datum060.translatedRoot
  t2 := Elkies28.K28R034.datum061.translatedRoot
  exponent := Elkies28.K28R034.datum059.exponent
  root0 := Elkies28.K28R034.datum059.root
  root1 := Elkies28.K28R034.datum060.root
  root2 := Elkies28.K28R034.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6876, by decide⟩ ⟨6877, by decide⟩ ⟨6878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134784) = [(6876, 2), (6877, 2), (6878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum059 (mem034 Elkies28.K28R034.datum059 hm0) ⟨6876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum060 (mem034 Elkies28.K28R034.datum060 hm1) ⟨6877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum061 (mem034 Elkies28.K28R034.datum061 hm2) ⟨6878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134784

namespace Row134785
local instance : Fact (Nat.Prime 69829) := ⟨Elkies28.K28R034.datum070.prime⟩
noncomputable def split : SplitData 69829 where
  t0 := Elkies28.K28R034.datum070.translatedRoot
  t1 := Elkies28.K28R034.datum071.translatedRoot
  t2 := Elkies28.K28R034.datum072.translatedRoot
  exponent := Elkies28.K28R034.datum070.exponent
  root0 := Elkies28.K28R034.datum070.root
  root1 := Elkies28.K28R034.datum071.root
  root2 := Elkies28.K28R034.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6887, by decide⟩ ⟨6888, by decide⟩ ⟨6889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134785) = [(6887, 2), (6888, 2), (6889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum070 (mem034 Elkies28.K28R034.datum070 hm0) ⟨6887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum071 (mem034 Elkies28.K28R034.datum071 hm1) ⟨6888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum072 (mem034 Elkies28.K28R034.datum072 hm2) ⟨6889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134785

namespace Row134786
local instance : Fact (Nat.Prime 69899) := ⟨Elkies28.K28R034.datum076.prime⟩
noncomputable def split : SplitData 69899 where
  t0 := Elkies28.K28R034.datum076.translatedRoot
  t1 := Elkies28.K28R034.datum077.translatedRoot
  t2 := Elkies28.K28R034.datum078.translatedRoot
  exponent := Elkies28.K28R034.datum076.exponent
  root0 := Elkies28.K28R034.datum076.root
  root1 := Elkies28.K28R034.datum077.root
  root2 := Elkies28.K28R034.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6893, by decide⟩ ⟨6894, by decide⟩ ⟨6895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134786) = [(6893, 2), (6894, 2), (6895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum076 (mem034 Elkies28.K28R034.datum076 hm0) ⟨6893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum077 (mem034 Elkies28.K28R034.datum077 hm1) ⟨6894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum078 (mem034 Elkies28.K28R034.datum078 hm2) ⟨6895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134786

namespace Row134787
local instance : Fact (Nat.Prime 69991) := ⟨Elkies28.K28R034.datum082.prime⟩
noncomputable def split : SplitData 69991 where
  t0 := Elkies28.K28R034.datum082.translatedRoot
  t1 := Elkies28.K28R034.datum083.translatedRoot
  t2 := Elkies28.K28R034.datum084.translatedRoot
  exponent := Elkies28.K28R034.datum082.exponent
  root0 := Elkies28.K28R034.datum082.root
  root1 := Elkies28.K28R034.datum083.root
  root2 := Elkies28.K28R034.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6899, by decide⟩ ⟨6900, by decide⟩ ⟨6901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134787) = [(6899, 2), (6900, 2), (6901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum082 (mem034 Elkies28.K28R034.datum082 hm0) ⟨6899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum083 (mem034 Elkies28.K28R034.datum083 hm1) ⟨6900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum084 (mem034 Elkies28.K28R034.datum084 hm2) ⟨6901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134787

namespace Row134788
local instance : Fact (Nat.Prime 70003) := ⟨Elkies28.K28R034.datum087.prime⟩
noncomputable def split : SplitData 70003 where
  t0 := Elkies28.K28R034.datum087.translatedRoot
  t1 := Elkies28.K28R034.datum088.translatedRoot
  t2 := Elkies28.K28R034.datum089.translatedRoot
  exponent := Elkies28.K28R034.datum087.exponent
  root0 := Elkies28.K28R034.datum087.root
  root1 := Elkies28.K28R034.datum088.root
  root2 := Elkies28.K28R034.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6904, by decide⟩ ⟨6905, by decide⟩ ⟨6906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134788) = [(6904, 2), (6905, 2), (6906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum087 (mem034 Elkies28.K28R034.datum087 hm0) ⟨6904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum088 (mem034 Elkies28.K28R034.datum088 hm1) ⟨6905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum089 (mem034 Elkies28.K28R034.datum089 hm2) ⟨6906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134788

namespace Row134789
local instance : Fact (Nat.Prime 70039) := ⟨Elkies28.K28R034.datum092.prime⟩
noncomputable def split : SplitData 70039 where
  t0 := Elkies28.K28R034.datum092.translatedRoot
  t1 := Elkies28.K28R034.datum093.translatedRoot
  t2 := Elkies28.K28R034.datum094.translatedRoot
  exponent := Elkies28.K28R034.datum092.exponent
  root0 := Elkies28.K28R034.datum092.root
  root1 := Elkies28.K28R034.datum093.root
  root2 := Elkies28.K28R034.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6909, by decide⟩ ⟨6910, by decide⟩ ⟨6911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134789) = [(6909, 2), (6910, 2), (6911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum092 (mem034 Elkies28.K28R034.datum092 hm0) ⟨6909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum093 (mem034 Elkies28.K28R034.datum093 hm1) ⟨6910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum094 (mem034 Elkies28.K28R034.datum094 hm2) ⟨6911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134789

namespace Row134790
local instance : Fact (Nat.Prime 70079) := ⟨Elkies28.K28R034.datum096.prime⟩
noncomputable def split : SplitData 70079 where
  t0 := Elkies28.K28R034.datum096.translatedRoot
  t1 := Elkies28.K28R034.datum097.translatedRoot
  t2 := Elkies28.K28R034.datum098.translatedRoot
  exponent := Elkies28.K28R034.datum096.exponent
  root0 := Elkies28.K28R034.datum096.root
  root1 := Elkies28.K28R034.datum097.root
  root2 := Elkies28.K28R034.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6913, by decide⟩ ⟨6914, by decide⟩ ⟨6915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134790) = [(6913, 2), (6914, 2), (6915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum096 (mem034 Elkies28.K28R034.datum096 hm0) ⟨6913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum097 (mem034 Elkies28.K28R034.datum097 hm1) ⟨6914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum098 (mem034 Elkies28.K28R034.datum098 hm2) ⟨6915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134790

namespace Row134791
local instance : Fact (Nat.Prime 70123) := ⟨Elkies28.K28R034.datum101.prime⟩
noncomputable def split : SplitData 70123 where
  t0 := Elkies28.K28R034.datum101.translatedRoot
  t1 := Elkies28.K28R034.datum102.translatedRoot
  t2 := Elkies28.K28R034.datum103.translatedRoot
  exponent := Elkies28.K28R034.datum101.exponent
  root0 := Elkies28.K28R034.datum101.root
  root1 := Elkies28.K28R034.datum102.root
  root2 := Elkies28.K28R034.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6918, by decide⟩ ⟨6919, by decide⟩ ⟨6920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134791) = [(6918, 2), (6919, 2), (6920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum101 (mem034 Elkies28.K28R034.datum101 hm0) ⟨6918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum102 (mem034 Elkies28.K28R034.datum102 hm1) ⟨6919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum103 (mem034 Elkies28.K28R034.datum103 hm2) ⟨6920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134791

namespace Row134792
local instance : Fact (Nat.Prime 70141) := ⟨Elkies28.K28R034.datum105.prime⟩
noncomputable def split : SplitData 70141 where
  t0 := Elkies28.K28R034.datum105.translatedRoot
  t1 := Elkies28.K28R034.datum106.translatedRoot
  t2 := Elkies28.K28R034.datum107.translatedRoot
  exponent := Elkies28.K28R034.datum105.exponent
  root0 := Elkies28.K28R034.datum105.root
  root1 := Elkies28.K28R034.datum106.root
  root2 := Elkies28.K28R034.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6922, by decide⟩ ⟨6923, by decide⟩ ⟨6924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134792) = [(6922, 2), (6923, 2), (6924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum105 (mem034 Elkies28.K28R034.datum105 hm0) ⟨6922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum106 (mem034 Elkies28.K28R034.datum106 hm1) ⟨6923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum107 (mem034 Elkies28.K28R034.datum107 hm2) ⟨6924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134792

namespace Row134793
local instance : Fact (Nat.Prime 70181) := ⟨Elkies28.K28R034.datum111.prime⟩
noncomputable def split : SplitData 70181 where
  t0 := Elkies28.K28R034.datum111.translatedRoot
  t1 := Elkies28.K28R034.datum112.translatedRoot
  t2 := Elkies28.K28R034.datum113.translatedRoot
  exponent := Elkies28.K28R034.datum111.exponent
  root0 := Elkies28.K28R034.datum111.root
  root1 := Elkies28.K28R034.datum112.root
  root2 := Elkies28.K28R034.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6928, by decide⟩ ⟨6929, by decide⟩ ⟨6930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134793) = [(6928, 2), (6929, 2), (6930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum111 (mem034 Elkies28.K28R034.datum111 hm0) ⟨6928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum112 (mem034 Elkies28.K28R034.datum112 hm1) ⟨6929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum113 (mem034 Elkies28.K28R034.datum113 hm2) ⟨6930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134793

namespace Row134794
local instance : Fact (Nat.Prime 70223) := ⟨Elkies28.K28R034.datum117.prime⟩
noncomputable def split : SplitData 70223 where
  t0 := Elkies28.K28R034.datum117.translatedRoot
  t1 := Elkies28.K28R034.datum118.translatedRoot
  t2 := Elkies28.K28R034.datum119.translatedRoot
  exponent := Elkies28.K28R034.datum117.exponent
  root0 := Elkies28.K28R034.datum117.root
  root1 := Elkies28.K28R034.datum118.root
  root2 := Elkies28.K28R034.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6934, by decide⟩ ⟨6935, by decide⟩ ⟨6936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134794) = [(6934, 2), (6935, 2), (6936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum117 (mem034 Elkies28.K28R034.datum117 hm0) ⟨6934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum118 (mem034 Elkies28.K28R034.datum118 hm1) ⟨6935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum119 (mem034 Elkies28.K28R034.datum119 hm2) ⟨6936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134794

namespace Row134795
local instance : Fact (Nat.Prime 70439) := ⟨Elkies28.K28R034.datum128.prime⟩
noncomputable def split : SplitData 70439 where
  t0 := Elkies28.K28R034.datum128.translatedRoot
  t1 := Elkies28.K28R034.datum129.translatedRoot
  t2 := Elkies28.K28R034.datum130.translatedRoot
  exponent := Elkies28.K28R034.datum128.exponent
  root0 := Elkies28.K28R034.datum128.root
  root1 := Elkies28.K28R034.datum129.root
  root2 := Elkies28.K28R034.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6945, by decide⟩ ⟨6946, by decide⟩ ⟨6947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134795) = [(6945, 2), (6946, 2), (6947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum128 (mem034 Elkies28.K28R034.datum128 hm0) ⟨6945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum129 (mem034 Elkies28.K28R034.datum129 hm1) ⟨6946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum130 (mem034 Elkies28.K28R034.datum130 hm2) ⟨6947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134795

namespace Row134796
local instance : Fact (Nat.Prime 70451) := ⟨Elkies28.K28R034.datum131.prime⟩
noncomputable def split : SplitData 70451 where
  t0 := Elkies28.K28R034.datum131.translatedRoot
  t1 := Elkies28.K28R034.datum132.translatedRoot
  t2 := Elkies28.K28R034.datum133.translatedRoot
  exponent := Elkies28.K28R034.datum131.exponent
  root0 := Elkies28.K28R034.datum131.root
  root1 := Elkies28.K28R034.datum132.root
  root2 := Elkies28.K28R034.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6948, by decide⟩ ⟨6949, by decide⟩ ⟨6950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134796) = [(6948, 2), (6949, 2), (6950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum131 (mem034 Elkies28.K28R034.datum131 hm0) ⟨6948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum132 (mem034 Elkies28.K28R034.datum132 hm1) ⟨6949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum133 (mem034 Elkies28.K28R034.datum133 hm2) ⟨6950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134796

namespace Row134797
local instance : Fact (Nat.Prime 70457) := ⟨Elkies28.K28R034.datum134.prime⟩
noncomputable def split : SplitData 70457 where
  t0 := Elkies28.K28R034.datum134.translatedRoot
  t1 := Elkies28.K28R034.datum135.translatedRoot
  t2 := Elkies28.K28R034.datum136.translatedRoot
  exponent := Elkies28.K28R034.datum134.exponent
  root0 := Elkies28.K28R034.datum134.root
  root1 := Elkies28.K28R034.datum135.root
  root2 := Elkies28.K28R034.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6951, by decide⟩ ⟨6952, by decide⟩ ⟨6953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134797) = [(6951, 2), (6952, 2), (6953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum134 (mem034 Elkies28.K28R034.datum134 hm0) ⟨6951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum135 (mem034 Elkies28.K28R034.datum135 hm1) ⟨6952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum136 (mem034 Elkies28.K28R034.datum136 hm2) ⟨6953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134797

namespace Row134798
local instance : Fact (Nat.Prime 70487) := ⟨Elkies28.K28R034.datum139.prime⟩
noncomputable def split : SplitData 70487 where
  t0 := Elkies28.K28R034.datum139.translatedRoot
  t1 := Elkies28.K28R034.datum140.translatedRoot
  t2 := Elkies28.K28R034.datum141.translatedRoot
  exponent := Elkies28.K28R034.datum139.exponent
  root0 := Elkies28.K28R034.datum139.root
  root1 := Elkies28.K28R034.datum140.root
  root2 := Elkies28.K28R034.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6956, by decide⟩ ⟨6957, by decide⟩ ⟨6958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134798) = [(6956, 2), (6957, 2), (6958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum139 (mem034 Elkies28.K28R034.datum139 hm0) ⟨6956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum140 (mem034 Elkies28.K28R034.datum140 hm1) ⟨6957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum141 (mem034 Elkies28.K28R034.datum141 hm2) ⟨6958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134798

namespace Row134799
local instance : Fact (Nat.Prime 70627) := ⟨Elkies28.K28R034.datum149.prime⟩
noncomputable def split : SplitData 70627 where
  t0 := Elkies28.K28R034.datum149.translatedRoot
  t1 := Elkies28.K28R034.datum150.translatedRoot
  t2 := Elkies28.K28R034.datum151.translatedRoot
  exponent := Elkies28.K28R034.datum149.exponent
  root0 := Elkies28.K28R034.datum149.root
  root1 := Elkies28.K28R034.datum150.root
  root2 := Elkies28.K28R034.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6966, by decide⟩ ⟨6967, by decide⟩ ⟨6968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134799) = [(6966, 2), (6967, 2), (6968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum149 (mem034 Elkies28.K28R034.datum149 hm0) ⟨6966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum150 (mem034 Elkies28.K28R034.datum150 hm1) ⟨6967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum151 (mem034 Elkies28.K28R034.datum151 hm2) ⟨6968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134799

namespace Row134800
local instance : Fact (Nat.Prime 70639) := ⟨Elkies28.K28R034.datum152.prime⟩
noncomputable def split : SplitData 70639 where
  t0 := Elkies28.K28R034.datum152.translatedRoot
  t1 := Elkies28.K28R034.datum153.translatedRoot
  t2 := Elkies28.K28R034.datum154.translatedRoot
  exponent := Elkies28.K28R034.datum152.exponent
  root0 := Elkies28.K28R034.datum152.root
  root1 := Elkies28.K28R034.datum153.root
  root2 := Elkies28.K28R034.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6969, by decide⟩ ⟨6970, by decide⟩ ⟨6971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134800) = [(6969, 2), (6970, 2), (6971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum152 (mem034 Elkies28.K28R034.datum152 hm0) ⟨6969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum153 (mem034 Elkies28.K28R034.datum153 hm1) ⟨6970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum154 (mem034 Elkies28.K28R034.datum154 hm2) ⟨6971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134800

namespace Row134801
local instance : Fact (Nat.Prime 70843) := ⟨Elkies28.K28R034.datum159.prime⟩
noncomputable def split : SplitData 70843 where
  t0 := Elkies28.K28R034.datum159.translatedRoot
  t1 := Elkies28.K28R034.datum160.translatedRoot
  t2 := Elkies28.K28R034.datum161.translatedRoot
  exponent := Elkies28.K28R034.datum159.exponent
  root0 := Elkies28.K28R034.datum159.root
  root1 := Elkies28.K28R034.datum160.root
  root2 := Elkies28.K28R034.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6976, by decide⟩ ⟨6977, by decide⟩ ⟨6978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134801) = [(6976, 2), (6977, 2), (6978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum159 (mem034 Elkies28.K28R034.datum159 hm0) ⟨6976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum160 (mem034 Elkies28.K28R034.datum160 hm1) ⟨6977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum161 (mem034 Elkies28.K28R034.datum161 hm2) ⟨6978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134801

namespace Row134802
local instance : Fact (Nat.Prime 70867) := ⟨Elkies28.K28R034.datum164.prime⟩
noncomputable def split : SplitData 70867 where
  t0 := Elkies28.K28R034.datum164.translatedRoot
  t1 := Elkies28.K28R034.datum165.translatedRoot
  t2 := Elkies28.K28R034.datum166.translatedRoot
  exponent := Elkies28.K28R034.datum164.exponent
  root0 := Elkies28.K28R034.datum164.root
  root1 := Elkies28.K28R034.datum165.root
  root2 := Elkies28.K28R034.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6981, by decide⟩ ⟨6982, by decide⟩ ⟨6983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134802) = [(6981, 2), (6982, 2), (6983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum164 (mem034 Elkies28.K28R034.datum164 hm0) ⟨6981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum165 (mem034 Elkies28.K28R034.datum165 hm1) ⟨6982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum166 (mem034 Elkies28.K28R034.datum166 hm2) ⟨6983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134802

namespace Row134803
local instance : Fact (Nat.Prime 70879) := ⟨Elkies28.K28R034.datum168.prime⟩
noncomputable def split : SplitData 70879 where
  t0 := Elkies28.K28R034.datum168.translatedRoot
  t1 := Elkies28.K28R034.datum169.translatedRoot
  t2 := Elkies28.K28R034.datum170.translatedRoot
  exponent := Elkies28.K28R034.datum168.exponent
  root0 := Elkies28.K28R034.datum168.root
  root1 := Elkies28.K28R034.datum169.root
  root2 := Elkies28.K28R034.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6985, by decide⟩ ⟨6986, by decide⟩ ⟨6987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134803) = [(6985, 2), (6986, 2), (6987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum168 (mem034 Elkies28.K28R034.datum168 hm0) ⟨6985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum169 (mem034 Elkies28.K28R034.datum169 hm1) ⟨6986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum170 (mem034 Elkies28.K28R034.datum170 hm2) ⟨6987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134803

namespace Row134804
local instance : Fact (Nat.Prime 70891) := ⟨Elkies28.K28R034.datum171.prime⟩
noncomputable def split : SplitData 70891 where
  t0 := Elkies28.K28R034.datum171.translatedRoot
  t1 := Elkies28.K28R034.datum172.translatedRoot
  t2 := Elkies28.K28R034.datum173.translatedRoot
  exponent := Elkies28.K28R034.datum171.exponent
  root0 := Elkies28.K28R034.datum171.root
  root1 := Elkies28.K28R034.datum172.root
  root2 := Elkies28.K28R034.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6988, by decide⟩ ⟨6989, by decide⟩ ⟨6990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134804) = [(6988, 2), (6989, 2), (6990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ Elkies28.K28C034.rawData := by simp [Elkies28.K28C034.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum171 (mem034 Elkies28.K28R034.datum171 hm0) ⟨6988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum172 (mem034 Elkies28.K28R034.datum172 hm1) ⟨6989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum173 (mem034 Elkies28.K28R034.datum173 hm2) ⟨6990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134804

namespace Row134805
local instance : Fact (Nat.Prime 71023) := ⟨Elkies28.K28R034.datum183.prime⟩
noncomputable def split : SplitData 71023 where
  t0 := Elkies28.K28R034.datum183.translatedRoot
  t1 := Elkies28.K28R034.datum184.translatedRoot
  t2 := Elkies28.K28R034.datum185.translatedRoot
  exponent := Elkies28.K28R034.datum183.exponent
  root0 := Elkies28.K28R034.datum183.root
  root1 := Elkies28.K28R034.datum184.root
  root2 := Elkies28.K28R034.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7000, by decide⟩ ⟨7001, by decide⟩ ⟨7002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134805) = [(7000, 2), (7001, 2), (7002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum183 (mem035 Elkies28.K28R034.datum183 hm0) ⟨7000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum184 (mem035 Elkies28.K28R034.datum184 hm1) ⟨7001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum185 (mem035 Elkies28.K28R034.datum185 hm2) ⟨7002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134805

namespace Row134806
local instance : Fact (Nat.Prime 71039) := ⟨Elkies28.K28R034.datum186.prime⟩
noncomputable def split : SplitData 71039 where
  t0 := Elkies28.K28R034.datum186.translatedRoot
  t1 := Elkies28.K28R034.datum187.translatedRoot
  t2 := Elkies28.K28R034.datum188.translatedRoot
  exponent := Elkies28.K28R034.datum186.exponent
  root0 := Elkies28.K28R034.datum186.root
  root1 := Elkies28.K28R034.datum187.root
  root2 := Elkies28.K28R034.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7003, by decide⟩ ⟨7004, by decide⟩ ⟨7005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134806) = [(7003, 2), (7004, 2), (7005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum186 (mem035 Elkies28.K28R034.datum186 hm0) ⟨7003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum187 (mem035 Elkies28.K28R034.datum187 hm1) ⟨7004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum188 (mem035 Elkies28.K28R034.datum188 hm2) ⟨7005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134806

namespace Row134807
local instance : Fact (Nat.Prime 71059) := ⟨Elkies28.K28R034.datum189.prime⟩
noncomputable def split : SplitData 71059 where
  t0 := Elkies28.K28R034.datum189.translatedRoot
  t1 := Elkies28.K28R034.datum190.translatedRoot
  t2 := Elkies28.K28R034.datum191.translatedRoot
  exponent := Elkies28.K28R034.datum189.exponent
  root0 := Elkies28.K28R034.datum189.root
  root1 := Elkies28.K28R034.datum190.root
  root2 := Elkies28.K28R034.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7006, by decide⟩ ⟨7007, by decide⟩ ⟨7008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134807) = [(7006, 2), (7007, 2), (7008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum189 (mem035 Elkies28.K28R034.datum189 hm0) ⟨7006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum190 (mem035 Elkies28.K28R034.datum190 hm1) ⟨7007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum191 (mem035 Elkies28.K28R034.datum191 hm2) ⟨7008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134807

namespace Row134808
local instance : Fact (Nat.Prime 71129) := ⟨Elkies28.K28R034.datum195.prime⟩
noncomputable def split : SplitData 71129 where
  t0 := Elkies28.K28R034.datum195.translatedRoot
  t1 := Elkies28.K28R034.datum196.translatedRoot
  t2 := Elkies28.K28R034.datum197.translatedRoot
  exponent := Elkies28.K28R034.datum195.exponent
  root0 := Elkies28.K28R034.datum195.root
  root1 := Elkies28.K28R034.datum196.root
  root2 := Elkies28.K28R034.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7012, by decide⟩ ⟨7013, by decide⟩ ⟨7014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134808) = [(7012, 2), (7013, 2), (7014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R034.datum195 (mem035 Elkies28.K28R034.datum195 hm0) ⟨7012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum196 (mem035 Elkies28.K28R034.datum196 hm1) ⟨7013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R034.datum197 (mem035 Elkies28.K28R034.datum197 hm2) ⟨7014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134808

namespace Row134809
local instance : Fact (Nat.Prime 71237) := ⟨Elkies28.K28R035.datum005.prime⟩
noncomputable def split : SplitData 71237 where
  t0 := Elkies28.K28R035.datum005.translatedRoot
  t1 := Elkies28.K28R035.datum006.translatedRoot
  t2 := Elkies28.K28R035.datum007.translatedRoot
  exponent := Elkies28.K28R035.datum005.exponent
  root0 := Elkies28.K28R035.datum005.root
  root1 := Elkies28.K28R035.datum006.root
  root2 := Elkies28.K28R035.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7022, by decide⟩ ⟨7023, by decide⟩ ⟨7024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134809) = [(7022, 2), (7023, 2), (7024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum005 (mem035 Elkies28.K28R035.datum005 hm0) ⟨7022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum006 (mem035 Elkies28.K28R035.datum006 hm1) ⟨7023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum007 (mem035 Elkies28.K28R035.datum007 hm2) ⟨7024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134809

namespace Row134810
local instance : Fact (Nat.Prime 71333) := ⟨Elkies28.K28R035.datum015.prime⟩
noncomputable def split : SplitData 71333 where
  t0 := Elkies28.K28R035.datum015.translatedRoot
  t1 := Elkies28.K28R035.datum016.translatedRoot
  t2 := Elkies28.K28R035.datum017.translatedRoot
  exponent := Elkies28.K28R035.datum015.exponent
  root0 := Elkies28.K28R035.datum015.root
  root1 := Elkies28.K28R035.datum016.root
  root2 := Elkies28.K28R035.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7032, by decide⟩ ⟨7033, by decide⟩ ⟨7034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134810) = [(7032, 2), (7033, 2), (7034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum015 (mem035 Elkies28.K28R035.datum015 hm0) ⟨7032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum016 (mem035 Elkies28.K28R035.datum016 hm1) ⟨7033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum017 (mem035 Elkies28.K28R035.datum017 hm2) ⟨7034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134810

namespace Row134811
local instance : Fact (Nat.Prime 71359) := ⟨Elkies28.K28R035.datum022.prime⟩
noncomputable def split : SplitData 71359 where
  t0 := Elkies28.K28R035.datum022.translatedRoot
  t1 := Elkies28.K28R035.datum023.translatedRoot
  t2 := Elkies28.K28R035.datum024.translatedRoot
  exponent := Elkies28.K28R035.datum022.exponent
  root0 := Elkies28.K28R035.datum022.root
  root1 := Elkies28.K28R035.datum023.root
  root2 := Elkies28.K28R035.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7039, by decide⟩ ⟨7040, by decide⟩ ⟨7041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134811) = [(7039, 2), (7040, 2), (7041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum022 (mem035 Elkies28.K28R035.datum022 hm0) ⟨7039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum023 (mem035 Elkies28.K28R035.datum023 hm1) ⟨7040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum024 (mem035 Elkies28.K28R035.datum024 hm2) ⟨7041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134811

namespace Row134812
local instance : Fact (Nat.Prime 71399) := ⟨Elkies28.K28R035.datum026.prime⟩
noncomputable def split : SplitData 71399 where
  t0 := Elkies28.K28R035.datum026.translatedRoot
  t1 := Elkies28.K28R035.datum027.translatedRoot
  t2 := Elkies28.K28R035.datum028.translatedRoot
  exponent := Elkies28.K28R035.datum026.exponent
  root0 := Elkies28.K28R035.datum026.root
  root1 := Elkies28.K28R035.datum027.root
  root2 := Elkies28.K28R035.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7043, by decide⟩ ⟨7044, by decide⟩ ⟨7045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134812) = [(7043, 2), (7044, 2), (7045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum026 (mem035 Elkies28.K28R035.datum026 hm0) ⟨7043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum027 (mem035 Elkies28.K28R035.datum027 hm1) ⟨7044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum028 (mem035 Elkies28.K28R035.datum028 hm2) ⟨7045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134812

namespace Row134813
local instance : Fact (Nat.Prime 71411) := ⟨Elkies28.K28R035.datum029.prime⟩
noncomputable def split : SplitData 71411 where
  t0 := Elkies28.K28R035.datum029.translatedRoot
  t1 := Elkies28.K28R035.datum030.translatedRoot
  t2 := Elkies28.K28R035.datum031.translatedRoot
  exponent := Elkies28.K28R035.datum029.exponent
  root0 := Elkies28.K28R035.datum029.root
  root1 := Elkies28.K28R035.datum030.root
  root2 := Elkies28.K28R035.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7046, by decide⟩ ⟨7047, by decide⟩ ⟨7048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134813) = [(7046, 2), (7047, 2), (7048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum029 (mem035 Elkies28.K28R035.datum029 hm0) ⟨7046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum030 (mem035 Elkies28.K28R035.datum030 hm1) ⟨7047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum031 (mem035 Elkies28.K28R035.datum031 hm2) ⟨7048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134813

namespace Row134814
local instance : Fact (Nat.Prime 71537) := ⟨Elkies28.K28R035.datum037.prime⟩
noncomputable def split : SplitData 71537 where
  t0 := Elkies28.K28R035.datum037.translatedRoot
  t1 := Elkies28.K28R035.datum038.translatedRoot
  t2 := Elkies28.K28R035.datum039.translatedRoot
  exponent := Elkies28.K28R035.datum037.exponent
  root0 := Elkies28.K28R035.datum037.root
  root1 := Elkies28.K28R035.datum038.root
  root2 := Elkies28.K28R035.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7054, by decide⟩ ⟨7055, by decide⟩ ⟨7056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134814) = [(7054, 2), (7055, 2), (7056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum037 (mem035 Elkies28.K28R035.datum037 hm0) ⟨7054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum038 (mem035 Elkies28.K28R035.datum038 hm1) ⟨7055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum039 (mem035 Elkies28.K28R035.datum039 hm2) ⟨7056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134814

namespace Row134815
local instance : Fact (Nat.Prime 71593) := ⟨Elkies28.K28R035.datum043.prime⟩
noncomputable def split : SplitData 71593 where
  t0 := Elkies28.K28R035.datum043.translatedRoot
  t1 := Elkies28.K28R035.datum044.translatedRoot
  t2 := Elkies28.K28R035.datum045.translatedRoot
  exponent := Elkies28.K28R035.datum043.exponent
  root0 := Elkies28.K28R035.datum043.root
  root1 := Elkies28.K28R035.datum044.root
  root2 := Elkies28.K28R035.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7060, by decide⟩ ⟨7061, by decide⟩ ⟨7062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134815) = [(7060, 2), (7061, 2), (7062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum043 (mem035 Elkies28.K28R035.datum043 hm0) ⟨7060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum044 (mem035 Elkies28.K28R035.datum044 hm1) ⟨7061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum045 (mem035 Elkies28.K28R035.datum045 hm2) ⟨7062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134815

namespace Row134816
local instance : Fact (Nat.Prime 71647) := ⟨Elkies28.K28R035.datum047.prime⟩
noncomputable def split : SplitData 71647 where
  t0 := Elkies28.K28R035.datum047.translatedRoot
  t1 := Elkies28.K28R035.datum048.translatedRoot
  t2 := Elkies28.K28R035.datum049.translatedRoot
  exponent := Elkies28.K28R035.datum047.exponent
  root0 := Elkies28.K28R035.datum047.root
  root1 := Elkies28.K28R035.datum048.root
  root2 := Elkies28.K28R035.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7064, by decide⟩ ⟨7065, by decide⟩ ⟨7066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134816) = [(7064, 2), (7065, 2), (7066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum047 (mem035 Elkies28.K28R035.datum047 hm0) ⟨7064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum048 (mem035 Elkies28.K28R035.datum048 hm1) ⟨7065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum049 (mem035 Elkies28.K28R035.datum049 hm2) ⟨7066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134816

namespace Row134817
local instance : Fact (Nat.Prime 71671) := ⟨Elkies28.K28R035.datum051.prime⟩
noncomputable def split : SplitData 71671 where
  t0 := Elkies28.K28R035.datum051.translatedRoot
  t1 := Elkies28.K28R035.datum052.translatedRoot
  t2 := Elkies28.K28R035.datum053.translatedRoot
  exponent := Elkies28.K28R035.datum051.exponent
  root0 := Elkies28.K28R035.datum051.root
  root1 := Elkies28.K28R035.datum052.root
  root2 := Elkies28.K28R035.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7068, by decide⟩ ⟨7069, by decide⟩ ⟨7070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134817) = [(7068, 2), (7069, 2), (7070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum051 (mem035 Elkies28.K28R035.datum051 hm0) ⟨7068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum052 (mem035 Elkies28.K28R035.datum052 hm1) ⟨7069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum053 (mem035 Elkies28.K28R035.datum053 hm2) ⟨7070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134817

namespace Row134818
local instance : Fact (Nat.Prime 71741) := ⟨Elkies28.K28R035.datum057.prime⟩
noncomputable def split : SplitData 71741 where
  t0 := Elkies28.K28R035.datum057.translatedRoot
  t1 := Elkies28.K28R035.datum058.translatedRoot
  t2 := Elkies28.K28R035.datum059.translatedRoot
  exponent := Elkies28.K28R035.datum057.exponent
  root0 := Elkies28.K28R035.datum057.root
  root1 := Elkies28.K28R035.datum058.root
  root2 := Elkies28.K28R035.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7074, by decide⟩ ⟨7075, by decide⟩ ⟨7076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134818) = [(7074, 2), (7075, 2), (7076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum057 (mem035 Elkies28.K28R035.datum057 hm0) ⟨7074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum058 (mem035 Elkies28.K28R035.datum058 hm1) ⟨7075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum059 (mem035 Elkies28.K28R035.datum059 hm2) ⟨7076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134818

namespace Row134819
local instance : Fact (Nat.Prime 71821) := ⟨Elkies28.K28R035.datum065.prime⟩
noncomputable def split : SplitData 71821 where
  t0 := Elkies28.K28R035.datum065.translatedRoot
  t1 := Elkies28.K28R035.datum066.translatedRoot
  t2 := Elkies28.K28R035.datum067.translatedRoot
  exponent := Elkies28.K28R035.datum065.exponent
  root0 := Elkies28.K28R035.datum065.root
  root1 := Elkies28.K28R035.datum066.root
  root2 := Elkies28.K28R035.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7082, by decide⟩ ⟨7083, by decide⟩ ⟨7084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134819) = [(7082, 2), (7083, 2), (7084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum065 (mem035 Elkies28.K28R035.datum065 hm0) ⟨7082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum066 (mem035 Elkies28.K28R035.datum066 hm1) ⟨7083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum067 (mem035 Elkies28.K28R035.datum067 hm2) ⟨7084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134819

namespace Row134820
local instance : Fact (Nat.Prime 71849) := ⟨Elkies28.K28R035.datum069.prime⟩
noncomputable def split : SplitData 71849 where
  t0 := Elkies28.K28R035.datum069.translatedRoot
  t1 := Elkies28.K28R035.datum070.translatedRoot
  t2 := Elkies28.K28R035.datum071.translatedRoot
  exponent := Elkies28.K28R035.datum069.exponent
  root0 := Elkies28.K28R035.datum069.root
  root1 := Elkies28.K28R035.datum070.root
  root2 := Elkies28.K28R035.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7086, by decide⟩ ⟨7087, by decide⟩ ⟨7088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134820) = [(7086, 2), (7087, 2), (7088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum069 (mem035 Elkies28.K28R035.datum069 hm0) ⟨7086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum070 (mem035 Elkies28.K28R035.datum070 hm1) ⟨7087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum071 (mem035 Elkies28.K28R035.datum071 hm2) ⟨7088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134820

namespace Row134821
local instance : Fact (Nat.Prime 71861) := ⟨Elkies28.K28R035.datum072.prime⟩
noncomputable def split : SplitData 71861 where
  t0 := Elkies28.K28R035.datum072.translatedRoot
  t1 := Elkies28.K28R035.datum073.translatedRoot
  t2 := Elkies28.K28R035.datum074.translatedRoot
  exponent := Elkies28.K28R035.datum072.exponent
  root0 := Elkies28.K28R035.datum072.root
  root1 := Elkies28.K28R035.datum073.root
  root2 := Elkies28.K28R035.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7089, by decide⟩ ⟨7090, by decide⟩ ⟨7091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134821) = [(7089, 2), (7090, 2), (7091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum072 (mem035 Elkies28.K28R035.datum072 hm0) ⟨7089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum073 (mem035 Elkies28.K28R035.datum073 hm1) ⟨7090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum074 (mem035 Elkies28.K28R035.datum074 hm2) ⟨7091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134821

namespace Row134822
local instance : Fact (Nat.Prime 71867) := ⟨Elkies28.K28R035.datum075.prime⟩
noncomputable def split : SplitData 71867 where
  t0 := Elkies28.K28R035.datum075.translatedRoot
  t1 := Elkies28.K28R035.datum076.translatedRoot
  t2 := Elkies28.K28R035.datum077.translatedRoot
  exponent := Elkies28.K28R035.datum075.exponent
  root0 := Elkies28.K28R035.datum075.root
  root1 := Elkies28.K28R035.datum076.root
  root2 := Elkies28.K28R035.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7092, by decide⟩ ⟨7093, by decide⟩ ⟨7094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134822) = [(7092, 2), (7093, 2), (7094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum075 (mem035 Elkies28.K28R035.datum075 hm0) ⟨7092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum076 (mem035 Elkies28.K28R035.datum076 hm1) ⟨7093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum077 (mem035 Elkies28.K28R035.datum077 hm2) ⟨7094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134822

namespace Row134823
local instance : Fact (Nat.Prime 71933) := ⟨Elkies28.K28R035.datum084.prime⟩
noncomputable def split : SplitData 71933 where
  t0 := Elkies28.K28R035.datum084.translatedRoot
  t1 := Elkies28.K28R035.datum085.translatedRoot
  t2 := Elkies28.K28R035.datum086.translatedRoot
  exponent := Elkies28.K28R035.datum084.exponent
  root0 := Elkies28.K28R035.datum084.root
  root1 := Elkies28.K28R035.datum085.root
  root2 := Elkies28.K28R035.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7101, by decide⟩ ⟨7102, by decide⟩ ⟨7103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134823) = [(7101, 2), (7102, 2), (7103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum084 (mem035 Elkies28.K28R035.datum084 hm0) ⟨7101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum085 (mem035 Elkies28.K28R035.datum085 hm1) ⟨7102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum086 (mem035 Elkies28.K28R035.datum086 hm2) ⟨7103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134823

namespace Row134824
local instance : Fact (Nat.Prime 71947) := ⟨Elkies28.K28R035.datum088.prime⟩
noncomputable def split : SplitData 71947 where
  t0 := Elkies28.K28R035.datum088.translatedRoot
  t1 := Elkies28.K28R035.datum089.translatedRoot
  t2 := Elkies28.K28R035.datum090.translatedRoot
  exponent := Elkies28.K28R035.datum088.exponent
  root0 := Elkies28.K28R035.datum088.root
  root1 := Elkies28.K28R035.datum089.root
  root2 := Elkies28.K28R035.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7105, by decide⟩ ⟨7106, by decide⟩ ⟨7107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134824) = [(7105, 2), (7106, 2), (7107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum088 (mem035 Elkies28.K28R035.datum088 hm0) ⟨7105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum089 (mem035 Elkies28.K28R035.datum089 hm1) ⟨7106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum090 (mem035 Elkies28.K28R035.datum090 hm2) ⟨7107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134824

namespace Row134825
local instance : Fact (Nat.Prime 72019) := ⟨Elkies28.K28R035.datum093.prime⟩
noncomputable def split : SplitData 72019 where
  t0 := Elkies28.K28R035.datum093.translatedRoot
  t1 := Elkies28.K28R035.datum094.translatedRoot
  t2 := Elkies28.K28R035.datum095.translatedRoot
  exponent := Elkies28.K28R035.datum093.exponent
  root0 := Elkies28.K28R035.datum093.root
  root1 := Elkies28.K28R035.datum094.root
  root2 := Elkies28.K28R035.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7110, by decide⟩ ⟨7111, by decide⟩ ⟨7112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134825) = [(7110, 2), (7111, 2), (7112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum093 (mem035 Elkies28.K28R035.datum093 hm0) ⟨7110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum094 (mem035 Elkies28.K28R035.datum094 hm1) ⟨7111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum095 (mem035 Elkies28.K28R035.datum095 hm2) ⟨7112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134825

namespace Row134826
local instance : Fact (Nat.Prime 72109) := ⟨Elkies28.K28R035.datum098.prime⟩
noncomputable def split : SplitData 72109 where
  t0 := Elkies28.K28R035.datum098.translatedRoot
  t1 := Elkies28.K28R035.datum099.translatedRoot
  t2 := Elkies28.K28R035.datum100.translatedRoot
  exponent := Elkies28.K28R035.datum098.exponent
  root0 := Elkies28.K28R035.datum098.root
  root1 := Elkies28.K28R035.datum099.root
  root2 := Elkies28.K28R035.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7115, by decide⟩ ⟨7116, by decide⟩ ⟨7117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134826) = [(7115, 2), (7116, 2), (7117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum098 (mem035 Elkies28.K28R035.datum098 hm0) ⟨7115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum099 (mem035 Elkies28.K28R035.datum099 hm1) ⟨7116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum100 (mem035 Elkies28.K28R035.datum100 hm2) ⟨7117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134826

namespace Row134827
local instance : Fact (Nat.Prime 72161) := ⟨Elkies28.K28R035.datum101.prime⟩
noncomputable def split : SplitData 72161 where
  t0 := Elkies28.K28R035.datum101.translatedRoot
  t1 := Elkies28.K28R035.datum102.translatedRoot
  t2 := Elkies28.K28R035.datum103.translatedRoot
  exponent := Elkies28.K28R035.datum101.exponent
  root0 := Elkies28.K28R035.datum101.root
  root1 := Elkies28.K28R035.datum102.root
  root2 := Elkies28.K28R035.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7118, by decide⟩ ⟨7119, by decide⟩ ⟨7120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134827) = [(7118, 2), (7119, 2), (7120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum101 (mem035 Elkies28.K28R035.datum101 hm0) ⟨7118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum102 (mem035 Elkies28.K28R035.datum102 hm1) ⟨7119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum103 (mem035 Elkies28.K28R035.datum103 hm2) ⟨7120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134827

namespace Row134828
local instance : Fact (Nat.Prime 72221) := ⟨Elkies28.K28R035.datum106.prime⟩
noncomputable def split : SplitData 72221 where
  t0 := Elkies28.K28R035.datum106.translatedRoot
  t1 := Elkies28.K28R035.datum107.translatedRoot
  t2 := Elkies28.K28R035.datum108.translatedRoot
  exponent := Elkies28.K28R035.datum106.exponent
  root0 := Elkies28.K28R035.datum106.root
  root1 := Elkies28.K28R035.datum107.root
  root2 := Elkies28.K28R035.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7123, by decide⟩ ⟨7124, by decide⟩ ⟨7125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134828) = [(7123, 2), (7124, 2), (7125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum106 (mem035 Elkies28.K28R035.datum106 hm0) ⟨7123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum107 (mem035 Elkies28.K28R035.datum107 hm1) ⟨7124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum108 (mem035 Elkies28.K28R035.datum108 hm2) ⟨7125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134828

namespace Row134829
local instance : Fact (Nat.Prime 72229) := ⟨Elkies28.K28R035.datum111.prime⟩
noncomputable def split : SplitData 72229 where
  t0 := Elkies28.K28R035.datum111.translatedRoot
  t1 := Elkies28.K28R035.datum112.translatedRoot
  t2 := Elkies28.K28R035.datum113.translatedRoot
  exponent := Elkies28.K28R035.datum111.exponent
  root0 := Elkies28.K28R035.datum111.root
  root1 := Elkies28.K28R035.datum112.root
  root2 := Elkies28.K28R035.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7128, by decide⟩ ⟨7129, by decide⟩ ⟨7130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134829) = [(7128, 2), (7129, 2), (7130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum111 (mem035 Elkies28.K28R035.datum111 hm0) ⟨7128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum112 (mem035 Elkies28.K28R035.datum112 hm1) ⟨7129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum113 (mem035 Elkies28.K28R035.datum113 hm2) ⟨7130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134829

namespace Row134830
local instance : Fact (Nat.Prime 72559) := ⟨Elkies28.K28R035.datum131.prime⟩
noncomputable def split : SplitData 72559 where
  t0 := Elkies28.K28R035.datum131.translatedRoot
  t1 := Elkies28.K28R035.datum132.translatedRoot
  t2 := Elkies28.K28R035.datum133.translatedRoot
  exponent := Elkies28.K28R035.datum131.exponent
  root0 := Elkies28.K28R035.datum131.root
  root1 := Elkies28.K28R035.datum132.root
  root2 := Elkies28.K28R035.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7148, by decide⟩ ⟨7149, by decide⟩ ⟨7150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134830) = [(7148, 2), (7149, 2), (7150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum131 (mem035 Elkies28.K28R035.datum131 hm0) ⟨7148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum132 (mem035 Elkies28.K28R035.datum132 hm1) ⟨7149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum133 (mem035 Elkies28.K28R035.datum133 hm2) ⟨7150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134830

namespace Row134831
local instance : Fact (Nat.Prime 72613) := ⟨Elkies28.K28R035.datum135.prime⟩
noncomputable def split : SplitData 72613 where
  t0 := Elkies28.K28R035.datum135.translatedRoot
  t1 := Elkies28.K28R035.datum136.translatedRoot
  t2 := Elkies28.K28R035.datum137.translatedRoot
  exponent := Elkies28.K28R035.datum135.exponent
  root0 := Elkies28.K28R035.datum135.root
  root1 := Elkies28.K28R035.datum136.root
  root2 := Elkies28.K28R035.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7152, by decide⟩ ⟨7153, by decide⟩ ⟨7154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134831) = [(7152, 2), (7153, 2), (7154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum135 (mem035 Elkies28.K28R035.datum135 hm0) ⟨7152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum136 (mem035 Elkies28.K28R035.datum136 hm1) ⟨7153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum137 (mem035 Elkies28.K28R035.datum137 hm2) ⟨7154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134831

namespace Row134832
local instance : Fact (Nat.Prime 72649) := ⟨Elkies28.K28R035.datum141.prime⟩
noncomputable def split : SplitData 72649 where
  t0 := Elkies28.K28R035.datum141.translatedRoot
  t1 := Elkies28.K28R035.datum142.translatedRoot
  t2 := Elkies28.K28R035.datum143.translatedRoot
  exponent := Elkies28.K28R035.datum141.exponent
  root0 := Elkies28.K28R035.datum141.root
  root1 := Elkies28.K28R035.datum142.root
  root2 := Elkies28.K28R035.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7158, by decide⟩ ⟨7159, by decide⟩ ⟨7160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134832) = [(7158, 2), (7159, 2), (7160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum141 (mem035 Elkies28.K28R035.datum141 hm0) ⟨7158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum142 (mem035 Elkies28.K28R035.datum142 hm1) ⟨7159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum143 (mem035 Elkies28.K28R035.datum143 hm2) ⟨7160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134832

namespace Row134833
local instance : Fact (Nat.Prime 72671) := ⟨Elkies28.K28R035.datum144.prime⟩
noncomputable def split : SplitData 72671 where
  t0 := Elkies28.K28R035.datum144.translatedRoot
  t1 := Elkies28.K28R035.datum145.translatedRoot
  t2 := Elkies28.K28R035.datum146.translatedRoot
  exponent := Elkies28.K28R035.datum144.exponent
  root0 := Elkies28.K28R035.datum144.root
  root1 := Elkies28.K28R035.datum145.root
  root2 := Elkies28.K28R035.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7161, by decide⟩ ⟨7162, by decide⟩ ⟨7163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134833) = [(7161, 2), (7162, 2), (7163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum144 (mem035 Elkies28.K28R035.datum144 hm0) ⟨7161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum145 (mem035 Elkies28.K28R035.datum145 hm1) ⟨7162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum146 (mem035 Elkies28.K28R035.datum146 hm2) ⟨7163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134833

namespace Row134834
local instance : Fact (Nat.Prime 72689) := ⟨Elkies28.K28R035.datum149.prime⟩
noncomputable def split : SplitData 72689 where
  t0 := Elkies28.K28R035.datum149.translatedRoot
  t1 := Elkies28.K28R035.datum150.translatedRoot
  t2 := Elkies28.K28R035.datum151.translatedRoot
  exponent := Elkies28.K28R035.datum149.exponent
  root0 := Elkies28.K28R035.datum149.root
  root1 := Elkies28.K28R035.datum150.root
  root2 := Elkies28.K28R035.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7166, by decide⟩ ⟨7167, by decide⟩ ⟨7168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134834) = [(7166, 2), (7167, 2), (7168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum149 (mem035 Elkies28.K28R035.datum149 hm0) ⟨7166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum150 (mem035 Elkies28.K28R035.datum150 hm1) ⟨7167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum151 (mem035 Elkies28.K28R035.datum151 hm2) ⟨7168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134834

namespace Row134835
local instance : Fact (Nat.Prime 72763) := ⟨Elkies28.K28R035.datum156.prime⟩
noncomputable def split : SplitData 72763 where
  t0 := Elkies28.K28R035.datum156.translatedRoot
  t1 := Elkies28.K28R035.datum157.translatedRoot
  t2 := Elkies28.K28R035.datum158.translatedRoot
  exponent := Elkies28.K28R035.datum156.exponent
  root0 := Elkies28.K28R035.datum156.root
  root1 := Elkies28.K28R035.datum157.root
  root2 := Elkies28.K28R035.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7173, by decide⟩ ⟨7174, by decide⟩ ⟨7175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134835) = [(7173, 2), (7174, 2), (7175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum156 (mem035 Elkies28.K28R035.datum156 hm0) ⟨7173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum157 (mem035 Elkies28.K28R035.datum157 hm1) ⟨7174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum158 (mem035 Elkies28.K28R035.datum158 hm2) ⟨7175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134835

namespace Row134836
local instance : Fact (Nat.Prime 72767) := ⟨Elkies28.K28R035.datum159.prime⟩
noncomputable def split : SplitData 72767 where
  t0 := Elkies28.K28R035.datum159.translatedRoot
  t1 := Elkies28.K28R035.datum160.translatedRoot
  t2 := Elkies28.K28R035.datum161.translatedRoot
  exponent := Elkies28.K28R035.datum159.exponent
  root0 := Elkies28.K28R035.datum159.root
  root1 := Elkies28.K28R035.datum160.root
  root2 := Elkies28.K28R035.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7176, by decide⟩ ⟨7177, by decide⟩ ⟨7178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134836) = [(7176, 2), (7177, 2), (7178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum159 (mem035 Elkies28.K28R035.datum159 hm0) ⟨7176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum160 (mem035 Elkies28.K28R035.datum160 hm1) ⟨7177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum161 (mem035 Elkies28.K28R035.datum161 hm2) ⟨7178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134836

namespace Row134837
local instance : Fact (Nat.Prime 72797) := ⟨Elkies28.K28R035.datum162.prime⟩
noncomputable def split : SplitData 72797 where
  t0 := Elkies28.K28R035.datum162.translatedRoot
  t1 := Elkies28.K28R035.datum163.translatedRoot
  t2 := Elkies28.K28R035.datum164.translatedRoot
  exponent := Elkies28.K28R035.datum162.exponent
  root0 := Elkies28.K28R035.datum162.root
  root1 := Elkies28.K28R035.datum163.root
  root2 := Elkies28.K28R035.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7179, by decide⟩ ⟨7180, by decide⟩ ⟨7181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134837) = [(7179, 2), (7180, 2), (7181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum162 (mem035 Elkies28.K28R035.datum162 hm0) ⟨7179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum163 (mem035 Elkies28.K28R035.datum163 hm1) ⟨7180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum164 (mem035 Elkies28.K28R035.datum164 hm2) ⟨7181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134837

namespace Row134838
local instance : Fact (Nat.Prime 72859) := ⟨Elkies28.K28R035.datum166.prime⟩
noncomputable def split : SplitData 72859 where
  t0 := Elkies28.K28R035.datum166.translatedRoot
  t1 := Elkies28.K28R035.datum167.translatedRoot
  t2 := Elkies28.K28R035.datum168.translatedRoot
  exponent := Elkies28.K28R035.datum166.exponent
  root0 := Elkies28.K28R035.datum166.root
  root1 := Elkies28.K28R035.datum167.root
  root2 := Elkies28.K28R035.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7183, by decide⟩ ⟨7184, by decide⟩ ⟨7185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134838) = [(7183, 2), (7184, 2), (7185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum166 (mem035 Elkies28.K28R035.datum166 hm0) ⟨7183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum167 (mem035 Elkies28.K28R035.datum167 hm1) ⟨7184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum168 (mem035 Elkies28.K28R035.datum168 hm2) ⟨7185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134838

namespace Row134839
local instance : Fact (Nat.Prime 72883) := ⟨Elkies28.K28R035.datum170.prime⟩
noncomputable def split : SplitData 72883 where
  t0 := Elkies28.K28R035.datum170.translatedRoot
  t1 := Elkies28.K28R035.datum171.translatedRoot
  t2 := Elkies28.K28R035.datum172.translatedRoot
  exponent := Elkies28.K28R035.datum170.exponent
  root0 := Elkies28.K28R035.datum170.root
  root1 := Elkies28.K28R035.datum171.root
  root2 := Elkies28.K28R035.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7187, by decide⟩ ⟨7188, by decide⟩ ⟨7189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134839) = [(7187, 2), (7188, 2), (7189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum170 (mem035 Elkies28.K28R035.datum170 hm0) ⟨7187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum171 (mem035 Elkies28.K28R035.datum171 hm1) ⟨7188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum172 (mem035 Elkies28.K28R035.datum172 hm2) ⟨7189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134839

namespace Row134840
local instance : Fact (Nat.Prime 72889) := ⟨Elkies28.K28R035.datum173.prime⟩
noncomputable def split : SplitData 72889 where
  t0 := Elkies28.K28R035.datum173.translatedRoot
  t1 := Elkies28.K28R035.datum174.translatedRoot
  t2 := Elkies28.K28R035.datum175.translatedRoot
  exponent := Elkies28.K28R035.datum173.exponent
  root0 := Elkies28.K28R035.datum173.root
  root1 := Elkies28.K28R035.datum174.root
  root2 := Elkies28.K28R035.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7190, by decide⟩ ⟨7191, by decide⟩ ⟨7192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134840) = [(7190, 2), (7191, 2), (7192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum173 (mem035 Elkies28.K28R035.datum173 hm0) ⟨7190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum174 (mem035 Elkies28.K28R035.datum174 hm1) ⟨7191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum175 (mem035 Elkies28.K28R035.datum175 hm2) ⟨7192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134840

namespace Row134841
local instance : Fact (Nat.Prime 72893) := ⟨Elkies28.K28R035.datum176.prime⟩
noncomputable def split : SplitData 72893 where
  t0 := Elkies28.K28R035.datum176.translatedRoot
  t1 := Elkies28.K28R035.datum177.translatedRoot
  t2 := Elkies28.K28R035.datum178.translatedRoot
  exponent := Elkies28.K28R035.datum176.exponent
  root0 := Elkies28.K28R035.datum176.root
  root1 := Elkies28.K28R035.datum177.root
  root2 := Elkies28.K28R035.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7193, by decide⟩ ⟨7194, by decide⟩ ⟨7195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134841) = [(7193, 2), (7194, 2), (7195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ Elkies28.K28C035.rawData := by simp [Elkies28.K28C035.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum176 (mem035 Elkies28.K28R035.datum176 hm0) ⟨7193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum177 (mem035 Elkies28.K28R035.datum177 hm1) ⟨7194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum178 (mem035 Elkies28.K28R035.datum178 hm2) ⟨7195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134841

namespace Row134842
local instance : Fact (Nat.Prime 72973) := ⟨Elkies28.K28R035.datum185.prime⟩
noncomputable def split : SplitData 72973 where
  t0 := Elkies28.K28R035.datum185.translatedRoot
  t1 := Elkies28.K28R035.datum186.translatedRoot
  t2 := Elkies28.K28R035.datum187.translatedRoot
  exponent := Elkies28.K28R035.datum185.exponent
  root0 := Elkies28.K28R035.datum185.root
  root1 := Elkies28.K28R035.datum186.root
  root2 := Elkies28.K28R035.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7202, by decide⟩ ⟨7203, by decide⟩ ⟨7204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134842) = [(7202, 2), (7203, 2), (7204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum185 (mem036 Elkies28.K28R035.datum185 hm0) ⟨7202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum186 (mem036 Elkies28.K28R035.datum186 hm1) ⟨7203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum187 (mem036 Elkies28.K28R035.datum187 hm2) ⟨7204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134842

namespace Row134843
local instance : Fact (Nat.Prime 73013) := ⟨Elkies28.K28R035.datum188.prime⟩
noncomputable def split : SplitData 73013 where
  t0 := Elkies28.K28R035.datum188.translatedRoot
  t1 := Elkies28.K28R035.datum189.translatedRoot
  t2 := Elkies28.K28R035.datum190.translatedRoot
  exponent := Elkies28.K28R035.datum188.exponent
  root0 := Elkies28.K28R035.datum188.root
  root1 := Elkies28.K28R035.datum189.root
  root2 := Elkies28.K28R035.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7205, by decide⟩ ⟨7206, by decide⟩ ⟨7207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134843) = [(7205, 2), (7206, 2), (7207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum188 (mem036 Elkies28.K28R035.datum188 hm0) ⟨7205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum189 (mem036 Elkies28.K28R035.datum189 hm1) ⟨7206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum190 (mem036 Elkies28.K28R035.datum190 hm2) ⟨7207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134843

namespace Row134844
local instance : Fact (Nat.Prime 73039) := ⟨Elkies28.K28R035.datum192.prime⟩
noncomputable def split : SplitData 73039 where
  t0 := Elkies28.K28R035.datum192.translatedRoot
  t1 := Elkies28.K28R035.datum193.translatedRoot
  t2 := Elkies28.K28R035.datum194.translatedRoot
  exponent := Elkies28.K28R035.datum192.exponent
  root0 := Elkies28.K28R035.datum192.root
  root1 := Elkies28.K28R035.datum193.root
  root2 := Elkies28.K28R035.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7209, by decide⟩ ⟨7210, by decide⟩ ⟨7211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134844) = [(7209, 2), (7210, 2), (7211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum192 (mem036 Elkies28.K28R035.datum192 hm0) ⟨7209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum193 (mem036 Elkies28.K28R035.datum193 hm1) ⟨7210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum194 (mem036 Elkies28.K28R035.datum194 hm2) ⟨7211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134844

namespace Row134845
local instance : Fact (Nat.Prime 73061) := ⟨Elkies28.K28R035.datum196.prime⟩
noncomputable def split : SplitData 73061 where
  t0 := Elkies28.K28R035.datum196.translatedRoot
  t1 := Elkies28.K28R035.datum197.translatedRoot
  t2 := Elkies28.K28R035.datum198.translatedRoot
  exponent := Elkies28.K28R035.datum196.exponent
  root0 := Elkies28.K28R035.datum196.root
  root1 := Elkies28.K28R035.datum197.root
  root2 := Elkies28.K28R035.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7213, by decide⟩ ⟨7214, by decide⟩ ⟨7215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134845) = [(7213, 2), (7214, 2), (7215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R035.datum196 (mem036 Elkies28.K28R035.datum196 hm0) ⟨7213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum197 (mem036 Elkies28.K28R035.datum197 hm1) ⟨7214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R035.datum198 (mem036 Elkies28.K28R035.datum198 hm2) ⟨7215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134845

namespace Row134846
local instance : Fact (Nat.Prime 73303) := ⟨Elkies28.K28R036.datum006.prime⟩
noncomputable def split : SplitData 73303 where
  t0 := Elkies28.K28R036.datum006.translatedRoot
  t1 := Elkies28.K28R036.datum007.translatedRoot
  t2 := Elkies28.K28R036.datum008.translatedRoot
  exponent := Elkies28.K28R036.datum006.exponent
  root0 := Elkies28.K28R036.datum006.root
  root1 := Elkies28.K28R036.datum007.root
  root2 := Elkies28.K28R036.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7223, by decide⟩ ⟨7224, by decide⟩ ⟨7225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134846) = [(7223, 2), (7224, 2), (7225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum006 (mem036 Elkies28.K28R036.datum006 hm0) ⟨7223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum007 (mem036 Elkies28.K28R036.datum007 hm1) ⟨7224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum008 (mem036 Elkies28.K28R036.datum008 hm2) ⟨7225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134846

namespace Row134847
local instance : Fact (Nat.Prime 73421) := ⟨Elkies28.K28R036.datum015.prime⟩
noncomputable def split : SplitData 73421 where
  t0 := Elkies28.K28R036.datum015.translatedRoot
  t1 := Elkies28.K28R036.datum016.translatedRoot
  t2 := Elkies28.K28R036.datum017.translatedRoot
  exponent := Elkies28.K28R036.datum015.exponent
  root0 := Elkies28.K28R036.datum015.root
  root1 := Elkies28.K28R036.datum016.root
  root2 := Elkies28.K28R036.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7232, by decide⟩ ⟨7233, by decide⟩ ⟨7234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134847) = [(7232, 2), (7233, 2), (7234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ Elkies28.K28C036.rawData := by simp [Elkies28.K28C036.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R036.datum015 (mem036 Elkies28.K28R036.datum015 hm0) ⟨7232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum016 (mem036 Elkies28.K28R036.datum016 hm1) ⟨7233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R036.datum017 (mem036 Elkies28.K28R036.datum017 hm2) ⟨7234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134847

def part000 : List (Fin 149155) := [rowFin 134748, rowFin 134749, rowFin 134750, rowFin 134751, rowFin 134752, rowFin 134753, rowFin 134754, rowFin 134755, rowFin 134756, rowFin 134757]

def part001 : List (Fin 149155) := [rowFin 134758, rowFin 134759, rowFin 134760, rowFin 134761, rowFin 134762, rowFin 134763, rowFin 134764, rowFin 134765, rowFin 134766, rowFin 134767]

def part002 : List (Fin 149155) := [rowFin 134768, rowFin 134769, rowFin 134770, rowFin 134771, rowFin 134772, rowFin 134773, rowFin 134774, rowFin 134775, rowFin 134776, rowFin 134777]

def part003 : List (Fin 149155) := [rowFin 134778, rowFin 134779, rowFin 134780, rowFin 134781, rowFin 134782, rowFin 134783, rowFin 134784, rowFin 134785, rowFin 134786, rowFin 134787]

def part004 : List (Fin 149155) := [rowFin 134788, rowFin 134789, rowFin 134790, rowFin 134791, rowFin 134792, rowFin 134793, rowFin 134794, rowFin 134795, rowFin 134796, rowFin 134797]

def part005 : List (Fin 149155) := [rowFin 134798, rowFin 134799, rowFin 134800, rowFin 134801, rowFin 134802, rowFin 134803, rowFin 134804, rowFin 134805, rowFin 134806, rowFin 134807]

def part006 : List (Fin 149155) := [rowFin 134808, rowFin 134809, rowFin 134810, rowFin 134811, rowFin 134812, rowFin 134813, rowFin 134814, rowFin 134815, rowFin 134816, rowFin 134817]

def part007 : List (Fin 149155) := [rowFin 134818, rowFin 134819, rowFin 134820, rowFin 134821, rowFin 134822, rowFin 134823, rowFin 134824, rowFin 134825, rowFin 134826, rowFin 134827]

def part008 : List (Fin 149155) := [rowFin 134828, rowFin 134829, rowFin 134830, rowFin 134831, rowFin 134832, rowFin 134833, rowFin 134834, rowFin 134835, rowFin 134836, rowFin 134837]

def part009 : List (Fin 149155) := [rowFin 134838, rowFin 134839, rowFin 134840, rowFin 134841, rowFin 134842, rowFin 134843, rowFin 134844, rowFin 134845, rowFin 134846, rowFin 134847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134748.done (And.intro Row134749.done (And.intro Row134750.done (And.intro Row134751.done (And.intro Row134752.done (And.intro Row134753.done (And.intro Row134754.done (And.intro Row134755.done (And.intro Row134756.done (Row134757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134758.done (And.intro Row134759.done (And.intro Row134760.done (And.intro Row134761.done (And.intro Row134762.done (And.intro Row134763.done (And.intro Row134764.done (And.intro Row134765.done (And.intro Row134766.done (Row134767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134768.done (And.intro Row134769.done (And.intro Row134770.done (And.intro Row134771.done (And.intro Row134772.done (And.intro Row134773.done (And.intro Row134774.done (And.intro Row134775.done (And.intro Row134776.done (Row134777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134778.done (And.intro Row134779.done (And.intro Row134780.done (And.intro Row134781.done (And.intro Row134782.done (And.intro Row134783.done (And.intro Row134784.done (And.intro Row134785.done (And.intro Row134786.done (Row134787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134788.done (And.intro Row134789.done (And.intro Row134790.done (And.intro Row134791.done (And.intro Row134792.done (And.intro Row134793.done (And.intro Row134794.done (And.intro Row134795.done (And.intro Row134796.done (Row134797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134798.done (And.intro Row134799.done (And.intro Row134800.done (And.intro Row134801.done (And.intro Row134802.done (And.intro Row134803.done (And.intro Row134804.done (And.intro Row134805.done (And.intro Row134806.done (Row134807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134808.done (And.intro Row134809.done (And.intro Row134810.done (And.intro Row134811.done (And.intro Row134812.done (And.intro Row134813.done (And.intro Row134814.done (And.intro Row134815.done (And.intro Row134816.done (Row134817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134818.done (And.intro Row134819.done (And.intro Row134820.done (And.intro Row134821.done (And.intro Row134822.done (And.intro Row134823.done (And.intro Row134824.done (And.intro Row134825.done (And.intro Row134826.done (Row134827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134828.done (And.intro Row134829.done (And.intro Row134830.done (And.intro Row134831.done (And.intro Row134832.done (And.intro Row134833.done (And.intro Row134834.done (And.intro Row134835.done (And.intro Row134836.done (Row134837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134838.done (And.intro Row134839.done (And.intro Row134840.done (And.intro Row134841.done (And.intro Row134842.done (And.intro Row134843.done (And.intro Row134844.done (And.intro Row134845.done (And.intro Row134846.done (Row134847.done)))))))))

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
end Elkies28.ScalarShards.G012
