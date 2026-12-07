import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R066
import roots.K28R067
import roots.K28R068
import roots.K28R069

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G023
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem066 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C066.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem067 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C067.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem068 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C068.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem069 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C069.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row135848
local instance : Fact (Nat.Prime 143107) := ⟨Elkies28.K28R066.datum080.prime⟩
noncomputable def split : SplitData 143107 where
  t0 := Elkies28.K28R066.datum080.translatedRoot
  t1 := Elkies28.K28R066.datum081.translatedRoot
  t2 := Elkies28.K28R066.datum082.translatedRoot
  exponent := Elkies28.K28R066.datum080.exponent
  root0 := Elkies28.K28R066.datum080.root
  root1 := Elkies28.K28R066.datum081.root
  root2 := Elkies28.K28R066.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13297, by decide⟩ ⟨13298, by decide⟩ ⟨13299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135848) = [(13297, 2), (13298, 2), (13299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum080 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum081 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum082 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum080 (mem066 Elkies28.K28R066.datum080 hm0) ⟨13297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum081 (mem066 Elkies28.K28R066.datum081 hm1) ⟨13298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum082 (mem066 Elkies28.K28R066.datum082 hm2) ⟨13299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135848

namespace Row135849
local instance : Fact (Nat.Prime 143243) := ⟨Elkies28.K28R066.datum089.prime⟩
noncomputable def split : SplitData 143243 where
  t0 := Elkies28.K28R066.datum089.translatedRoot
  t1 := Elkies28.K28R066.datum090.translatedRoot
  t2 := Elkies28.K28R066.datum091.translatedRoot
  exponent := Elkies28.K28R066.datum089.exponent
  root0 := Elkies28.K28R066.datum089.root
  root1 := Elkies28.K28R066.datum090.root
  root2 := Elkies28.K28R066.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13306, by decide⟩ ⟨13307, by decide⟩ ⟨13308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135849) = [(13306, 2), (13307, 2), (13308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum089 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum090 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum091 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum089 (mem066 Elkies28.K28R066.datum089 hm0) ⟨13306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum090 (mem066 Elkies28.K28R066.datum090 hm1) ⟨13307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum091 (mem066 Elkies28.K28R066.datum091 hm2) ⟨13308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135849

namespace Row135850
local instance : Fact (Nat.Prime 143257) := ⟨Elkies28.K28R066.datum092.prime⟩
noncomputable def split : SplitData 143257 where
  t0 := Elkies28.K28R066.datum092.translatedRoot
  t1 := Elkies28.K28R066.datum093.translatedRoot
  t2 := Elkies28.K28R066.datum094.translatedRoot
  exponent := Elkies28.K28R066.datum092.exponent
  root0 := Elkies28.K28R066.datum092.root
  root1 := Elkies28.K28R066.datum093.root
  root2 := Elkies28.K28R066.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13309, by decide⟩ ⟨13310, by decide⟩ ⟨13311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135850) = [(13309, 2), (13310, 2), (13311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum092 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum093 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum094 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum092 (mem066 Elkies28.K28R066.datum092 hm0) ⟨13309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum093 (mem066 Elkies28.K28R066.datum093 hm1) ⟨13310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum094 (mem066 Elkies28.K28R066.datum094 hm2) ⟨13311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135850

namespace Row135851
local instance : Fact (Nat.Prime 143333) := ⟨Elkies28.K28R066.datum099.prime⟩
noncomputable def split : SplitData 143333 where
  t0 := Elkies28.K28R066.datum099.translatedRoot
  t1 := Elkies28.K28R066.datum100.translatedRoot
  t2 := Elkies28.K28R066.datum101.translatedRoot
  exponent := Elkies28.K28R066.datum099.exponent
  root0 := Elkies28.K28R066.datum099.root
  root1 := Elkies28.K28R066.datum100.root
  root2 := Elkies28.K28R066.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13316, by decide⟩ ⟨13317, by decide⟩ ⟨13318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135851) = [(13316, 2), (13317, 2), (13318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum099 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum100 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum101 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum099 (mem066 Elkies28.K28R066.datum099 hm0) ⟨13316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum100 (mem066 Elkies28.K28R066.datum100 hm1) ⟨13317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum101 (mem066 Elkies28.K28R066.datum101 hm2) ⟨13318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135851

namespace Row135852
local instance : Fact (Nat.Prime 143387) := ⟨Elkies28.K28R066.datum103.prime⟩
noncomputable def split : SplitData 143387 where
  t0 := Elkies28.K28R066.datum103.translatedRoot
  t1 := Elkies28.K28R066.datum104.translatedRoot
  t2 := Elkies28.K28R066.datum105.translatedRoot
  exponent := Elkies28.K28R066.datum103.exponent
  root0 := Elkies28.K28R066.datum103.root
  root1 := Elkies28.K28R066.datum104.root
  root2 := Elkies28.K28R066.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13320, by decide⟩ ⟨13321, by decide⟩ ⟨13322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135852) = [(13320, 2), (13321, 2), (13322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum103 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum104 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum105 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum103 (mem066 Elkies28.K28R066.datum103 hm0) ⟨13320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum104 (mem066 Elkies28.K28R066.datum104 hm1) ⟨13321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum105 (mem066 Elkies28.K28R066.datum105 hm2) ⟨13322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135852

namespace Row135853
local instance : Fact (Nat.Prime 143401) := ⟨Elkies28.K28R066.datum106.prime⟩
noncomputable def split : SplitData 143401 where
  t0 := Elkies28.K28R066.datum106.translatedRoot
  t1 := Elkies28.K28R066.datum107.translatedRoot
  t2 := Elkies28.K28R066.datum108.translatedRoot
  exponent := Elkies28.K28R066.datum106.exponent
  root0 := Elkies28.K28R066.datum106.root
  root1 := Elkies28.K28R066.datum107.root
  root2 := Elkies28.K28R066.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13323, by decide⟩ ⟨13324, by decide⟩ ⟨13325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135853) = [(13323, 2), (13324, 2), (13325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum106 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum107 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum108 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum106 (mem066 Elkies28.K28R066.datum106 hm0) ⟨13323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum107 (mem066 Elkies28.K28R066.datum107 hm1) ⟨13324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum108 (mem066 Elkies28.K28R066.datum108 hm2) ⟨13325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135853

namespace Row135854
local instance : Fact (Nat.Prime 143413) := ⟨Elkies28.K28R066.datum109.prime⟩
noncomputable def split : SplitData 143413 where
  t0 := Elkies28.K28R066.datum109.translatedRoot
  t1 := Elkies28.K28R066.datum110.translatedRoot
  t2 := Elkies28.K28R066.datum111.translatedRoot
  exponent := Elkies28.K28R066.datum109.exponent
  root0 := Elkies28.K28R066.datum109.root
  root1 := Elkies28.K28R066.datum110.root
  root2 := Elkies28.K28R066.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13326, by decide⟩ ⟨13327, by decide⟩ ⟨13328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135854) = [(13326, 2), (13327, 2), (13328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum109 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum110 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum111 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum109 (mem066 Elkies28.K28R066.datum109 hm0) ⟨13326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum110 (mem066 Elkies28.K28R066.datum110 hm1) ⟨13327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum111 (mem066 Elkies28.K28R066.datum111 hm2) ⟨13328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135854

namespace Row135855
local instance : Fact (Nat.Prime 143483) := ⟨Elkies28.K28R066.datum113.prime⟩
noncomputable def split : SplitData 143483 where
  t0 := Elkies28.K28R066.datum113.translatedRoot
  t1 := Elkies28.K28R066.datum114.translatedRoot
  t2 := Elkies28.K28R066.datum115.translatedRoot
  exponent := Elkies28.K28R066.datum113.exponent
  root0 := Elkies28.K28R066.datum113.root
  root1 := Elkies28.K28R066.datum114.root
  root2 := Elkies28.K28R066.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13330, by decide⟩ ⟨13331, by decide⟩ ⟨13332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135855) = [(13330, 2), (13331, 2), (13332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum113 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum114 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum115 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum113 (mem066 Elkies28.K28R066.datum113 hm0) ⟨13330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum114 (mem066 Elkies28.K28R066.datum114 hm1) ⟨13331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum115 (mem066 Elkies28.K28R066.datum115 hm2) ⟨13332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135855

namespace Row135856
local instance : Fact (Nat.Prime 143503) := ⟨Elkies28.K28R066.datum118.prime⟩
noncomputable def split : SplitData 143503 where
  t0 := Elkies28.K28R066.datum118.translatedRoot
  t1 := Elkies28.K28R066.datum119.translatedRoot
  t2 := Elkies28.K28R066.datum120.translatedRoot
  exponent := Elkies28.K28R066.datum118.exponent
  root0 := Elkies28.K28R066.datum118.root
  root1 := Elkies28.K28R066.datum119.root
  root2 := Elkies28.K28R066.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13335, by decide⟩ ⟨13336, by decide⟩ ⟨13337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135856) = [(13335, 2), (13336, 2), (13337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum118 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum119 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum120 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum118 (mem066 Elkies28.K28R066.datum118 hm0) ⟨13335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum119 (mem066 Elkies28.K28R066.datum119 hm1) ⟨13336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum120 (mem066 Elkies28.K28R066.datum120 hm2) ⟨13337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135856

namespace Row135857
local instance : Fact (Nat.Prime 143519) := ⟨Elkies28.K28R066.datum122.prime⟩
noncomputable def split : SplitData 143519 where
  t0 := Elkies28.K28R066.datum122.translatedRoot
  t1 := Elkies28.K28R066.datum123.translatedRoot
  t2 := Elkies28.K28R066.datum124.translatedRoot
  exponent := Elkies28.K28R066.datum122.exponent
  root0 := Elkies28.K28R066.datum122.root
  root1 := Elkies28.K28R066.datum123.root
  root2 := Elkies28.K28R066.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13339, by decide⟩ ⟨13340, by decide⟩ ⟨13341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135857) = [(13339, 2), (13340, 2), (13341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum122 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum123 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum124 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum122 (mem066 Elkies28.K28R066.datum122 hm0) ⟨13339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum123 (mem066 Elkies28.K28R066.datum123 hm1) ⟨13340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum124 (mem066 Elkies28.K28R066.datum124 hm2) ⟨13341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135857

namespace Row135858
local instance : Fact (Nat.Prime 143677) := ⟨Elkies28.K28R066.datum132.prime⟩
noncomputable def split : SplitData 143677 where
  t0 := Elkies28.K28R066.datum132.translatedRoot
  t1 := Elkies28.K28R066.datum133.translatedRoot
  t2 := Elkies28.K28R066.datum134.translatedRoot
  exponent := Elkies28.K28R066.datum132.exponent
  root0 := Elkies28.K28R066.datum132.root
  root1 := Elkies28.K28R066.datum133.root
  root2 := Elkies28.K28R066.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13349, by decide⟩ ⟨13350, by decide⟩ ⟨13351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135858) = [(13349, 2), (13350, 2), (13351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum132 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum133 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum134 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum132 (mem066 Elkies28.K28R066.datum132 hm0) ⟨13349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum133 (mem066 Elkies28.K28R066.datum133 hm1) ⟨13350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum134 (mem066 Elkies28.K28R066.datum134 hm2) ⟨13351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135858

namespace Row135859
local instance : Fact (Nat.Prime 143791) := ⟨Elkies28.K28R066.datum140.prime⟩
noncomputable def split : SplitData 143791 where
  t0 := Elkies28.K28R066.datum140.translatedRoot
  t1 := Elkies28.K28R066.datum141.translatedRoot
  t2 := Elkies28.K28R066.datum142.translatedRoot
  exponent := Elkies28.K28R066.datum140.exponent
  root0 := Elkies28.K28R066.datum140.root
  root1 := Elkies28.K28R066.datum141.root
  root2 := Elkies28.K28R066.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13357, by decide⟩ ⟨13358, by decide⟩ ⟨13359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135859) = [(13357, 2), (13358, 2), (13359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum140 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum141 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum142 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum140 (mem066 Elkies28.K28R066.datum140 hm0) ⟨13357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum141 (mem066 Elkies28.K28R066.datum141 hm1) ⟨13358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum142 (mem066 Elkies28.K28R066.datum142 hm2) ⟨13359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135859

namespace Row135860
local instance : Fact (Nat.Prime 143873) := ⟨Elkies28.K28R066.datum148.prime⟩
noncomputable def split : SplitData 143873 where
  t0 := Elkies28.K28R066.datum148.translatedRoot
  t1 := Elkies28.K28R066.datum149.translatedRoot
  t2 := Elkies28.K28R066.datum150.translatedRoot
  exponent := Elkies28.K28R066.datum148.exponent
  root0 := Elkies28.K28R066.datum148.root
  root1 := Elkies28.K28R066.datum149.root
  root2 := Elkies28.K28R066.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13365, by decide⟩ ⟨13366, by decide⟩ ⟨13367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135860) = [(13365, 2), (13366, 2), (13367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum148 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum149 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum150 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum148 (mem066 Elkies28.K28R066.datum148 hm0) ⟨13365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum149 (mem066 Elkies28.K28R066.datum149 hm1) ⟨13366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum150 (mem066 Elkies28.K28R066.datum150 hm2) ⟨13367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135860

namespace Row135861
local instance : Fact (Nat.Prime 143977) := ⟨Elkies28.K28R066.datum155.prime⟩
noncomputable def split : SplitData 143977 where
  t0 := Elkies28.K28R066.datum155.translatedRoot
  t1 := Elkies28.K28R066.datum156.translatedRoot
  t2 := Elkies28.K28R066.datum157.translatedRoot
  exponent := Elkies28.K28R066.datum155.exponent
  root0 := Elkies28.K28R066.datum155.root
  root1 := Elkies28.K28R066.datum156.root
  root2 := Elkies28.K28R066.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13372, by decide⟩ ⟨13373, by decide⟩ ⟨13374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135861) = [(13372, 2), (13373, 2), (13374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum155 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum156 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum157 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum155 (mem066 Elkies28.K28R066.datum155 hm0) ⟨13372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum156 (mem066 Elkies28.K28R066.datum156 hm1) ⟨13373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum157 (mem066 Elkies28.K28R066.datum157 hm2) ⟨13374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135861

namespace Row135862
local instance : Fact (Nat.Prime 143981) := ⟨Elkies28.K28R066.datum158.prime⟩
noncomputable def split : SplitData 143981 where
  t0 := Elkies28.K28R066.datum158.translatedRoot
  t1 := Elkies28.K28R066.datum159.translatedRoot
  t2 := Elkies28.K28R066.datum160.translatedRoot
  exponent := Elkies28.K28R066.datum158.exponent
  root0 := Elkies28.K28R066.datum158.root
  root1 := Elkies28.K28R066.datum159.root
  root2 := Elkies28.K28R066.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13375, by decide⟩ ⟨13376, by decide⟩ ⟨13377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135862) = [(13375, 2), (13376, 2), (13377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum158 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum159 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum160 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum158 (mem066 Elkies28.K28R066.datum158 hm0) ⟨13375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum159 (mem066 Elkies28.K28R066.datum159 hm1) ⟨13376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum160 (mem066 Elkies28.K28R066.datum160 hm2) ⟨13377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135862

namespace Row135863
local instance : Fact (Nat.Prime 144253) := ⟨Elkies28.K28R066.datum174.prime⟩
noncomputable def split : SplitData 144253 where
  t0 := Elkies28.K28R066.datum174.translatedRoot
  t1 := Elkies28.K28R066.datum175.translatedRoot
  t2 := Elkies28.K28R066.datum176.translatedRoot
  exponent := Elkies28.K28R066.datum174.exponent
  root0 := Elkies28.K28R066.datum174.root
  root1 := Elkies28.K28R066.datum175.root
  root2 := Elkies28.K28R066.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13391, by decide⟩ ⟨13392, by decide⟩ ⟨13393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135863) = [(13391, 2), (13392, 2), (13393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum174 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum175 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum176 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum174 (mem066 Elkies28.K28R066.datum174 hm0) ⟨13391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum175 (mem066 Elkies28.K28R066.datum175 hm1) ⟨13392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum176 (mem066 Elkies28.K28R066.datum176 hm2) ⟨13393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135863

namespace Row135864
local instance : Fact (Nat.Prime 144307) := ⟨Elkies28.K28R066.datum181.prime⟩
noncomputable def split : SplitData 144307 where
  t0 := Elkies28.K28R066.datum181.translatedRoot
  t1 := Elkies28.K28R066.datum182.translatedRoot
  t2 := Elkies28.K28R066.datum183.translatedRoot
  exponent := Elkies28.K28R066.datum181.exponent
  root0 := Elkies28.K28R066.datum181.root
  root1 := Elkies28.K28R066.datum182.root
  root2 := Elkies28.K28R066.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13398, by decide⟩ ⟨13399, by decide⟩ ⟨13400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135864) = [(13398, 2), (13399, 2), (13400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum181 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum182 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum183 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum181 (mem066 Elkies28.K28R066.datum181 hm0) ⟨13398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum182 (mem066 Elkies28.K28R066.datum182 hm1) ⟨13399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum183 (mem067 Elkies28.K28R066.datum183 hm2) ⟨13400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135864

namespace Row135865
local instance : Fact (Nat.Prime 144341) := ⟨Elkies28.K28R066.datum184.prime⟩
noncomputable def split : SplitData 144341 where
  t0 := Elkies28.K28R066.datum184.translatedRoot
  t1 := Elkies28.K28R066.datum185.translatedRoot
  t2 := Elkies28.K28R066.datum186.translatedRoot
  exponent := Elkies28.K28R066.datum184.exponent
  root0 := Elkies28.K28R066.datum184.root
  root1 := Elkies28.K28R066.datum185.root
  root2 := Elkies28.K28R066.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13401, by decide⟩ ⟨13402, by decide⟩ ⟨13403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135865) = [(13401, 2), (13402, 2), (13403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum184 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum185 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum186 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum184 (mem067 Elkies28.K28R066.datum184 hm0) ⟨13401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum185 (mem067 Elkies28.K28R066.datum185 hm1) ⟨13402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum186 (mem067 Elkies28.K28R066.datum186 hm2) ⟨13403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135865

namespace Row135866
local instance : Fact (Nat.Prime 144409) := ⟨Elkies28.K28R066.datum188.prime⟩
noncomputable def split : SplitData 144409 where
  t0 := Elkies28.K28R066.datum188.translatedRoot
  t1 := Elkies28.K28R066.datum189.translatedRoot
  t2 := Elkies28.K28R066.datum190.translatedRoot
  exponent := Elkies28.K28R066.datum188.exponent
  root0 := Elkies28.K28R066.datum188.root
  root1 := Elkies28.K28R066.datum189.root
  root2 := Elkies28.K28R066.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13405, by decide⟩ ⟨13406, by decide⟩ ⟨13407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135866) = [(13405, 2), (13406, 2), (13407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum188 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum189 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum190 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum188 (mem067 Elkies28.K28R066.datum188 hm0) ⟨13405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum189 (mem067 Elkies28.K28R066.datum189 hm1) ⟨13406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum190 (mem067 Elkies28.K28R066.datum190 hm2) ⟨13407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135866

namespace Row135867
local instance : Fact (Nat.Prime 144569) := ⟨Elkies28.K28R066.datum197.prime⟩
noncomputable def split : SplitData 144569 where
  t0 := Elkies28.K28R066.datum197.translatedRoot
  t1 := Elkies28.K28R066.datum198.translatedRoot
  t2 := Elkies28.K28R066.datum199.translatedRoot
  exponent := Elkies28.K28R066.datum197.exponent
  root0 := Elkies28.K28R066.datum197.root
  root1 := Elkies28.K28R066.datum198.root
  root2 := Elkies28.K28R066.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13414, by decide⟩ ⟨13415, by decide⟩ ⟨13416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135867) = [(13414, 2), (13415, 2), (13416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum197 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum198 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum199 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum197 (mem067 Elkies28.K28R066.datum197 hm0) ⟨13414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum198 (mem067 Elkies28.K28R066.datum198 hm1) ⟨13415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum199 (mem067 Elkies28.K28R066.datum199 hm2) ⟨13416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135867

namespace Row135868
local instance : Fact (Nat.Prime 144583) := ⟨Elkies28.K28R067.datum001.prime⟩
noncomputable def split : SplitData 144583 where
  t0 := Elkies28.K28R067.datum001.translatedRoot
  t1 := Elkies28.K28R067.datum002.translatedRoot
  t2 := Elkies28.K28R067.datum003.translatedRoot
  exponent := Elkies28.K28R067.datum001.exponent
  root0 := Elkies28.K28R067.datum001.root
  root1 := Elkies28.K28R067.datum002.root
  root2 := Elkies28.K28R067.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13418, by decide⟩ ⟨13419, by decide⟩ ⟨13420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135868) = [(13418, 2), (13419, 2), (13420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum001 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum002 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum003 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum001 (mem067 Elkies28.K28R067.datum001 hm0) ⟨13418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum002 (mem067 Elkies28.K28R067.datum002 hm1) ⟨13419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum003 (mem067 Elkies28.K28R067.datum003 hm2) ⟨13420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135868

namespace Row135869
local instance : Fact (Nat.Prime 144593) := ⟨Elkies28.K28R067.datum005.prime⟩
noncomputable def split : SplitData 144593 where
  t0 := Elkies28.K28R067.datum005.translatedRoot
  t1 := Elkies28.K28R067.datum006.translatedRoot
  t2 := Elkies28.K28R067.datum007.translatedRoot
  exponent := Elkies28.K28R067.datum005.exponent
  root0 := Elkies28.K28R067.datum005.root
  root1 := Elkies28.K28R067.datum006.root
  root2 := Elkies28.K28R067.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13422, by decide⟩ ⟨13423, by decide⟩ ⟨13424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135869) = [(13422, 2), (13423, 2), (13424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum005 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum006 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum007 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum005 (mem067 Elkies28.K28R067.datum005 hm0) ⟨13422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum006 (mem067 Elkies28.K28R067.datum006 hm1) ⟨13423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum007 (mem067 Elkies28.K28R067.datum007 hm2) ⟨13424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135869

namespace Row135870
local instance : Fact (Nat.Prime 144889) := ⟨Elkies28.K28R067.datum022.prime⟩
noncomputable def split : SplitData 144889 where
  t0 := Elkies28.K28R067.datum022.translatedRoot
  t1 := Elkies28.K28R067.datum023.translatedRoot
  t2 := Elkies28.K28R067.datum024.translatedRoot
  exponent := Elkies28.K28R067.datum022.exponent
  root0 := Elkies28.K28R067.datum022.root
  root1 := Elkies28.K28R067.datum023.root
  root2 := Elkies28.K28R067.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13439, by decide⟩ ⟨13440, by decide⟩ ⟨13441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135870) = [(13439, 2), (13440, 2), (13441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum022 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum023 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum024 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum022 (mem067 Elkies28.K28R067.datum022 hm0) ⟨13439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum023 (mem067 Elkies28.K28R067.datum023 hm1) ⟨13440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum024 (mem067 Elkies28.K28R067.datum024 hm2) ⟨13441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135870

namespace Row135871
local instance : Fact (Nat.Prime 144917) := ⟨Elkies28.K28R067.datum026.prime⟩
noncomputable def split : SplitData 144917 where
  t0 := Elkies28.K28R067.datum026.translatedRoot
  t1 := Elkies28.K28R067.datum027.translatedRoot
  t2 := Elkies28.K28R067.datum028.translatedRoot
  exponent := Elkies28.K28R067.datum026.exponent
  root0 := Elkies28.K28R067.datum026.root
  root1 := Elkies28.K28R067.datum027.root
  root2 := Elkies28.K28R067.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13443, by decide⟩ ⟨13444, by decide⟩ ⟨13445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135871) = [(13443, 2), (13444, 2), (13445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum026 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum027 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum028 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum026 (mem067 Elkies28.K28R067.datum026 hm0) ⟨13443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum027 (mem067 Elkies28.K28R067.datum027 hm1) ⟨13444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum028 (mem067 Elkies28.K28R067.datum028 hm2) ⟨13445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135871

namespace Row135872
local instance : Fact (Nat.Prime 144941) := ⟨Elkies28.K28R067.datum030.prime⟩
noncomputable def split : SplitData 144941 where
  t0 := Elkies28.K28R067.datum030.translatedRoot
  t1 := Elkies28.K28R067.datum031.translatedRoot
  t2 := Elkies28.K28R067.datum032.translatedRoot
  exponent := Elkies28.K28R067.datum030.exponent
  root0 := Elkies28.K28R067.datum030.root
  root1 := Elkies28.K28R067.datum031.root
  root2 := Elkies28.K28R067.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13447, by decide⟩ ⟨13448, by decide⟩ ⟨13449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135872) = [(13447, 2), (13448, 2), (13449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum030 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum031 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum032 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum030 (mem067 Elkies28.K28R067.datum030 hm0) ⟨13447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum031 (mem067 Elkies28.K28R067.datum031 hm1) ⟨13448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum032 (mem067 Elkies28.K28R067.datum032 hm2) ⟨13449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135872

namespace Row135873
local instance : Fact (Nat.Prime 145037) := ⟨Elkies28.K28R067.datum039.prime⟩
noncomputable def split : SplitData 145037 where
  t0 := Elkies28.K28R067.datum039.translatedRoot
  t1 := Elkies28.K28R067.datum040.translatedRoot
  t2 := Elkies28.K28R067.datum041.translatedRoot
  exponent := Elkies28.K28R067.datum039.exponent
  root0 := Elkies28.K28R067.datum039.root
  root1 := Elkies28.K28R067.datum040.root
  root2 := Elkies28.K28R067.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13456, by decide⟩ ⟨13457, by decide⟩ ⟨13458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135873) = [(13456, 2), (13457, 2), (13458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum039 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum040 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum041 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum039 (mem067 Elkies28.K28R067.datum039 hm0) ⟨13456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum040 (mem067 Elkies28.K28R067.datum040 hm1) ⟨13457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum041 (mem067 Elkies28.K28R067.datum041 hm2) ⟨13458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135873

namespace Row135874
local instance : Fact (Nat.Prime 145069) := ⟨Elkies28.K28R067.datum044.prime⟩
noncomputable def split : SplitData 145069 where
  t0 := Elkies28.K28R067.datum044.translatedRoot
  t1 := Elkies28.K28R067.datum045.translatedRoot
  t2 := Elkies28.K28R067.datum046.translatedRoot
  exponent := Elkies28.K28R067.datum044.exponent
  root0 := Elkies28.K28R067.datum044.root
  root1 := Elkies28.K28R067.datum045.root
  root2 := Elkies28.K28R067.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13461, by decide⟩ ⟨13462, by decide⟩ ⟨13463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135874) = [(13461, 2), (13462, 2), (13463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum044 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum045 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum046 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum044 (mem067 Elkies28.K28R067.datum044 hm0) ⟨13461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum045 (mem067 Elkies28.K28R067.datum045 hm1) ⟨13462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum046 (mem067 Elkies28.K28R067.datum046 hm2) ⟨13463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135874

namespace Row135875
local instance : Fact (Nat.Prime 145193) := ⟨Elkies28.K28R067.datum050.prime⟩
noncomputable def split : SplitData 145193 where
  t0 := Elkies28.K28R067.datum050.translatedRoot
  t1 := Elkies28.K28R067.datum051.translatedRoot
  t2 := Elkies28.K28R067.datum052.translatedRoot
  exponent := Elkies28.K28R067.datum050.exponent
  root0 := Elkies28.K28R067.datum050.root
  root1 := Elkies28.K28R067.datum051.root
  root2 := Elkies28.K28R067.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13467, by decide⟩ ⟨13468, by decide⟩ ⟨13469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135875) = [(13467, 2), (13468, 2), (13469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum050 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum051 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum052 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum050 (mem067 Elkies28.K28R067.datum050 hm0) ⟨13467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum051 (mem067 Elkies28.K28R067.datum051 hm1) ⟨13468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum052 (mem067 Elkies28.K28R067.datum052 hm2) ⟨13469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135875

namespace Row135876
local instance : Fact (Nat.Prime 145207) := ⟨Elkies28.K28R067.datum053.prime⟩
noncomputable def split : SplitData 145207 where
  t0 := Elkies28.K28R067.datum053.translatedRoot
  t1 := Elkies28.K28R067.datum054.translatedRoot
  t2 := Elkies28.K28R067.datum055.translatedRoot
  exponent := Elkies28.K28R067.datum053.exponent
  root0 := Elkies28.K28R067.datum053.root
  root1 := Elkies28.K28R067.datum054.root
  root2 := Elkies28.K28R067.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13470, by decide⟩ ⟨13471, by decide⟩ ⟨13472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135876) = [(13470, 2), (13471, 2), (13472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum053 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum054 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum055 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum053 (mem067 Elkies28.K28R067.datum053 hm0) ⟨13470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum054 (mem067 Elkies28.K28R067.datum054 hm1) ⟨13471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum055 (mem067 Elkies28.K28R067.datum055 hm2) ⟨13472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135876

namespace Row135877
local instance : Fact (Nat.Prime 145213) := ⟨Elkies28.K28R067.datum056.prime⟩
noncomputable def split : SplitData 145213 where
  t0 := Elkies28.K28R067.datum056.translatedRoot
  t1 := Elkies28.K28R067.datum057.translatedRoot
  t2 := Elkies28.K28R067.datum058.translatedRoot
  exponent := Elkies28.K28R067.datum056.exponent
  root0 := Elkies28.K28R067.datum056.root
  root1 := Elkies28.K28R067.datum057.root
  root2 := Elkies28.K28R067.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13473, by decide⟩ ⟨13474, by decide⟩ ⟨13475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135877) = [(13473, 2), (13474, 2), (13475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum056 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum057 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum058 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum056 (mem067 Elkies28.K28R067.datum056 hm0) ⟨13473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum057 (mem067 Elkies28.K28R067.datum057 hm1) ⟨13474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum058 (mem067 Elkies28.K28R067.datum058 hm2) ⟨13475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135877

namespace Row135878
local instance : Fact (Nat.Prime 145289) := ⟨Elkies28.K28R067.datum061.prime⟩
noncomputable def split : SplitData 145289 where
  t0 := Elkies28.K28R067.datum061.translatedRoot
  t1 := Elkies28.K28R067.datum062.translatedRoot
  t2 := Elkies28.K28R067.datum063.translatedRoot
  exponent := Elkies28.K28R067.datum061.exponent
  root0 := Elkies28.K28R067.datum061.root
  root1 := Elkies28.K28R067.datum062.root
  root2 := Elkies28.K28R067.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13478, by decide⟩ ⟨13479, by decide⟩ ⟨13480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135878) = [(13478, 2), (13479, 2), (13480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum061 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum062 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum063 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum061 (mem067 Elkies28.K28R067.datum061 hm0) ⟨13478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum062 (mem067 Elkies28.K28R067.datum062 hm1) ⟨13479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum063 (mem067 Elkies28.K28R067.datum063 hm2) ⟨13480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135878

namespace Row135879
local instance : Fact (Nat.Prime 145303) := ⟨Elkies28.K28R067.datum064.prime⟩
noncomputable def split : SplitData 145303 where
  t0 := Elkies28.K28R067.datum064.translatedRoot
  t1 := Elkies28.K28R067.datum065.translatedRoot
  t2 := Elkies28.K28R067.datum066.translatedRoot
  exponent := Elkies28.K28R067.datum064.exponent
  root0 := Elkies28.K28R067.datum064.root
  root1 := Elkies28.K28R067.datum065.root
  root2 := Elkies28.K28R067.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13481, by decide⟩ ⟨13482, by decide⟩ ⟨13483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135879) = [(13481, 2), (13482, 2), (13483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum064 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum065 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum066 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum064 (mem067 Elkies28.K28R067.datum064 hm0) ⟨13481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum065 (mem067 Elkies28.K28R067.datum065 hm1) ⟨13482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum066 (mem067 Elkies28.K28R067.datum066 hm2) ⟨13483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135879

namespace Row135880
local instance : Fact (Nat.Prime 145349) := ⟨Elkies28.K28R067.datum068.prime⟩
noncomputable def split : SplitData 145349 where
  t0 := Elkies28.K28R067.datum068.translatedRoot
  t1 := Elkies28.K28R067.datum069.translatedRoot
  t2 := Elkies28.K28R067.datum070.translatedRoot
  exponent := Elkies28.K28R067.datum068.exponent
  root0 := Elkies28.K28R067.datum068.root
  root1 := Elkies28.K28R067.datum069.root
  root2 := Elkies28.K28R067.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13485, by decide⟩ ⟨13486, by decide⟩ ⟨13487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135880) = [(13485, 2), (13486, 2), (13487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum068 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum069 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum070 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum068 (mem067 Elkies28.K28R067.datum068 hm0) ⟨13485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum069 (mem067 Elkies28.K28R067.datum069 hm1) ⟨13486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum070 (mem067 Elkies28.K28R067.datum070 hm2) ⟨13487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135880

namespace Row135881
local instance : Fact (Nat.Prime 145517) := ⟨Elkies28.K28R067.datum085.prime⟩
noncomputable def split : SplitData 145517 where
  t0 := Elkies28.K28R067.datum085.translatedRoot
  t1 := Elkies28.K28R067.datum086.translatedRoot
  t2 := Elkies28.K28R067.datum087.translatedRoot
  exponent := Elkies28.K28R067.datum085.exponent
  root0 := Elkies28.K28R067.datum085.root
  root1 := Elkies28.K28R067.datum086.root
  root2 := Elkies28.K28R067.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13502, by decide⟩ ⟨13503, by decide⟩ ⟨13504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135881) = [(13502, 2), (13503, 2), (13504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum085 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum086 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum087 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum085 (mem067 Elkies28.K28R067.datum085 hm0) ⟨13502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum086 (mem067 Elkies28.K28R067.datum086 hm1) ⟨13503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum087 (mem067 Elkies28.K28R067.datum087 hm2) ⟨13504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135881

namespace Row135882
local instance : Fact (Nat.Prime 145633) := ⟨Elkies28.K28R067.datum094.prime⟩
noncomputable def split : SplitData 145633 where
  t0 := Elkies28.K28R067.datum094.translatedRoot
  t1 := Elkies28.K28R067.datum095.translatedRoot
  t2 := Elkies28.K28R067.datum096.translatedRoot
  exponent := Elkies28.K28R067.datum094.exponent
  root0 := Elkies28.K28R067.datum094.root
  root1 := Elkies28.K28R067.datum095.root
  root2 := Elkies28.K28R067.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13511, by decide⟩ ⟨13512, by decide⟩ ⟨13513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135882) = [(13511, 2), (13512, 2), (13513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum094 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum095 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum096 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum094 (mem067 Elkies28.K28R067.datum094 hm0) ⟨13511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum095 (mem067 Elkies28.K28R067.datum095 hm1) ⟨13512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum096 (mem067 Elkies28.K28R067.datum096 hm2) ⟨13513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135882

namespace Row135883
local instance : Fact (Nat.Prime 145679) := ⟨Elkies28.K28R067.datum098.prime⟩
noncomputable def split : SplitData 145679 where
  t0 := Elkies28.K28R067.datum098.translatedRoot
  t1 := Elkies28.K28R067.datum099.translatedRoot
  t2 := Elkies28.K28R067.datum100.translatedRoot
  exponent := Elkies28.K28R067.datum098.exponent
  root0 := Elkies28.K28R067.datum098.root
  root1 := Elkies28.K28R067.datum099.root
  root2 := Elkies28.K28R067.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13515, by decide⟩ ⟨13516, by decide⟩ ⟨13517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135883) = [(13515, 2), (13516, 2), (13517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum098 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum099 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum100 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum098 (mem067 Elkies28.K28R067.datum098 hm0) ⟨13515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum099 (mem067 Elkies28.K28R067.datum099 hm1) ⟨13516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum100 (mem067 Elkies28.K28R067.datum100 hm2) ⟨13517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135883

namespace Row135884
local instance : Fact (Nat.Prime 145757) := ⟨Elkies28.K28R067.datum104.prime⟩
noncomputable def split : SplitData 145757 where
  t0 := Elkies28.K28R067.datum104.translatedRoot
  t1 := Elkies28.K28R067.datum105.translatedRoot
  t2 := Elkies28.K28R067.datum106.translatedRoot
  exponent := Elkies28.K28R067.datum104.exponent
  root0 := Elkies28.K28R067.datum104.root
  root1 := Elkies28.K28R067.datum105.root
  root2 := Elkies28.K28R067.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13521, by decide⟩ ⟨13522, by decide⟩ ⟨13523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135884) = [(13521, 2), (13522, 2), (13523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum104 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum105 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum106 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum104 (mem067 Elkies28.K28R067.datum104 hm0) ⟨13521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum105 (mem067 Elkies28.K28R067.datum105 hm1) ⟨13522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum106 (mem067 Elkies28.K28R067.datum106 hm2) ⟨13523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135884

namespace Row135885
local instance : Fact (Nat.Prime 145799) := ⟨Elkies28.K28R067.datum110.prime⟩
noncomputable def split : SplitData 145799 where
  t0 := Elkies28.K28R067.datum110.translatedRoot
  t1 := Elkies28.K28R067.datum111.translatedRoot
  t2 := Elkies28.K28R067.datum112.translatedRoot
  exponent := Elkies28.K28R067.datum110.exponent
  root0 := Elkies28.K28R067.datum110.root
  root1 := Elkies28.K28R067.datum111.root
  root2 := Elkies28.K28R067.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13527, by decide⟩ ⟨13528, by decide⟩ ⟨13529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135885) = [(13527, 2), (13528, 2), (13529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum110 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum111 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum112 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum110 (mem067 Elkies28.K28R067.datum110 hm0) ⟨13527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum111 (mem067 Elkies28.K28R067.datum111 hm1) ⟨13528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum112 (mem067 Elkies28.K28R067.datum112 hm2) ⟨13529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135885

namespace Row135886
local instance : Fact (Nat.Prime 145819) := ⟨Elkies28.K28R067.datum114.prime⟩
noncomputable def split : SplitData 145819 where
  t0 := Elkies28.K28R067.datum114.translatedRoot
  t1 := Elkies28.K28R067.datum115.translatedRoot
  t2 := Elkies28.K28R067.datum116.translatedRoot
  exponent := Elkies28.K28R067.datum114.exponent
  root0 := Elkies28.K28R067.datum114.root
  root1 := Elkies28.K28R067.datum115.root
  root2 := Elkies28.K28R067.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13531, by decide⟩ ⟨13532, by decide⟩ ⟨13533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135886) = [(13531, 2), (13532, 2), (13533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum114 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum115 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum116 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum114 (mem067 Elkies28.K28R067.datum114 hm0) ⟨13531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum115 (mem067 Elkies28.K28R067.datum115 hm1) ⟨13532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum116 (mem067 Elkies28.K28R067.datum116 hm2) ⟨13533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135886

namespace Row135887
local instance : Fact (Nat.Prime 145897) := ⟨Elkies28.K28R067.datum121.prime⟩
noncomputable def split : SplitData 145897 where
  t0 := Elkies28.K28R067.datum121.translatedRoot
  t1 := Elkies28.K28R067.datum122.translatedRoot
  t2 := Elkies28.K28R067.datum123.translatedRoot
  exponent := Elkies28.K28R067.datum121.exponent
  root0 := Elkies28.K28R067.datum121.root
  root1 := Elkies28.K28R067.datum122.root
  root2 := Elkies28.K28R067.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13538, by decide⟩ ⟨13539, by decide⟩ ⟨13540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135887) = [(13538, 2), (13539, 2), (13540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum121 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum122 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum123 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum121 (mem067 Elkies28.K28R067.datum121 hm0) ⟨13538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum122 (mem067 Elkies28.K28R067.datum122 hm1) ⟨13539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum123 (mem067 Elkies28.K28R067.datum123 hm2) ⟨13540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135887

namespace Row135888
local instance : Fact (Nat.Prime 145949) := ⟨Elkies28.K28R067.datum126.prime⟩
noncomputable def split : SplitData 145949 where
  t0 := Elkies28.K28R067.datum126.translatedRoot
  t1 := Elkies28.K28R067.datum127.translatedRoot
  t2 := Elkies28.K28R067.datum128.translatedRoot
  exponent := Elkies28.K28R067.datum126.exponent
  root0 := Elkies28.K28R067.datum126.root
  root1 := Elkies28.K28R067.datum127.root
  root2 := Elkies28.K28R067.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13543, by decide⟩ ⟨13544, by decide⟩ ⟨13545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135888) = [(13543, 2), (13544, 2), (13545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum126 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum127 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum128 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum126 (mem067 Elkies28.K28R067.datum126 hm0) ⟨13543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum127 (mem067 Elkies28.K28R067.datum127 hm1) ⟨13544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum128 (mem067 Elkies28.K28R067.datum128 hm2) ⟨13545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135888

namespace Row135889
local instance : Fact (Nat.Prime 145969) := ⟨Elkies28.K28R067.datum130.prime⟩
noncomputable def split : SplitData 145969 where
  t0 := Elkies28.K28R067.datum130.translatedRoot
  t1 := Elkies28.K28R067.datum131.translatedRoot
  t2 := Elkies28.K28R067.datum132.translatedRoot
  exponent := Elkies28.K28R067.datum130.exponent
  root0 := Elkies28.K28R067.datum130.root
  root1 := Elkies28.K28R067.datum131.root
  root2 := Elkies28.K28R067.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13547, by decide⟩ ⟨13548, by decide⟩ ⟨13549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135889) = [(13547, 2), (13548, 2), (13549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum130 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum131 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum132 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum130 (mem067 Elkies28.K28R067.datum130 hm0) ⟨13547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum131 (mem067 Elkies28.K28R067.datum131 hm1) ⟨13548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum132 (mem067 Elkies28.K28R067.datum132 hm2) ⟨13549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135889

namespace Row135890
local instance : Fact (Nat.Prime 146009) := ⟨Elkies28.K28R067.datum134.prime⟩
noncomputable def split : SplitData 146009 where
  t0 := Elkies28.K28R067.datum134.translatedRoot
  t1 := Elkies28.K28R067.datum135.translatedRoot
  t2 := Elkies28.K28R067.datum136.translatedRoot
  exponent := Elkies28.K28R067.datum134.exponent
  root0 := Elkies28.K28R067.datum134.root
  root1 := Elkies28.K28R067.datum135.root
  root2 := Elkies28.K28R067.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13551, by decide⟩ ⟨13552, by decide⟩ ⟨13553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135890) = [(13551, 2), (13552, 2), (13553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum134 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum135 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum136 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum134 (mem067 Elkies28.K28R067.datum134 hm0) ⟨13551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum135 (mem067 Elkies28.K28R067.datum135 hm1) ⟨13552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum136 (mem067 Elkies28.K28R067.datum136 hm2) ⟨13553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135890

namespace Row135891
local instance : Fact (Nat.Prime 146033) := ⟨Elkies28.K28R067.datum137.prime⟩
noncomputable def split : SplitData 146033 where
  t0 := Elkies28.K28R067.datum137.translatedRoot
  t1 := Elkies28.K28R067.datum138.translatedRoot
  t2 := Elkies28.K28R067.datum139.translatedRoot
  exponent := Elkies28.K28R067.datum137.exponent
  root0 := Elkies28.K28R067.datum137.root
  root1 := Elkies28.K28R067.datum138.root
  root2 := Elkies28.K28R067.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13554, by decide⟩ ⟨13555, by decide⟩ ⟨13556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135891) = [(13554, 2), (13555, 2), (13556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum137 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum138 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum139 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum137 (mem067 Elkies28.K28R067.datum137 hm0) ⟨13554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum138 (mem067 Elkies28.K28R067.datum138 hm1) ⟨13555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum139 (mem067 Elkies28.K28R067.datum139 hm2) ⟨13556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135891

namespace Row135892
local instance : Fact (Nat.Prime 146173) := ⟨Elkies28.K28R067.datum145.prime⟩
noncomputable def split : SplitData 146173 where
  t0 := Elkies28.K28R067.datum145.translatedRoot
  t1 := Elkies28.K28R067.datum146.translatedRoot
  t2 := Elkies28.K28R067.datum147.translatedRoot
  exponent := Elkies28.K28R067.datum145.exponent
  root0 := Elkies28.K28R067.datum145.root
  root1 := Elkies28.K28R067.datum146.root
  root2 := Elkies28.K28R067.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13562, by decide⟩ ⟨13563, by decide⟩ ⟨13564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135892) = [(13562, 2), (13563, 2), (13564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum145 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum146 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum147 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum145 (mem067 Elkies28.K28R067.datum145 hm0) ⟨13562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum146 (mem067 Elkies28.K28R067.datum146 hm1) ⟨13563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum147 (mem067 Elkies28.K28R067.datum147 hm2) ⟨13564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135892

namespace Row135893
local instance : Fact (Nat.Prime 146221) := ⟨Elkies28.K28R067.datum151.prime⟩
noncomputable def split : SplitData 146221 where
  t0 := Elkies28.K28R067.datum151.translatedRoot
  t1 := Elkies28.K28R067.datum152.translatedRoot
  t2 := Elkies28.K28R067.datum153.translatedRoot
  exponent := Elkies28.K28R067.datum151.exponent
  root0 := Elkies28.K28R067.datum151.root
  root1 := Elkies28.K28R067.datum152.root
  root2 := Elkies28.K28R067.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13568, by decide⟩ ⟨13569, by decide⟩ ⟨13570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135893) = [(13568, 2), (13569, 2), (13570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum151 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum152 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum153 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum151 (mem067 Elkies28.K28R067.datum151 hm0) ⟨13568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum152 (mem067 Elkies28.K28R067.datum152 hm1) ⟨13569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum153 (mem067 Elkies28.K28R067.datum153 hm2) ⟨13570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135893

namespace Row135894
local instance : Fact (Nat.Prime 146249) := ⟨Elkies28.K28R067.datum155.prime⟩
noncomputable def split : SplitData 146249 where
  t0 := Elkies28.K28R067.datum155.translatedRoot
  t1 := Elkies28.K28R067.datum156.translatedRoot
  t2 := Elkies28.K28R067.datum157.translatedRoot
  exponent := Elkies28.K28R067.datum155.exponent
  root0 := Elkies28.K28R067.datum155.root
  root1 := Elkies28.K28R067.datum156.root
  root2 := Elkies28.K28R067.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13572, by decide⟩ ⟨13573, by decide⟩ ⟨13574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135894) = [(13572, 2), (13573, 2), (13574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum155 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum156 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum157 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum155 (mem067 Elkies28.K28R067.datum155 hm0) ⟨13572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum156 (mem067 Elkies28.K28R067.datum156 hm1) ⟨13573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum157 (mem067 Elkies28.K28R067.datum157 hm2) ⟨13574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135894

namespace Row135895
local instance : Fact (Nat.Prime 146407) := ⟨Elkies28.K28R067.datum167.prime⟩
noncomputable def split : SplitData 146407 where
  t0 := Elkies28.K28R067.datum167.translatedRoot
  t1 := Elkies28.K28R067.datum168.translatedRoot
  t2 := Elkies28.K28R067.datum169.translatedRoot
  exponent := Elkies28.K28R067.datum167.exponent
  root0 := Elkies28.K28R067.datum167.root
  root1 := Elkies28.K28R067.datum168.root
  root2 := Elkies28.K28R067.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13584, by decide⟩ ⟨13585, by decide⟩ ⟨13586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135895) = [(13584, 2), (13585, 2), (13586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum167 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum168 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum169 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum167 (mem067 Elkies28.K28R067.datum167 hm0) ⟨13584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum168 (mem067 Elkies28.K28R067.datum168 hm1) ⟨13585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum169 (mem067 Elkies28.K28R067.datum169 hm2) ⟨13586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135895

namespace Row135896
local instance : Fact (Nat.Prime 146477) := ⟨Elkies28.K28R067.datum172.prime⟩
noncomputable def split : SplitData 146477 where
  t0 := Elkies28.K28R067.datum172.translatedRoot
  t1 := Elkies28.K28R067.datum173.translatedRoot
  t2 := Elkies28.K28R067.datum174.translatedRoot
  exponent := Elkies28.K28R067.datum172.exponent
  root0 := Elkies28.K28R067.datum172.root
  root1 := Elkies28.K28R067.datum173.root
  root2 := Elkies28.K28R067.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13589, by decide⟩ ⟨13590, by decide⟩ ⟨13591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135896) = [(13589, 2), (13590, 2), (13591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum172 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum173 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum174 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum172 (mem067 Elkies28.K28R067.datum172 hm0) ⟨13589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum173 (mem067 Elkies28.K28R067.datum173 hm1) ⟨13590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum174 (mem067 Elkies28.K28R067.datum174 hm2) ⟨13591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135896

namespace Row135897
local instance : Fact (Nat.Prime 146543) := ⟨Elkies28.K28R067.datum178.prime⟩
noncomputable def split : SplitData 146543 where
  t0 := Elkies28.K28R067.datum178.translatedRoot
  t1 := Elkies28.K28R067.datum179.translatedRoot
  t2 := Elkies28.K28R067.datum180.translatedRoot
  exponent := Elkies28.K28R067.datum178.exponent
  root0 := Elkies28.K28R067.datum178.root
  root1 := Elkies28.K28R067.datum179.root
  root2 := Elkies28.K28R067.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13595, by decide⟩ ⟨13596, by decide⟩ ⟨13597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135897) = [(13595, 2), (13596, 2), (13597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum178 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum179 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum180 ∈ Elkies28.K28C067.rawData := by simp [Elkies28.K28C067.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum178 (mem067 Elkies28.K28R067.datum178 hm0) ⟨13595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum179 (mem067 Elkies28.K28R067.datum179 hm1) ⟨13596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum180 (mem067 Elkies28.K28R067.datum180 hm2) ⟨13597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135897

namespace Row135898
local instance : Fact (Nat.Prime 146669) := ⟨Elkies28.K28R067.datum184.prime⟩
noncomputable def split : SplitData 146669 where
  t0 := Elkies28.K28R067.datum184.translatedRoot
  t1 := Elkies28.K28R067.datum185.translatedRoot
  t2 := Elkies28.K28R067.datum186.translatedRoot
  exponent := Elkies28.K28R067.datum184.exponent
  root0 := Elkies28.K28R067.datum184.root
  root1 := Elkies28.K28R067.datum185.root
  root2 := Elkies28.K28R067.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13601, by decide⟩ ⟨13602, by decide⟩ ⟨13603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135898) = [(13601, 2), (13602, 2), (13603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum184 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum185 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum186 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum184 (mem068 Elkies28.K28R067.datum184 hm0) ⟨13601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum185 (mem068 Elkies28.K28R067.datum185 hm1) ⟨13602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum186 (mem068 Elkies28.K28R067.datum186 hm2) ⟨13603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135898

namespace Row135899
local instance : Fact (Nat.Prime 146749) := ⟨Elkies28.K28R067.datum190.prime⟩
noncomputable def split : SplitData 146749 where
  t0 := Elkies28.K28R067.datum190.translatedRoot
  t1 := Elkies28.K28R067.datum191.translatedRoot
  t2 := Elkies28.K28R067.datum192.translatedRoot
  exponent := Elkies28.K28R067.datum190.exponent
  root0 := Elkies28.K28R067.datum190.root
  root1 := Elkies28.K28R067.datum191.root
  root2 := Elkies28.K28R067.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13607, by decide⟩ ⟨13608, by decide⟩ ⟨13609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135899) = [(13607, 2), (13608, 2), (13609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum190 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum191 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum192 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R067.datum190 (mem068 Elkies28.K28R067.datum190 hm0) ⟨13607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum191 (mem068 Elkies28.K28R067.datum191 hm1) ⟨13608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R067.datum192 (mem068 Elkies28.K28R067.datum192 hm2) ⟨13609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135899

namespace Row135900
local instance : Fact (Nat.Prime 146933) := ⟨Elkies28.K28R068.datum001.prime⟩
noncomputable def split : SplitData 146933 where
  t0 := Elkies28.K28R068.datum001.translatedRoot
  t1 := Elkies28.K28R068.datum002.translatedRoot
  t2 := Elkies28.K28R068.datum003.translatedRoot
  exponent := Elkies28.K28R068.datum001.exponent
  root0 := Elkies28.K28R068.datum001.root
  root1 := Elkies28.K28R068.datum002.root
  root2 := Elkies28.K28R068.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13618, by decide⟩ ⟨13619, by decide⟩ ⟨13620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135900) = [(13618, 2), (13619, 2), (13620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum001 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum002 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum003 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum001 (mem068 Elkies28.K28R068.datum001 hm0) ⟨13618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum002 (mem068 Elkies28.K28R068.datum002 hm1) ⟨13619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum003 (mem068 Elkies28.K28R068.datum003 hm2) ⟨13620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135900

namespace Row135901
local instance : Fact (Nat.Prime 146941) := ⟨Elkies28.K28R068.datum004.prime⟩
noncomputable def split : SplitData 146941 where
  t0 := Elkies28.K28R068.datum004.translatedRoot
  t1 := Elkies28.K28R068.datum005.translatedRoot
  t2 := Elkies28.K28R068.datum006.translatedRoot
  exponent := Elkies28.K28R068.datum004.exponent
  root0 := Elkies28.K28R068.datum004.root
  root1 := Elkies28.K28R068.datum005.root
  root2 := Elkies28.K28R068.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13621, by decide⟩ ⟨13622, by decide⟩ ⟨13623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135901) = [(13621, 2), (13622, 2), (13623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum004 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum005 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum006 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum004 (mem068 Elkies28.K28R068.datum004 hm0) ⟨13621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum005 (mem068 Elkies28.K28R068.datum005 hm1) ⟨13622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum006 (mem068 Elkies28.K28R068.datum006 hm2) ⟨13623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135901

namespace Row135902
local instance : Fact (Nat.Prime 147011) := ⟨Elkies28.K28R068.datum009.prime⟩
noncomputable def split : SplitData 147011 where
  t0 := Elkies28.K28R068.datum009.translatedRoot
  t1 := Elkies28.K28R068.datum010.translatedRoot
  t2 := Elkies28.K28R068.datum011.translatedRoot
  exponent := Elkies28.K28R068.datum009.exponent
  root0 := Elkies28.K28R068.datum009.root
  root1 := Elkies28.K28R068.datum010.root
  root2 := Elkies28.K28R068.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13626, by decide⟩ ⟨13627, by decide⟩ ⟨13628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135902) = [(13626, 2), (13627, 2), (13628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum009 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum010 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum011 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum009 (mem068 Elkies28.K28R068.datum009 hm0) ⟨13626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum010 (mem068 Elkies28.K28R068.datum010 hm1) ⟨13627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum011 (mem068 Elkies28.K28R068.datum011 hm2) ⟨13628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135902

namespace Row135903
local instance : Fact (Nat.Prime 147029) := ⟨Elkies28.K28R068.datum012.prime⟩
noncomputable def split : SplitData 147029 where
  t0 := Elkies28.K28R068.datum012.translatedRoot
  t1 := Elkies28.K28R068.datum013.translatedRoot
  t2 := Elkies28.K28R068.datum014.translatedRoot
  exponent := Elkies28.K28R068.datum012.exponent
  root0 := Elkies28.K28R068.datum012.root
  root1 := Elkies28.K28R068.datum013.root
  root2 := Elkies28.K28R068.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13629, by decide⟩ ⟨13630, by decide⟩ ⟨13631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135903) = [(13629, 2), (13630, 2), (13631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum012 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum013 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum014 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum012 (mem068 Elkies28.K28R068.datum012 hm0) ⟨13629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum013 (mem068 Elkies28.K28R068.datum013 hm1) ⟨13630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum014 (mem068 Elkies28.K28R068.datum014 hm2) ⟨13631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135903

namespace Row135904
local instance : Fact (Nat.Prime 147031) := ⟨Elkies28.K28R068.datum015.prime⟩
noncomputable def split : SplitData 147031 where
  t0 := Elkies28.K28R068.datum015.translatedRoot
  t1 := Elkies28.K28R068.datum016.translatedRoot
  t2 := Elkies28.K28R068.datum017.translatedRoot
  exponent := Elkies28.K28R068.datum015.exponent
  root0 := Elkies28.K28R068.datum015.root
  root1 := Elkies28.K28R068.datum016.root
  root2 := Elkies28.K28R068.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13632, by decide⟩ ⟨13633, by decide⟩ ⟨13634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135904) = [(13632, 2), (13633, 2), (13634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum015 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum016 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum017 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum015 (mem068 Elkies28.K28R068.datum015 hm0) ⟨13632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum016 (mem068 Elkies28.K28R068.datum016 hm1) ⟨13633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum017 (mem068 Elkies28.K28R068.datum017 hm2) ⟨13634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135904

namespace Row135905
local instance : Fact (Nat.Prime 147097) := ⟨Elkies28.K28R068.datum020.prime⟩
noncomputable def split : SplitData 147097 where
  t0 := Elkies28.K28R068.datum020.translatedRoot
  t1 := Elkies28.K28R068.datum021.translatedRoot
  t2 := Elkies28.K28R068.datum022.translatedRoot
  exponent := Elkies28.K28R068.datum020.exponent
  root0 := Elkies28.K28R068.datum020.root
  root1 := Elkies28.K28R068.datum021.root
  root2 := Elkies28.K28R068.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13637, by decide⟩ ⟨13638, by decide⟩ ⟨13639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135905) = [(13637, 2), (13638, 2), (13639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum020 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum021 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum022 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum020 (mem068 Elkies28.K28R068.datum020 hm0) ⟨13637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum021 (mem068 Elkies28.K28R068.datum021 hm1) ⟨13638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum022 (mem068 Elkies28.K28R068.datum022 hm2) ⟨13639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135905

namespace Row135906
local instance : Fact (Nat.Prime 147209) := ⟨Elkies28.K28R068.datum027.prime⟩
noncomputable def split : SplitData 147209 where
  t0 := Elkies28.K28R068.datum027.translatedRoot
  t1 := Elkies28.K28R068.datum028.translatedRoot
  t2 := Elkies28.K28R068.datum029.translatedRoot
  exponent := Elkies28.K28R068.datum027.exponent
  root0 := Elkies28.K28R068.datum027.root
  root1 := Elkies28.K28R068.datum028.root
  root2 := Elkies28.K28R068.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13644, by decide⟩ ⟨13645, by decide⟩ ⟨13646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135906) = [(13644, 2), (13645, 2), (13646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum027 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum028 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum029 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum027 (mem068 Elkies28.K28R068.datum027 hm0) ⟨13644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum028 (mem068 Elkies28.K28R068.datum028 hm1) ⟨13645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum029 (mem068 Elkies28.K28R068.datum029 hm2) ⟨13646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135906

namespace Row135907
local instance : Fact (Nat.Prime 147311) := ⟨Elkies28.K28R068.datum036.prime⟩
noncomputable def split : SplitData 147311 where
  t0 := Elkies28.K28R068.datum036.translatedRoot
  t1 := Elkies28.K28R068.datum037.translatedRoot
  t2 := Elkies28.K28R068.datum038.translatedRoot
  exponent := Elkies28.K28R068.datum036.exponent
  root0 := Elkies28.K28R068.datum036.root
  root1 := Elkies28.K28R068.datum037.root
  root2 := Elkies28.K28R068.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13653, by decide⟩ ⟨13654, by decide⟩ ⟨13655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135907) = [(13653, 2), (13654, 2), (13655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum036 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum037 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum038 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum036 (mem068 Elkies28.K28R068.datum036 hm0) ⟨13653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum037 (mem068 Elkies28.K28R068.datum037 hm1) ⟨13654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum038 (mem068 Elkies28.K28R068.datum038 hm2) ⟨13655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135907

namespace Row135908
local instance : Fact (Nat.Prime 147331) := ⟨Elkies28.K28R068.datum039.prime⟩
noncomputable def split : SplitData 147331 where
  t0 := Elkies28.K28R068.datum039.translatedRoot
  t1 := Elkies28.K28R068.datum040.translatedRoot
  t2 := Elkies28.K28R068.datum041.translatedRoot
  exponent := Elkies28.K28R068.datum039.exponent
  root0 := Elkies28.K28R068.datum039.root
  root1 := Elkies28.K28R068.datum040.root
  root2 := Elkies28.K28R068.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13656, by decide⟩ ⟨13657, by decide⟩ ⟨13658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135908) = [(13656, 2), (13657, 2), (13658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum039 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum040 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum041 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum039 (mem068 Elkies28.K28R068.datum039 hm0) ⟨13656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum040 (mem068 Elkies28.K28R068.datum040 hm1) ⟨13657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum041 (mem068 Elkies28.K28R068.datum041 hm2) ⟨13658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135908

namespace Row135909
local instance : Fact (Nat.Prime 147517) := ⟨Elkies28.K28R068.datum050.prime⟩
noncomputable def split : SplitData 147517 where
  t0 := Elkies28.K28R068.datum050.translatedRoot
  t1 := Elkies28.K28R068.datum051.translatedRoot
  t2 := Elkies28.K28R068.datum052.translatedRoot
  exponent := Elkies28.K28R068.datum050.exponent
  root0 := Elkies28.K28R068.datum050.root
  root1 := Elkies28.K28R068.datum051.root
  root2 := Elkies28.K28R068.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13667, by decide⟩ ⟨13668, by decide⟩ ⟨13669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135909) = [(13667, 2), (13668, 2), (13669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum050 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum051 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum052 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum050 (mem068 Elkies28.K28R068.datum050 hm0) ⟨13667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum051 (mem068 Elkies28.K28R068.datum051 hm1) ⟨13668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum052 (mem068 Elkies28.K28R068.datum052 hm2) ⟨13669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135909

namespace Row135910
local instance : Fact (Nat.Prime 147551) := ⟨Elkies28.K28R068.datum054.prime⟩
noncomputable def split : SplitData 147551 where
  t0 := Elkies28.K28R068.datum054.translatedRoot
  t1 := Elkies28.K28R068.datum055.translatedRoot
  t2 := Elkies28.K28R068.datum056.translatedRoot
  exponent := Elkies28.K28R068.datum054.exponent
  root0 := Elkies28.K28R068.datum054.root
  root1 := Elkies28.K28R068.datum055.root
  root2 := Elkies28.K28R068.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13671, by decide⟩ ⟨13672, by decide⟩ ⟨13673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135910) = [(13671, 2), (13672, 2), (13673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum054 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum055 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum056 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum054 (mem068 Elkies28.K28R068.datum054 hm0) ⟨13671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum055 (mem068 Elkies28.K28R068.datum055 hm1) ⟨13672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum056 (mem068 Elkies28.K28R068.datum056 hm2) ⟨13673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135910

namespace Row135911
local instance : Fact (Nat.Prime 147557) := ⟨Elkies28.K28R068.datum057.prime⟩
noncomputable def split : SplitData 147557 where
  t0 := Elkies28.K28R068.datum057.translatedRoot
  t1 := Elkies28.K28R068.datum058.translatedRoot
  t2 := Elkies28.K28R068.datum059.translatedRoot
  exponent := Elkies28.K28R068.datum057.exponent
  root0 := Elkies28.K28R068.datum057.root
  root1 := Elkies28.K28R068.datum058.root
  root2 := Elkies28.K28R068.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13674, by decide⟩ ⟨13675, by decide⟩ ⟨13676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135911) = [(13674, 2), (13675, 2), (13676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum057 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum058 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum059 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum057 (mem068 Elkies28.K28R068.datum057 hm0) ⟨13674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum058 (mem068 Elkies28.K28R068.datum058 hm1) ⟨13675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum059 (mem068 Elkies28.K28R068.datum059 hm2) ⟨13676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135911

namespace Row135912
local instance : Fact (Nat.Prime 147613) := ⟨Elkies28.K28R068.datum062.prime⟩
noncomputable def split : SplitData 147613 where
  t0 := Elkies28.K28R068.datum062.translatedRoot
  t1 := Elkies28.K28R068.datum063.translatedRoot
  t2 := Elkies28.K28R068.datum064.translatedRoot
  exponent := Elkies28.K28R068.datum062.exponent
  root0 := Elkies28.K28R068.datum062.root
  root1 := Elkies28.K28R068.datum063.root
  root2 := Elkies28.K28R068.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13679, by decide⟩ ⟨13680, by decide⟩ ⟨13681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135912) = [(13679, 2), (13680, 2), (13681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum063 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum064 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum062 (mem068 Elkies28.K28R068.datum062 hm0) ⟨13679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum063 (mem068 Elkies28.K28R068.datum063 hm1) ⟨13680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum064 (mem068 Elkies28.K28R068.datum064 hm2) ⟨13681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135912

namespace Row135913
local instance : Fact (Nat.Prime 147703) := ⟨Elkies28.K28R068.datum069.prime⟩
noncomputable def split : SplitData 147703 where
  t0 := Elkies28.K28R068.datum069.translatedRoot
  t1 := Elkies28.K28R068.datum070.translatedRoot
  t2 := Elkies28.K28R068.datum071.translatedRoot
  exponent := Elkies28.K28R068.datum069.exponent
  root0 := Elkies28.K28R068.datum069.root
  root1 := Elkies28.K28R068.datum070.root
  root2 := Elkies28.K28R068.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13686, by decide⟩ ⟨13687, by decide⟩ ⟨13688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135913) = [(13686, 2), (13687, 2), (13688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum069 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum070 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum071 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum069 (mem068 Elkies28.K28R068.datum069 hm0) ⟨13686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum070 (mem068 Elkies28.K28R068.datum070 hm1) ⟨13687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum071 (mem068 Elkies28.K28R068.datum071 hm2) ⟨13688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135913

namespace Row135914
local instance : Fact (Nat.Prime 147709) := ⟨Elkies28.K28R068.datum072.prime⟩
noncomputable def split : SplitData 147709 where
  t0 := Elkies28.K28R068.datum072.translatedRoot
  t1 := Elkies28.K28R068.datum073.translatedRoot
  t2 := Elkies28.K28R068.datum074.translatedRoot
  exponent := Elkies28.K28R068.datum072.exponent
  root0 := Elkies28.K28R068.datum072.root
  root1 := Elkies28.K28R068.datum073.root
  root2 := Elkies28.K28R068.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13689, by decide⟩ ⟨13690, by decide⟩ ⟨13691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135914) = [(13689, 2), (13690, 2), (13691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum072 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum073 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum074 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum072 (mem068 Elkies28.K28R068.datum072 hm0) ⟨13689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum073 (mem068 Elkies28.K28R068.datum073 hm1) ⟨13690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum074 (mem068 Elkies28.K28R068.datum074 hm2) ⟨13691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135914

namespace Row135915
local instance : Fact (Nat.Prime 147739) := ⟨Elkies28.K28R068.datum076.prime⟩
noncomputable def split : SplitData 147739 where
  t0 := Elkies28.K28R068.datum076.translatedRoot
  t1 := Elkies28.K28R068.datum077.translatedRoot
  t2 := Elkies28.K28R068.datum078.translatedRoot
  exponent := Elkies28.K28R068.datum076.exponent
  root0 := Elkies28.K28R068.datum076.root
  root1 := Elkies28.K28R068.datum077.root
  root2 := Elkies28.K28R068.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13693, by decide⟩ ⟨13694, by decide⟩ ⟨13695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135915) = [(13693, 2), (13694, 2), (13695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum076 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum077 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum078 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum076 (mem068 Elkies28.K28R068.datum076 hm0) ⟨13693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum077 (mem068 Elkies28.K28R068.datum077 hm1) ⟨13694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum078 (mem068 Elkies28.K28R068.datum078 hm2) ⟨13695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135915

namespace Row135916
local instance : Fact (Nat.Prime 147743) := ⟨Elkies28.K28R068.datum079.prime⟩
noncomputable def split : SplitData 147743 where
  t0 := Elkies28.K28R068.datum079.translatedRoot
  t1 := Elkies28.K28R068.datum080.translatedRoot
  t2 := Elkies28.K28R068.datum081.translatedRoot
  exponent := Elkies28.K28R068.datum079.exponent
  root0 := Elkies28.K28R068.datum079.root
  root1 := Elkies28.K28R068.datum080.root
  root2 := Elkies28.K28R068.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13696, by decide⟩ ⟨13697, by decide⟩ ⟨13698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135916) = [(13696, 2), (13697, 2), (13698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum079 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum080 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum081 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum079 (mem068 Elkies28.K28R068.datum079 hm0) ⟨13696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum080 (mem068 Elkies28.K28R068.datum080 hm1) ⟨13697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum081 (mem068 Elkies28.K28R068.datum081 hm2) ⟨13698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135916

namespace Row135917
local instance : Fact (Nat.Prime 147761) := ⟨Elkies28.K28R068.datum082.prime⟩
noncomputable def split : SplitData 147761 where
  t0 := Elkies28.K28R068.datum082.translatedRoot
  t1 := Elkies28.K28R068.datum083.translatedRoot
  t2 := Elkies28.K28R068.datum084.translatedRoot
  exponent := Elkies28.K28R068.datum082.exponent
  root0 := Elkies28.K28R068.datum082.root
  root1 := Elkies28.K28R068.datum083.root
  root2 := Elkies28.K28R068.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13699, by decide⟩ ⟨13700, by decide⟩ ⟨13701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135917) = [(13699, 2), (13700, 2), (13701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum082 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum083 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum084 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum082 (mem068 Elkies28.K28R068.datum082 hm0) ⟨13699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum083 (mem068 Elkies28.K28R068.datum083 hm1) ⟨13700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum084 (mem068 Elkies28.K28R068.datum084 hm2) ⟨13701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135917

namespace Row135918
local instance : Fact (Nat.Prime 147787) := ⟨Elkies28.K28R068.datum086.prime⟩
noncomputable def split : SplitData 147787 where
  t0 := Elkies28.K28R068.datum086.translatedRoot
  t1 := Elkies28.K28R068.datum087.translatedRoot
  t2 := Elkies28.K28R068.datum088.translatedRoot
  exponent := Elkies28.K28R068.datum086.exponent
  root0 := Elkies28.K28R068.datum086.root
  root1 := Elkies28.K28R068.datum087.root
  root2 := Elkies28.K28R068.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13703, by decide⟩ ⟨13704, by decide⟩ ⟨13705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135918) = [(13703, 2), (13704, 2), (13705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum086 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum087 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum088 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum086 (mem068 Elkies28.K28R068.datum086 hm0) ⟨13703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum087 (mem068 Elkies28.K28R068.datum087 hm1) ⟨13704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum088 (mem068 Elkies28.K28R068.datum088 hm2) ⟨13705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135918

namespace Row135919
local instance : Fact (Nat.Prime 147793) := ⟨Elkies28.K28R068.datum089.prime⟩
noncomputable def split : SplitData 147793 where
  t0 := Elkies28.K28R068.datum089.translatedRoot
  t1 := Elkies28.K28R068.datum090.translatedRoot
  t2 := Elkies28.K28R068.datum091.translatedRoot
  exponent := Elkies28.K28R068.datum089.exponent
  root0 := Elkies28.K28R068.datum089.root
  root1 := Elkies28.K28R068.datum090.root
  root2 := Elkies28.K28R068.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13706, by decide⟩ ⟨13707, by decide⟩ ⟨13708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135919) = [(13706, 2), (13707, 2), (13708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum089 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum090 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum091 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum089 (mem068 Elkies28.K28R068.datum089 hm0) ⟨13706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum090 (mem068 Elkies28.K28R068.datum090 hm1) ⟨13707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum091 (mem068 Elkies28.K28R068.datum091 hm2) ⟨13708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135919

namespace Row135920
local instance : Fact (Nat.Prime 147811) := ⟨Elkies28.K28R068.datum092.prime⟩
noncomputable def split : SplitData 147811 where
  t0 := Elkies28.K28R068.datum092.translatedRoot
  t1 := Elkies28.K28R068.datum093.translatedRoot
  t2 := Elkies28.K28R068.datum094.translatedRoot
  exponent := Elkies28.K28R068.datum092.exponent
  root0 := Elkies28.K28R068.datum092.root
  root1 := Elkies28.K28R068.datum093.root
  root2 := Elkies28.K28R068.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13709, by decide⟩ ⟨13710, by decide⟩ ⟨13711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135920) = [(13709, 2), (13710, 2), (13711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum092 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum093 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum094 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum092 (mem068 Elkies28.K28R068.datum092 hm0) ⟨13709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum093 (mem068 Elkies28.K28R068.datum093 hm1) ⟨13710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum094 (mem068 Elkies28.K28R068.datum094 hm2) ⟨13711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135920

namespace Row135921
local instance : Fact (Nat.Prime 147853) := ⟨Elkies28.K28R068.datum096.prime⟩
noncomputable def split : SplitData 147853 where
  t0 := Elkies28.K28R068.datum096.translatedRoot
  t1 := Elkies28.K28R068.datum097.translatedRoot
  t2 := Elkies28.K28R068.datum098.translatedRoot
  exponent := Elkies28.K28R068.datum096.exponent
  root0 := Elkies28.K28R068.datum096.root
  root1 := Elkies28.K28R068.datum097.root
  root2 := Elkies28.K28R068.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13713, by decide⟩ ⟨13714, by decide⟩ ⟨13715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135921) = [(13713, 2), (13714, 2), (13715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum096 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum097 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum098 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum096 (mem068 Elkies28.K28R068.datum096 hm0) ⟨13713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum097 (mem068 Elkies28.K28R068.datum097 hm1) ⟨13714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum098 (mem068 Elkies28.K28R068.datum098 hm2) ⟨13715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135921

namespace Row135922
local instance : Fact (Nat.Prime 147977) := ⟨Elkies28.K28R068.datum102.prime⟩
noncomputable def split : SplitData 147977 where
  t0 := Elkies28.K28R068.datum102.translatedRoot
  t1 := Elkies28.K28R068.datum103.translatedRoot
  t2 := Elkies28.K28R068.datum104.translatedRoot
  exponent := Elkies28.K28R068.datum102.exponent
  root0 := Elkies28.K28R068.datum102.root
  root1 := Elkies28.K28R068.datum103.root
  root2 := Elkies28.K28R068.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13719, by decide⟩ ⟨13720, by decide⟩ ⟨13721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135922) = [(13719, 2), (13720, 2), (13721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum102 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum103 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum104 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum102 (mem068 Elkies28.K28R068.datum102 hm0) ⟨13719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum103 (mem068 Elkies28.K28R068.datum103 hm1) ⟨13720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum104 (mem068 Elkies28.K28R068.datum104 hm2) ⟨13721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135922

namespace Row135923
local instance : Fact (Nat.Prime 148021) := ⟨Elkies28.K28R068.datum106.prime⟩
noncomputable def split : SplitData 148021 where
  t0 := Elkies28.K28R068.datum106.translatedRoot
  t1 := Elkies28.K28R068.datum107.translatedRoot
  t2 := Elkies28.K28R068.datum108.translatedRoot
  exponent := Elkies28.K28R068.datum106.exponent
  root0 := Elkies28.K28R068.datum106.root
  root1 := Elkies28.K28R068.datum107.root
  root2 := Elkies28.K28R068.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13723, by decide⟩ ⟨13724, by decide⟩ ⟨13725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135923) = [(13723, 2), (13724, 2), (13725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum106 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum107 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum108 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum106 (mem068 Elkies28.K28R068.datum106 hm0) ⟨13723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum107 (mem068 Elkies28.K28R068.datum107 hm1) ⟨13724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum108 (mem068 Elkies28.K28R068.datum108 hm2) ⟨13725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135923

namespace Row135924
local instance : Fact (Nat.Prime 148061) := ⟨Elkies28.K28R068.datum109.prime⟩
noncomputable def split : SplitData 148061 where
  t0 := Elkies28.K28R068.datum109.translatedRoot
  t1 := Elkies28.K28R068.datum110.translatedRoot
  t2 := Elkies28.K28R068.datum111.translatedRoot
  exponent := Elkies28.K28R068.datum109.exponent
  root0 := Elkies28.K28R068.datum109.root
  root1 := Elkies28.K28R068.datum110.root
  root2 := Elkies28.K28R068.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13726, by decide⟩ ⟨13727, by decide⟩ ⟨13728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135924) = [(13726, 2), (13727, 2), (13728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum109 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum110 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum111 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum109 (mem068 Elkies28.K28R068.datum109 hm0) ⟨13726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum110 (mem068 Elkies28.K28R068.datum110 hm1) ⟨13727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum111 (mem068 Elkies28.K28R068.datum111 hm2) ⟨13728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135924

namespace Row135925
local instance : Fact (Nat.Prime 148063) := ⟨Elkies28.K28R068.datum112.prime⟩
noncomputable def split : SplitData 148063 where
  t0 := Elkies28.K28R068.datum112.translatedRoot
  t1 := Elkies28.K28R068.datum113.translatedRoot
  t2 := Elkies28.K28R068.datum114.translatedRoot
  exponent := Elkies28.K28R068.datum112.exponent
  root0 := Elkies28.K28R068.datum112.root
  root1 := Elkies28.K28R068.datum113.root
  root2 := Elkies28.K28R068.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13729, by decide⟩ ⟨13730, by decide⟩ ⟨13731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135925) = [(13729, 2), (13730, 2), (13731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum112 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum113 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum114 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum112 (mem068 Elkies28.K28R068.datum112 hm0) ⟨13729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum113 (mem068 Elkies28.K28R068.datum113 hm1) ⟨13730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum114 (mem068 Elkies28.K28R068.datum114 hm2) ⟨13731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135925

namespace Row135926
local instance : Fact (Nat.Prime 148151) := ⟨Elkies28.K28R068.datum118.prime⟩
noncomputable def split : SplitData 148151 where
  t0 := Elkies28.K28R068.datum118.translatedRoot
  t1 := Elkies28.K28R068.datum119.translatedRoot
  t2 := Elkies28.K28R068.datum120.translatedRoot
  exponent := Elkies28.K28R068.datum118.exponent
  root0 := Elkies28.K28R068.datum118.root
  root1 := Elkies28.K28R068.datum119.root
  root2 := Elkies28.K28R068.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13735, by decide⟩ ⟨13736, by decide⟩ ⟨13737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135926) = [(13735, 2), (13736, 2), (13737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum118 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum119 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum120 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum118 (mem068 Elkies28.K28R068.datum118 hm0) ⟨13735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum119 (mem068 Elkies28.K28R068.datum119 hm1) ⟨13736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum120 (mem068 Elkies28.K28R068.datum120 hm2) ⟨13737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135926

namespace Row135927
local instance : Fact (Nat.Prime 148193) := ⟨Elkies28.K28R068.datum124.prime⟩
noncomputable def split : SplitData 148193 where
  t0 := Elkies28.K28R068.datum124.translatedRoot
  t1 := Elkies28.K28R068.datum125.translatedRoot
  t2 := Elkies28.K28R068.datum126.translatedRoot
  exponent := Elkies28.K28R068.datum124.exponent
  root0 := Elkies28.K28R068.datum124.root
  root1 := Elkies28.K28R068.datum125.root
  root2 := Elkies28.K28R068.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13741, by decide⟩ ⟨13742, by decide⟩ ⟨13743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135927) = [(13741, 2), (13742, 2), (13743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum124 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum125 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum126 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum124 (mem068 Elkies28.K28R068.datum124 hm0) ⟨13741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum125 (mem068 Elkies28.K28R068.datum125 hm1) ⟨13742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum126 (mem068 Elkies28.K28R068.datum126 hm2) ⟨13743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135927

namespace Row135928
local instance : Fact (Nat.Prime 148303) := ⟨Elkies28.K28R068.datum132.prime⟩
noncomputable def split : SplitData 148303 where
  t0 := Elkies28.K28R068.datum132.translatedRoot
  t1 := Elkies28.K28R068.datum133.translatedRoot
  t2 := Elkies28.K28R068.datum134.translatedRoot
  exponent := Elkies28.K28R068.datum132.exponent
  root0 := Elkies28.K28R068.datum132.root
  root1 := Elkies28.K28R068.datum133.root
  root2 := Elkies28.K28R068.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13749, by decide⟩ ⟨13750, by decide⟩ ⟨13751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135928) = [(13749, 2), (13750, 2), (13751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum132 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum133 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum134 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum132 (mem068 Elkies28.K28R068.datum132 hm0) ⟨13749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum133 (mem068 Elkies28.K28R068.datum133 hm1) ⟨13750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum134 (mem068 Elkies28.K28R068.datum134 hm2) ⟨13751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135928

namespace Row135929
local instance : Fact (Nat.Prime 148513) := ⟨Elkies28.K28R068.datum143.prime⟩
noncomputable def split : SplitData 148513 where
  t0 := Elkies28.K28R068.datum143.translatedRoot
  t1 := Elkies28.K28R068.datum144.translatedRoot
  t2 := Elkies28.K28R068.datum145.translatedRoot
  exponent := Elkies28.K28R068.datum143.exponent
  root0 := Elkies28.K28R068.datum143.root
  root1 := Elkies28.K28R068.datum144.root
  root2 := Elkies28.K28R068.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13760, by decide⟩ ⟨13761, by decide⟩ ⟨13762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135929) = [(13760, 2), (13761, 2), (13762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum143 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum144 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum145 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum143 (mem068 Elkies28.K28R068.datum143 hm0) ⟨13760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum144 (mem068 Elkies28.K28R068.datum144 hm1) ⟨13761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum145 (mem068 Elkies28.K28R068.datum145 hm2) ⟨13762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135929

namespace Row135930
local instance : Fact (Nat.Prime 148517) := ⟨Elkies28.K28R068.datum146.prime⟩
noncomputable def split : SplitData 148517 where
  t0 := Elkies28.K28R068.datum146.translatedRoot
  t1 := Elkies28.K28R068.datum147.translatedRoot
  t2 := Elkies28.K28R068.datum148.translatedRoot
  exponent := Elkies28.K28R068.datum146.exponent
  root0 := Elkies28.K28R068.datum146.root
  root1 := Elkies28.K28R068.datum147.root
  root2 := Elkies28.K28R068.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13763, by decide⟩ ⟨13764, by decide⟩ ⟨13765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135930) = [(13763, 2), (13764, 2), (13765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum146 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum147 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum148 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum146 (mem068 Elkies28.K28R068.datum146 hm0) ⟨13763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum147 (mem068 Elkies28.K28R068.datum147 hm1) ⟨13764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum148 (mem068 Elkies28.K28R068.datum148 hm2) ⟨13765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135930

namespace Row135931
local instance : Fact (Nat.Prime 148531) := ⟨Elkies28.K28R068.datum149.prime⟩
noncomputable def split : SplitData 148531 where
  t0 := Elkies28.K28R068.datum149.translatedRoot
  t1 := Elkies28.K28R068.datum150.translatedRoot
  t2 := Elkies28.K28R068.datum151.translatedRoot
  exponent := Elkies28.K28R068.datum149.exponent
  root0 := Elkies28.K28R068.datum149.root
  root1 := Elkies28.K28R068.datum150.root
  root2 := Elkies28.K28R068.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13766, by decide⟩ ⟨13767, by decide⟩ ⟨13768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135931) = [(13766, 2), (13767, 2), (13768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum149 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum150 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum151 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum149 (mem068 Elkies28.K28R068.datum149 hm0) ⟨13766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum150 (mem068 Elkies28.K28R068.datum150 hm1) ⟨13767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum151 (mem068 Elkies28.K28R068.datum151 hm2) ⟨13768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135931

namespace Row135932
local instance : Fact (Nat.Prime 148579) := ⟨Elkies28.K28R068.datum154.prime⟩
noncomputable def split : SplitData 148579 where
  t0 := Elkies28.K28R068.datum154.translatedRoot
  t1 := Elkies28.K28R068.datum155.translatedRoot
  t2 := Elkies28.K28R068.datum156.translatedRoot
  exponent := Elkies28.K28R068.datum154.exponent
  root0 := Elkies28.K28R068.datum154.root
  root1 := Elkies28.K28R068.datum155.root
  root2 := Elkies28.K28R068.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13771, by decide⟩ ⟨13772, by decide⟩ ⟨13773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135932) = [(13771, 2), (13772, 2), (13773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum154 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum155 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum156 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum154 (mem068 Elkies28.K28R068.datum154 hm0) ⟨13771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum155 (mem068 Elkies28.K28R068.datum155 hm1) ⟨13772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum156 (mem068 Elkies28.K28R068.datum156 hm2) ⟨13773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135932

namespace Row135933
local instance : Fact (Nat.Prime 148633) := ⟨Elkies28.K28R068.datum157.prime⟩
noncomputable def split : SplitData 148633 where
  t0 := Elkies28.K28R068.datum157.translatedRoot
  t1 := Elkies28.K28R068.datum158.translatedRoot
  t2 := Elkies28.K28R068.datum159.translatedRoot
  exponent := Elkies28.K28R068.datum157.exponent
  root0 := Elkies28.K28R068.datum157.root
  root1 := Elkies28.K28R068.datum158.root
  root2 := Elkies28.K28R068.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13774, by decide⟩ ⟨13775, by decide⟩ ⟨13776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135933) = [(13774, 2), (13775, 2), (13776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum157 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum158 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum159 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum157 (mem068 Elkies28.K28R068.datum157 hm0) ⟨13774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum158 (mem068 Elkies28.K28R068.datum158 hm1) ⟨13775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum159 (mem068 Elkies28.K28R068.datum159 hm2) ⟨13776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135933

namespace Row135934
local instance : Fact (Nat.Prime 148783) := ⟨Elkies28.K28R068.datum168.prime⟩
noncomputable def split : SplitData 148783 where
  t0 := Elkies28.K28R068.datum168.translatedRoot
  t1 := Elkies28.K28R068.datum169.translatedRoot
  t2 := Elkies28.K28R068.datum170.translatedRoot
  exponent := Elkies28.K28R068.datum168.exponent
  root0 := Elkies28.K28R068.datum168.root
  root1 := Elkies28.K28R068.datum169.root
  root2 := Elkies28.K28R068.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13785, by decide⟩ ⟨13786, by decide⟩ ⟨13787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135934) = [(13785, 2), (13786, 2), (13787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum168 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum169 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum170 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum168 (mem068 Elkies28.K28R068.datum168 hm0) ⟨13785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum169 (mem068 Elkies28.K28R068.datum169 hm1) ⟨13786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum170 (mem068 Elkies28.K28R068.datum170 hm2) ⟨13787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135934

namespace Row135935
local instance : Fact (Nat.Prime 148867) := ⟨Elkies28.K28R068.datum176.prime⟩
noncomputable def split : SplitData 148867 where
  t0 := Elkies28.K28R068.datum176.translatedRoot
  t1 := Elkies28.K28R068.datum177.translatedRoot
  t2 := Elkies28.K28R068.datum178.translatedRoot
  exponent := Elkies28.K28R068.datum176.exponent
  root0 := Elkies28.K28R068.datum176.root
  root1 := Elkies28.K28R068.datum177.root
  root2 := Elkies28.K28R068.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13793, by decide⟩ ⟨13794, by decide⟩ ⟨13795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135935) = [(13793, 2), (13794, 2), (13795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum176 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum177 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum178 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum176 (mem068 Elkies28.K28R068.datum176 hm0) ⟨13793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum177 (mem068 Elkies28.K28R068.datum177 hm1) ⟨13794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum178 (mem068 Elkies28.K28R068.datum178 hm2) ⟨13795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135935

namespace Row135936
local instance : Fact (Nat.Prime 148913) := ⟨Elkies28.K28R068.datum180.prime⟩
noncomputable def split : SplitData 148913 where
  t0 := Elkies28.K28R068.datum180.translatedRoot
  t1 := Elkies28.K28R068.datum181.translatedRoot
  t2 := Elkies28.K28R068.datum182.translatedRoot
  exponent := Elkies28.K28R068.datum180.exponent
  root0 := Elkies28.K28R068.datum180.root
  root1 := Elkies28.K28R068.datum181.root
  root2 := Elkies28.K28R068.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13797, by decide⟩ ⟨13798, by decide⟩ ⟨13799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135936) = [(13797, 2), (13798, 2), (13799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum180 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum181 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum182 ∈ Elkies28.K28C068.rawData := by simp [Elkies28.K28C068.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum180 (mem068 Elkies28.K28R068.datum180 hm0) ⟨13797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum181 (mem068 Elkies28.K28R068.datum181 hm1) ⟨13798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum182 (mem068 Elkies28.K28R068.datum182 hm2) ⟨13799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135936

namespace Row135937
local instance : Fact (Nat.Prime 148921) := ⟨Elkies28.K28R068.datum183.prime⟩
noncomputable def split : SplitData 148921 where
  t0 := Elkies28.K28R068.datum183.translatedRoot
  t1 := Elkies28.K28R068.datum184.translatedRoot
  t2 := Elkies28.K28R068.datum185.translatedRoot
  exponent := Elkies28.K28R068.datum183.exponent
  root0 := Elkies28.K28R068.datum183.root
  root1 := Elkies28.K28R068.datum184.root
  root2 := Elkies28.K28R068.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13800, by decide⟩ ⟨13801, by decide⟩ ⟨13802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135937) = [(13800, 2), (13801, 2), (13802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum183 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum184 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum185 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum183 (mem069 Elkies28.K28R068.datum183 hm0) ⟨13800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum184 (mem069 Elkies28.K28R068.datum184 hm1) ⟨13801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum185 (mem069 Elkies28.K28R068.datum185 hm2) ⟨13802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135937

namespace Row135938
local instance : Fact (Nat.Prime 149011) := ⟨Elkies28.K28R068.datum191.prime⟩
noncomputable def split : SplitData 149011 where
  t0 := Elkies28.K28R068.datum191.translatedRoot
  t1 := Elkies28.K28R068.datum192.translatedRoot
  t2 := Elkies28.K28R068.datum193.translatedRoot
  exponent := Elkies28.K28R068.datum191.exponent
  root0 := Elkies28.K28R068.datum191.root
  root1 := Elkies28.K28R068.datum192.root
  root2 := Elkies28.K28R068.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13808, by decide⟩ ⟨13809, by decide⟩ ⟨13810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135938) = [(13808, 2), (13809, 2), (13810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum191 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum192 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum193 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R068.datum191 (mem069 Elkies28.K28R068.datum191 hm0) ⟨13808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum192 (mem069 Elkies28.K28R068.datum192 hm1) ⟨13809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R068.datum193 (mem069 Elkies28.K28R068.datum193 hm2) ⟨13810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135938

namespace Row135939
local instance : Fact (Nat.Prime 149111) := ⟨Elkies28.K28R069.datum004.prime⟩
noncomputable def split : SplitData 149111 where
  t0 := Elkies28.K28R069.datum004.translatedRoot
  t1 := Elkies28.K28R069.datum005.translatedRoot
  t2 := Elkies28.K28R069.datum006.translatedRoot
  exponent := Elkies28.K28R069.datum004.exponent
  root0 := Elkies28.K28R069.datum004.root
  root1 := Elkies28.K28R069.datum005.root
  root2 := Elkies28.K28R069.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13821, by decide⟩ ⟨13822, by decide⟩ ⟨13823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135939) = [(13821, 2), (13822, 2), (13823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum004 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum005 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum006 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum004 (mem069 Elkies28.K28R069.datum004 hm0) ⟨13821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum005 (mem069 Elkies28.K28R069.datum005 hm1) ⟨13822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum006 (mem069 Elkies28.K28R069.datum006 hm2) ⟨13823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135939

namespace Row135940
local instance : Fact (Nat.Prime 149239) := ⟨Elkies28.K28R069.datum014.prime⟩
noncomputable def split : SplitData 149239 where
  t0 := Elkies28.K28R069.datum014.translatedRoot
  t1 := Elkies28.K28R069.datum015.translatedRoot
  t2 := Elkies28.K28R069.datum016.translatedRoot
  exponent := Elkies28.K28R069.datum014.exponent
  root0 := Elkies28.K28R069.datum014.root
  root1 := Elkies28.K28R069.datum015.root
  root2 := Elkies28.K28R069.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13831, by decide⟩ ⟨13832, by decide⟩ ⟨13833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135940) = [(13831, 2), (13832, 2), (13833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum014 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum015 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum016 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum014 (mem069 Elkies28.K28R069.datum014 hm0) ⟨13831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum015 (mem069 Elkies28.K28R069.datum015 hm1) ⟨13832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum016 (mem069 Elkies28.K28R069.datum016 hm2) ⟨13833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135940

namespace Row135941
local instance : Fact (Nat.Prime 149269) := ⟨Elkies28.K28R069.datum019.prime⟩
noncomputable def split : SplitData 149269 where
  t0 := Elkies28.K28R069.datum019.translatedRoot
  t1 := Elkies28.K28R069.datum020.translatedRoot
  t2 := Elkies28.K28R069.datum021.translatedRoot
  exponent := Elkies28.K28R069.datum019.exponent
  root0 := Elkies28.K28R069.datum019.root
  root1 := Elkies28.K28R069.datum020.root
  root2 := Elkies28.K28R069.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13836, by decide⟩ ⟨13837, by decide⟩ ⟨13838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135941) = [(13836, 2), (13837, 2), (13838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum019 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum020 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum021 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum019 (mem069 Elkies28.K28R069.datum019 hm0) ⟨13836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum020 (mem069 Elkies28.K28R069.datum020 hm1) ⟨13837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum021 (mem069 Elkies28.K28R069.datum021 hm2) ⟨13838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135941

namespace Row135942
local instance : Fact (Nat.Prime 149297) := ⟨Elkies28.K28R069.datum023.prime⟩
noncomputable def split : SplitData 149297 where
  t0 := Elkies28.K28R069.datum023.translatedRoot
  t1 := Elkies28.K28R069.datum024.translatedRoot
  t2 := Elkies28.K28R069.datum025.translatedRoot
  exponent := Elkies28.K28R069.datum023.exponent
  root0 := Elkies28.K28R069.datum023.root
  root1 := Elkies28.K28R069.datum024.root
  root2 := Elkies28.K28R069.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13840, by decide⟩ ⟨13841, by decide⟩ ⟨13842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135942) = [(13840, 2), (13841, 2), (13842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum023 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum024 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum025 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum023 (mem069 Elkies28.K28R069.datum023 hm0) ⟨13840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum024 (mem069 Elkies28.K28R069.datum024 hm1) ⟨13841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum025 (mem069 Elkies28.K28R069.datum025 hm2) ⟨13842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135942

namespace Row135943
local instance : Fact (Nat.Prime 149351) := ⟨Elkies28.K28R069.datum029.prime⟩
noncomputable def split : SplitData 149351 where
  t0 := Elkies28.K28R069.datum029.translatedRoot
  t1 := Elkies28.K28R069.datum030.translatedRoot
  t2 := Elkies28.K28R069.datum031.translatedRoot
  exponent := Elkies28.K28R069.datum029.exponent
  root0 := Elkies28.K28R069.datum029.root
  root1 := Elkies28.K28R069.datum030.root
  root2 := Elkies28.K28R069.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13846, by decide⟩ ⟨13847, by decide⟩ ⟨13848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135943) = [(13846, 2), (13847, 2), (13848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum029 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum030 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum031 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum029 (mem069 Elkies28.K28R069.datum029 hm0) ⟨13846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum030 (mem069 Elkies28.K28R069.datum030 hm1) ⟨13847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum031 (mem069 Elkies28.K28R069.datum031 hm2) ⟨13848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135943

namespace Row135944
local instance : Fact (Nat.Prime 149459) := ⟨Elkies28.K28R069.datum038.prime⟩
noncomputable def split : SplitData 149459 where
  t0 := Elkies28.K28R069.datum038.translatedRoot
  t1 := Elkies28.K28R069.datum039.translatedRoot
  t2 := Elkies28.K28R069.datum040.translatedRoot
  exponent := Elkies28.K28R069.datum038.exponent
  root0 := Elkies28.K28R069.datum038.root
  root1 := Elkies28.K28R069.datum039.root
  root2 := Elkies28.K28R069.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13855, by decide⟩ ⟨13856, by decide⟩ ⟨13857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135944) = [(13855, 2), (13856, 2), (13857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum038 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum039 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum040 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum038 (mem069 Elkies28.K28R069.datum038 hm0) ⟨13855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum039 (mem069 Elkies28.K28R069.datum039 hm1) ⟨13856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum040 (mem069 Elkies28.K28R069.datum040 hm2) ⟨13857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135944

namespace Row135945
local instance : Fact (Nat.Prime 149491) := ⟨Elkies28.K28R069.datum042.prime⟩
noncomputable def split : SplitData 149491 where
  t0 := Elkies28.K28R069.datum042.translatedRoot
  t1 := Elkies28.K28R069.datum043.translatedRoot
  t2 := Elkies28.K28R069.datum044.translatedRoot
  exponent := Elkies28.K28R069.datum042.exponent
  root0 := Elkies28.K28R069.datum042.root
  root1 := Elkies28.K28R069.datum043.root
  root2 := Elkies28.K28R069.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13859, by decide⟩ ⟨13860, by decide⟩ ⟨13861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135945) = [(13859, 2), (13860, 2), (13861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum042 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum043 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum044 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum042 (mem069 Elkies28.K28R069.datum042 hm0) ⟨13859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum043 (mem069 Elkies28.K28R069.datum043 hm1) ⟨13860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum044 (mem069 Elkies28.K28R069.datum044 hm2) ⟨13861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135945

namespace Row135946
local instance : Fact (Nat.Prime 149627) := ⟨Elkies28.K28R069.datum054.prime⟩
noncomputable def split : SplitData 149627 where
  t0 := Elkies28.K28R069.datum054.translatedRoot
  t1 := Elkies28.K28R069.datum055.translatedRoot
  t2 := Elkies28.K28R069.datum056.translatedRoot
  exponent := Elkies28.K28R069.datum054.exponent
  root0 := Elkies28.K28R069.datum054.root
  root1 := Elkies28.K28R069.datum055.root
  root2 := Elkies28.K28R069.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13871, by decide⟩ ⟨13872, by decide⟩ ⟨13873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135946) = [(13871, 2), (13872, 2), (13873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum054 (mem069 Elkies28.K28R069.datum054 hm0) ⟨13871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum055 (mem069 Elkies28.K28R069.datum055 hm1) ⟨13872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum056 (mem069 Elkies28.K28R069.datum056 hm2) ⟨13873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135946

namespace Row135947
local instance : Fact (Nat.Prime 149731) := ⟨Elkies28.K28R069.datum061.prime⟩
noncomputable def split : SplitData 149731 where
  t0 := Elkies28.K28R069.datum061.translatedRoot
  t1 := Elkies28.K28R069.datum062.translatedRoot
  t2 := Elkies28.K28R069.datum063.translatedRoot
  exponent := Elkies28.K28R069.datum061.exponent
  root0 := Elkies28.K28R069.datum061.root
  root1 := Elkies28.K28R069.datum062.root
  root2 := Elkies28.K28R069.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13878, by decide⟩ ⟨13879, by decide⟩ ⟨13880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135947) = [(13878, 2), (13879, 2), (13880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum061 (mem069 Elkies28.K28R069.datum061 hm0) ⟨13878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum062 (mem069 Elkies28.K28R069.datum062 hm1) ⟨13879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum063 (mem069 Elkies28.K28R069.datum063 hm2) ⟨13880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135947

def part000 : List (Fin 149155) := [rowFin 135848, rowFin 135849, rowFin 135850, rowFin 135851, rowFin 135852, rowFin 135853, rowFin 135854, rowFin 135855, rowFin 135856, rowFin 135857]

def part001 : List (Fin 149155) := [rowFin 135858, rowFin 135859, rowFin 135860, rowFin 135861, rowFin 135862, rowFin 135863, rowFin 135864, rowFin 135865, rowFin 135866, rowFin 135867]

def part002 : List (Fin 149155) := [rowFin 135868, rowFin 135869, rowFin 135870, rowFin 135871, rowFin 135872, rowFin 135873, rowFin 135874, rowFin 135875, rowFin 135876, rowFin 135877]

def part003 : List (Fin 149155) := [rowFin 135878, rowFin 135879, rowFin 135880, rowFin 135881, rowFin 135882, rowFin 135883, rowFin 135884, rowFin 135885, rowFin 135886, rowFin 135887]

def part004 : List (Fin 149155) := [rowFin 135888, rowFin 135889, rowFin 135890, rowFin 135891, rowFin 135892, rowFin 135893, rowFin 135894, rowFin 135895, rowFin 135896, rowFin 135897]

def part005 : List (Fin 149155) := [rowFin 135898, rowFin 135899, rowFin 135900, rowFin 135901, rowFin 135902, rowFin 135903, rowFin 135904, rowFin 135905, rowFin 135906, rowFin 135907]

def part006 : List (Fin 149155) := [rowFin 135908, rowFin 135909, rowFin 135910, rowFin 135911, rowFin 135912, rowFin 135913, rowFin 135914, rowFin 135915, rowFin 135916, rowFin 135917]

def part007 : List (Fin 149155) := [rowFin 135918, rowFin 135919, rowFin 135920, rowFin 135921, rowFin 135922, rowFin 135923, rowFin 135924, rowFin 135925, rowFin 135926, rowFin 135927]

def part008 : List (Fin 149155) := [rowFin 135928, rowFin 135929, rowFin 135930, rowFin 135931, rowFin 135932, rowFin 135933, rowFin 135934, rowFin 135935, rowFin 135936, rowFin 135937]

def part009 : List (Fin 149155) := [rowFin 135938, rowFin 135939, rowFin 135940, rowFin 135941, rowFin 135942, rowFin 135943, rowFin 135944, rowFin 135945, rowFin 135946, rowFin 135947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135848.done (And.intro Row135849.done (And.intro Row135850.done (And.intro Row135851.done (And.intro Row135852.done (And.intro Row135853.done (And.intro Row135854.done (And.intro Row135855.done (And.intro Row135856.done (Row135857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135858.done (And.intro Row135859.done (And.intro Row135860.done (And.intro Row135861.done (And.intro Row135862.done (And.intro Row135863.done (And.intro Row135864.done (And.intro Row135865.done (And.intro Row135866.done (Row135867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135868.done (And.intro Row135869.done (And.intro Row135870.done (And.intro Row135871.done (And.intro Row135872.done (And.intro Row135873.done (And.intro Row135874.done (And.intro Row135875.done (And.intro Row135876.done (Row135877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135878.done (And.intro Row135879.done (And.intro Row135880.done (And.intro Row135881.done (And.intro Row135882.done (And.intro Row135883.done (And.intro Row135884.done (And.intro Row135885.done (And.intro Row135886.done (Row135887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135888.done (And.intro Row135889.done (And.intro Row135890.done (And.intro Row135891.done (And.intro Row135892.done (And.intro Row135893.done (And.intro Row135894.done (And.intro Row135895.done (And.intro Row135896.done (Row135897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135898.done (And.intro Row135899.done (And.intro Row135900.done (And.intro Row135901.done (And.intro Row135902.done (And.intro Row135903.done (And.intro Row135904.done (And.intro Row135905.done (And.intro Row135906.done (Row135907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135908.done (And.intro Row135909.done (And.intro Row135910.done (And.intro Row135911.done (And.intro Row135912.done (And.intro Row135913.done (And.intro Row135914.done (And.intro Row135915.done (And.intro Row135916.done (Row135917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135918.done (And.intro Row135919.done (And.intro Row135920.done (And.intro Row135921.done (And.intro Row135922.done (And.intro Row135923.done (And.intro Row135924.done (And.intro Row135925.done (And.intro Row135926.done (Row135927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135928.done (And.intro Row135929.done (And.intro Row135930.done (And.intro Row135931.done (And.intro Row135932.done (And.intro Row135933.done (And.intro Row135934.done (And.intro Row135935.done (And.intro Row135936.done (Row135937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135938.done (And.intro Row135939.done (And.intro Row135940.done (And.intro Row135941.done (And.intro Row135942.done (And.intro Row135943.done (And.intro Row135944.done (And.intro Row135945.done (And.intro Row135946.done (Row135947.done)))))))))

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
end Elkies28.ScalarShards.G023
