import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q064
import roots.K28Q065

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G073
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem215 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C215.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N026.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

private lemma mem216 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C216.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem217 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C217.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem218 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C218.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row140848
local instance : Fact (Nat.Prime 522167) := ⟨Elkies28.K28Q064.datum074.prime⟩
noncomputable def split : SplitData 522167 where
  t0 := Elkies28.K28Q064.datum074.translatedRoot
  t1 := Elkies28.K28Q064.datum075.translatedRoot
  t2 := Elkies28.K28Q064.datum076.translatedRoot
  exponent := Elkies28.K28Q064.datum074.exponent
  root0 := Elkies28.K28Q064.datum074.root
  root1 := Elkies28.K28Q064.datum075.root
  root2 := Elkies28.K28Q064.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43091, by decide⟩ ⟨43092, by decide⟩ ⟨43093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140848) = [(43091, 2), (43092, 2), (43093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum074 (mem215 Elkies28.K28Q064.datum074 hm0) ⟨43091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum075 (mem215 Elkies28.K28Q064.datum075 hm1) ⟨43092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum076 (mem215 Elkies28.K28Q064.datum076 hm2) ⟨43093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140848

namespace Row140849
local instance : Fact (Nat.Prime 522199) := ⟨Elkies28.K28Q064.datum078.prime⟩
noncomputable def split : SplitData 522199 where
  t0 := Elkies28.K28Q064.datum078.translatedRoot
  t1 := Elkies28.K28Q064.datum079.translatedRoot
  t2 := Elkies28.K28Q064.datum080.translatedRoot
  exponent := Elkies28.K28Q064.datum078.exponent
  root0 := Elkies28.K28Q064.datum078.root
  root1 := Elkies28.K28Q064.datum079.root
  root2 := Elkies28.K28Q064.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43095, by decide⟩ ⟨43096, by decide⟩ ⟨43097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140849) = [(43095, 2), (43096, 2), (43097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum078 (mem215 Elkies28.K28Q064.datum078 hm0) ⟨43095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum079 (mem215 Elkies28.K28Q064.datum079 hm1) ⟨43096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum080 (mem215 Elkies28.K28Q064.datum080 hm2) ⟨43097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140849

namespace Row140850
local instance : Fact (Nat.Prime 522233) := ⟨Elkies28.K28Q064.datum083.prime⟩
noncomputable def split : SplitData 522233 where
  t0 := Elkies28.K28Q064.datum083.translatedRoot
  t1 := Elkies28.K28Q064.datum084.translatedRoot
  t2 := Elkies28.K28Q064.datum085.translatedRoot
  exponent := Elkies28.K28Q064.datum083.exponent
  root0 := Elkies28.K28Q064.datum083.root
  root1 := Elkies28.K28Q064.datum084.root
  root2 := Elkies28.K28Q064.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43100, by decide⟩ ⟨43101, by decide⟩ ⟨43102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140850) = [(43100, 2), (43101, 2), (43102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum083 (mem215 Elkies28.K28Q064.datum083 hm0) ⟨43100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum084 (mem215 Elkies28.K28Q064.datum084 hm1) ⟨43101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum085 (mem215 Elkies28.K28Q064.datum085 hm2) ⟨43102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140850

namespace Row140851
local instance : Fact (Nat.Prime 522289) := ⟨Elkies28.K28Q064.datum089.prime⟩
noncomputable def split : SplitData 522289 where
  t0 := Elkies28.K28Q064.datum089.translatedRoot
  t1 := Elkies28.K28Q064.datum090.translatedRoot
  t2 := Elkies28.K28Q064.datum091.translatedRoot
  exponent := Elkies28.K28Q064.datum089.exponent
  root0 := Elkies28.K28Q064.datum089.root
  root1 := Elkies28.K28Q064.datum090.root
  root2 := Elkies28.K28Q064.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43106, by decide⟩ ⟨43107, by decide⟩ ⟨43108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140851) = [(43106, 2), (43107, 2), (43108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum089 (mem215 Elkies28.K28Q064.datum089 hm0) ⟨43106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum090 (mem215 Elkies28.K28Q064.datum090 hm1) ⟨43107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum091 (mem215 Elkies28.K28Q064.datum091 hm2) ⟨43108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140851

namespace Row140852
local instance : Fact (Nat.Prime 522371) := ⟨Elkies28.K28Q064.datum094.prime⟩
noncomputable def split : SplitData 522371 where
  t0 := Elkies28.K28Q064.datum094.translatedRoot
  t1 := Elkies28.K28Q064.datum095.translatedRoot
  t2 := Elkies28.K28Q064.datum096.translatedRoot
  exponent := Elkies28.K28Q064.datum094.exponent
  root0 := Elkies28.K28Q064.datum094.root
  root1 := Elkies28.K28Q064.datum095.root
  root2 := Elkies28.K28Q064.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43111, by decide⟩ ⟨43112, by decide⟩ ⟨43113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140852) = [(43111, 2), (43112, 2), (43113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum094 (mem215 Elkies28.K28Q064.datum094 hm0) ⟨43111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum095 (mem215 Elkies28.K28Q064.datum095 hm1) ⟨43112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum096 (mem215 Elkies28.K28Q064.datum096 hm2) ⟨43113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140852

namespace Row140853
local instance : Fact (Nat.Prime 522409) := ⟨Elkies28.K28Q064.datum099.prime⟩
noncomputable def split : SplitData 522409 where
  t0 := Elkies28.K28Q064.datum099.translatedRoot
  t1 := Elkies28.K28Q064.datum100.translatedRoot
  t2 := Elkies28.K28Q064.datum101.translatedRoot
  exponent := Elkies28.K28Q064.datum099.exponent
  root0 := Elkies28.K28Q064.datum099.root
  root1 := Elkies28.K28Q064.datum100.root
  root2 := Elkies28.K28Q064.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43116, by decide⟩ ⟨43117, by decide⟩ ⟨43118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140853) = [(43116, 2), (43117, 2), (43118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum099 (mem215 Elkies28.K28Q064.datum099 hm0) ⟨43116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum100 (mem215 Elkies28.K28Q064.datum100 hm1) ⟨43117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum101 (mem215 Elkies28.K28Q064.datum101 hm2) ⟨43118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140853

namespace Row140854
local instance : Fact (Nat.Prime 522413) := ⟨Elkies28.K28Q064.datum102.prime⟩
noncomputable def split : SplitData 522413 where
  t0 := Elkies28.K28Q064.datum102.translatedRoot
  t1 := Elkies28.K28Q064.datum103.translatedRoot
  t2 := Elkies28.K28Q064.datum104.translatedRoot
  exponent := Elkies28.K28Q064.datum102.exponent
  root0 := Elkies28.K28Q064.datum102.root
  root1 := Elkies28.K28Q064.datum103.root
  root2 := Elkies28.K28Q064.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43119, by decide⟩ ⟨43120, by decide⟩ ⟨43121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140854) = [(43119, 2), (43120, 2), (43121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum102 (mem215 Elkies28.K28Q064.datum102 hm0) ⟨43119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum103 (mem215 Elkies28.K28Q064.datum103 hm1) ⟨43120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum104 (mem215 Elkies28.K28Q064.datum104 hm2) ⟨43121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140854

namespace Row140855
local instance : Fact (Nat.Prime 522541) := ⟨Elkies28.K28Q064.datum106.prime⟩
noncomputable def split : SplitData 522541 where
  t0 := Elkies28.K28Q064.datum106.translatedRoot
  t1 := Elkies28.K28Q064.datum107.translatedRoot
  t2 := Elkies28.K28Q064.datum108.translatedRoot
  exponent := Elkies28.K28Q064.datum106.exponent
  root0 := Elkies28.K28Q064.datum106.root
  root1 := Elkies28.K28Q064.datum107.root
  root2 := Elkies28.K28Q064.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43123, by decide⟩ ⟨43124, by decide⟩ ⟨43125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140855) = [(43123, 2), (43124, 2), (43125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum106 (mem215 Elkies28.K28Q064.datum106 hm0) ⟨43123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum107 (mem215 Elkies28.K28Q064.datum107 hm1) ⟨43124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum108 (mem215 Elkies28.K28Q064.datum108 hm2) ⟨43125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140855

namespace Row140856
local instance : Fact (Nat.Prime 522623) := ⟨Elkies28.K28Q064.datum110.prime⟩
noncomputable def split : SplitData 522623 where
  t0 := Elkies28.K28Q064.datum110.translatedRoot
  t1 := Elkies28.K28Q064.datum111.translatedRoot
  t2 := Elkies28.K28Q064.datum112.translatedRoot
  exponent := Elkies28.K28Q064.datum110.exponent
  root0 := Elkies28.K28Q064.datum110.root
  root1 := Elkies28.K28Q064.datum111.root
  root2 := Elkies28.K28Q064.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43127, by decide⟩ ⟨43128, by decide⟩ ⟨43129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140856) = [(43127, 2), (43128, 2), (43129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum110 (mem215 Elkies28.K28Q064.datum110 hm0) ⟨43127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum111 (mem215 Elkies28.K28Q064.datum111 hm1) ⟨43128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum112 (mem215 Elkies28.K28Q064.datum112 hm2) ⟨43129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140856

namespace Row140857
local instance : Fact (Nat.Prime 522659) := ⟨Elkies28.K28Q064.datum114.prime⟩
noncomputable def split : SplitData 522659 where
  t0 := Elkies28.K28Q064.datum114.translatedRoot
  t1 := Elkies28.K28Q064.datum115.translatedRoot
  t2 := Elkies28.K28Q064.datum116.translatedRoot
  exponent := Elkies28.K28Q064.datum114.exponent
  root0 := Elkies28.K28Q064.datum114.root
  root1 := Elkies28.K28Q064.datum115.root
  root2 := Elkies28.K28Q064.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43131, by decide⟩ ⟨43132, by decide⟩ ⟨43133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140857) = [(43131, 2), (43132, 2), (43133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum114 (mem215 Elkies28.K28Q064.datum114 hm0) ⟨43131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum115 (mem215 Elkies28.K28Q064.datum115 hm1) ⟨43132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum116 (mem215 Elkies28.K28Q064.datum116 hm2) ⟨43133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140857

namespace Row140858
local instance : Fact (Nat.Prime 522707) := ⟨Elkies28.K28Q064.datum119.prime⟩
noncomputable def split : SplitData 522707 where
  t0 := Elkies28.K28Q064.datum119.translatedRoot
  t1 := Elkies28.K28Q064.datum120.translatedRoot
  t2 := Elkies28.K28Q064.datum121.translatedRoot
  exponent := Elkies28.K28Q064.datum119.exponent
  root0 := Elkies28.K28Q064.datum119.root
  root1 := Elkies28.K28Q064.datum120.root
  root2 := Elkies28.K28Q064.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43136, by decide⟩ ⟨43137, by decide⟩ ⟨43138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140858) = [(43136, 2), (43137, 2), (43138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum119 (mem215 Elkies28.K28Q064.datum119 hm0) ⟨43136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum120 (mem215 Elkies28.K28Q064.datum120 hm1) ⟨43137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum121 (mem215 Elkies28.K28Q064.datum121 hm2) ⟨43138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140858

namespace Row140859
local instance : Fact (Nat.Prime 522787) := ⟨Elkies28.K28Q064.datum126.prime⟩
noncomputable def split : SplitData 522787 where
  t0 := Elkies28.K28Q064.datum126.translatedRoot
  t1 := Elkies28.K28Q064.datum127.translatedRoot
  t2 := Elkies28.K28Q064.datum128.translatedRoot
  exponent := Elkies28.K28Q064.datum126.exponent
  root0 := Elkies28.K28Q064.datum126.root
  root1 := Elkies28.K28Q064.datum127.root
  root2 := Elkies28.K28Q064.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43143, by decide⟩ ⟨43144, by decide⟩ ⟨43145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140859) = [(43143, 2), (43144, 2), (43145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum126 (mem215 Elkies28.K28Q064.datum126 hm0) ⟨43143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum127 (mem215 Elkies28.K28Q064.datum127 hm1) ⟨43144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum128 (mem215 Elkies28.K28Q064.datum128 hm2) ⟨43145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140859

namespace Row140860
local instance : Fact (Nat.Prime 522827) := ⟨Elkies28.K28Q064.datum129.prime⟩
noncomputable def split : SplitData 522827 where
  t0 := Elkies28.K28Q064.datum129.translatedRoot
  t1 := Elkies28.K28Q064.datum130.translatedRoot
  t2 := Elkies28.K28Q064.datum131.translatedRoot
  exponent := Elkies28.K28Q064.datum129.exponent
  root0 := Elkies28.K28Q064.datum129.root
  root1 := Elkies28.K28Q064.datum130.root
  root2 := Elkies28.K28Q064.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43146, by decide⟩ ⟨43147, by decide⟩ ⟨43148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140860) = [(43146, 2), (43147, 2), (43148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum129 (mem215 Elkies28.K28Q064.datum129 hm0) ⟨43146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum130 (mem215 Elkies28.K28Q064.datum130 hm1) ⟨43147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum131 (mem215 Elkies28.K28Q064.datum131 hm2) ⟨43148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140860

namespace Row140861
local instance : Fact (Nat.Prime 522857) := ⟨Elkies28.K28Q064.datum134.prime⟩
noncomputable def split : SplitData 522857 where
  t0 := Elkies28.K28Q064.datum134.translatedRoot
  t1 := Elkies28.K28Q064.datum135.translatedRoot
  t2 := Elkies28.K28Q064.datum136.translatedRoot
  exponent := Elkies28.K28Q064.datum134.exponent
  root0 := Elkies28.K28Q064.datum134.root
  root1 := Elkies28.K28Q064.datum135.root
  root2 := Elkies28.K28Q064.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43151, by decide⟩ ⟨43152, by decide⟩ ⟨43153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140861) = [(43151, 2), (43152, 2), (43153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum134 (mem215 Elkies28.K28Q064.datum134 hm0) ⟨43151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum135 (mem215 Elkies28.K28Q064.datum135 hm1) ⟨43152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum136 (mem215 Elkies28.K28Q064.datum136 hm2) ⟨43153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140861

namespace Row140862
local instance : Fact (Nat.Prime 522871) := ⟨Elkies28.K28Q064.datum137.prime⟩
noncomputable def split : SplitData 522871 where
  t0 := Elkies28.K28Q064.datum137.translatedRoot
  t1 := Elkies28.K28Q064.datum138.translatedRoot
  t2 := Elkies28.K28Q064.datum139.translatedRoot
  exponent := Elkies28.K28Q064.datum137.exponent
  root0 := Elkies28.K28Q064.datum137.root
  root1 := Elkies28.K28Q064.datum138.root
  root2 := Elkies28.K28Q064.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43154, by decide⟩ ⟨43155, by decide⟩ ⟨43156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140862) = [(43154, 2), (43155, 2), (43156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum137 (mem215 Elkies28.K28Q064.datum137 hm0) ⟨43154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum138 (mem215 Elkies28.K28Q064.datum138 hm1) ⟨43155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum139 (mem215 Elkies28.K28Q064.datum139 hm2) ⟨43156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140862

namespace Row140863
local instance : Fact (Nat.Prime 522919) := ⟨Elkies28.K28Q064.datum142.prime⟩
noncomputable def split : SplitData 522919 where
  t0 := Elkies28.K28Q064.datum142.translatedRoot
  t1 := Elkies28.K28Q064.datum143.translatedRoot
  t2 := Elkies28.K28Q064.datum144.translatedRoot
  exponent := Elkies28.K28Q064.datum142.exponent
  root0 := Elkies28.K28Q064.datum142.root
  root1 := Elkies28.K28Q064.datum143.root
  root2 := Elkies28.K28Q064.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43159, by decide⟩ ⟨43160, by decide⟩ ⟨43161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140863) = [(43159, 2), (43160, 2), (43161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum142 (mem215 Elkies28.K28Q064.datum142 hm0) ⟨43159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum143 (mem215 Elkies28.K28Q064.datum143 hm1) ⟨43160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum144 (mem215 Elkies28.K28Q064.datum144 hm2) ⟨43161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140863

namespace Row140864
local instance : Fact (Nat.Prime 523007) := ⟨Elkies28.K28Q064.datum148.prime⟩
noncomputable def split : SplitData 523007 where
  t0 := Elkies28.K28Q064.datum148.translatedRoot
  t1 := Elkies28.K28Q064.datum149.translatedRoot
  t2 := Elkies28.K28Q064.datum150.translatedRoot
  exponent := Elkies28.K28Q064.datum148.exponent
  root0 := Elkies28.K28Q064.datum148.root
  root1 := Elkies28.K28Q064.datum149.root
  root2 := Elkies28.K28Q064.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43165, by decide⟩ ⟨43166, by decide⟩ ⟨43167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140864) = [(43165, 2), (43166, 2), (43167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum148 (mem215 Elkies28.K28Q064.datum148 hm0) ⟨43165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum149 (mem215 Elkies28.K28Q064.datum149 hm1) ⟨43166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum150 (mem215 Elkies28.K28Q064.datum150 hm2) ⟨43167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140864

namespace Row140865
local instance : Fact (Nat.Prime 523097) := ⟨Elkies28.K28Q064.datum153.prime⟩
noncomputable def split : SplitData 523097 where
  t0 := Elkies28.K28Q064.datum153.translatedRoot
  t1 := Elkies28.K28Q064.datum154.translatedRoot
  t2 := Elkies28.K28Q064.datum155.translatedRoot
  exponent := Elkies28.K28Q064.datum153.exponent
  root0 := Elkies28.K28Q064.datum153.root
  root1 := Elkies28.K28Q064.datum154.root
  root2 := Elkies28.K28Q064.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43170, by decide⟩ ⟨43171, by decide⟩ ⟨43172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140865) = [(43170, 2), (43171, 2), (43172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum153 (mem215 Elkies28.K28Q064.datum153 hm0) ⟨43170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum154 (mem215 Elkies28.K28Q064.datum154 hm1) ⟨43171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum155 (mem215 Elkies28.K28Q064.datum155 hm2) ⟨43172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140865

namespace Row140866
local instance : Fact (Nat.Prime 523297) := ⟨Elkies28.K28Q064.datum162.prime⟩
noncomputable def split : SplitData 523297 where
  t0 := Elkies28.K28Q064.datum162.translatedRoot
  t1 := Elkies28.K28Q064.datum163.translatedRoot
  t2 := Elkies28.K28Q064.datum164.translatedRoot
  exponent := Elkies28.K28Q064.datum162.exponent
  root0 := Elkies28.K28Q064.datum162.root
  root1 := Elkies28.K28Q064.datum163.root
  root2 := Elkies28.K28Q064.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43179, by decide⟩ ⟨43180, by decide⟩ ⟨43181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140866) = [(43179, 2), (43180, 2), (43181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum162 (mem215 Elkies28.K28Q064.datum162 hm0) ⟨43179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum163 (mem215 Elkies28.K28Q064.datum163 hm1) ⟨43180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum164 (mem215 Elkies28.K28Q064.datum164 hm2) ⟨43181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140866

namespace Row140867
local instance : Fact (Nat.Prime 523349) := ⟨Elkies28.K28Q064.datum165.prime⟩
noncomputable def split : SplitData 523349 where
  t0 := Elkies28.K28Q064.datum165.translatedRoot
  t1 := Elkies28.K28Q064.datum166.translatedRoot
  t2 := Elkies28.K28Q064.datum167.translatedRoot
  exponent := Elkies28.K28Q064.datum165.exponent
  root0 := Elkies28.K28Q064.datum165.root
  root1 := Elkies28.K28Q064.datum166.root
  root2 := Elkies28.K28Q064.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43182, by decide⟩ ⟨43183, by decide⟩ ⟨43184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140867) = [(43182, 2), (43183, 2), (43184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum165 (mem215 Elkies28.K28Q064.datum165 hm0) ⟨43182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum166 (mem215 Elkies28.K28Q064.datum166 hm1) ⟨43183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum167 (mem215 Elkies28.K28Q064.datum167 hm2) ⟨43184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140867

namespace Row140868
local instance : Fact (Nat.Prime 523543) := ⟨Elkies28.K28Q064.datum179.prime⟩
noncomputable def split : SplitData 523543 where
  t0 := Elkies28.K28Q064.datum179.translatedRoot
  t1 := Elkies28.K28Q064.datum180.translatedRoot
  t2 := Elkies28.K28Q064.datum181.translatedRoot
  exponent := Elkies28.K28Q064.datum179.exponent
  root0 := Elkies28.K28Q064.datum179.root
  root1 := Elkies28.K28Q064.datum180.root
  root2 := Elkies28.K28Q064.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43196, by decide⟩ ⟨43197, by decide⟩ ⟨43198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140868) = [(43196, 2), (43197, 2), (43198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ Elkies28.K28C215.rawData := by simp [Elkies28.K28C215.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum179 (mem215 Elkies28.K28Q064.datum179 hm0) ⟨43196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum180 (mem215 Elkies28.K28Q064.datum180 hm1) ⟨43197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum181 (mem215 Elkies28.K28Q064.datum181 hm2) ⟨43198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140868

namespace Row140869
local instance : Fact (Nat.Prime 523603) := ⟨Elkies28.K28Q064.datum186.prime⟩
noncomputable def split : SplitData 523603 where
  t0 := Elkies28.K28Q064.datum186.translatedRoot
  t1 := Elkies28.K28Q064.datum187.translatedRoot
  t2 := Elkies28.K28Q064.datum188.translatedRoot
  exponent := Elkies28.K28Q064.datum186.exponent
  root0 := Elkies28.K28Q064.datum186.root
  root1 := Elkies28.K28Q064.datum187.root
  root2 := Elkies28.K28Q064.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43203, by decide⟩ ⟨43204, by decide⟩ ⟨43205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140869) = [(43203, 2), (43204, 2), (43205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum186 (mem216 Elkies28.K28Q064.datum186 hm0) ⟨43203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum187 (mem216 Elkies28.K28Q064.datum187 hm1) ⟨43204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum188 (mem216 Elkies28.K28Q064.datum188 hm2) ⟨43205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140869

namespace Row140870
local instance : Fact (Nat.Prime 523631) := ⟨Elkies28.K28Q064.datum189.prime⟩
noncomputable def split : SplitData 523631 where
  t0 := Elkies28.K28Q064.datum189.translatedRoot
  t1 := Elkies28.K28Q064.datum190.translatedRoot
  t2 := Elkies28.K28Q064.datum191.translatedRoot
  exponent := Elkies28.K28Q064.datum189.exponent
  root0 := Elkies28.K28Q064.datum189.root
  root1 := Elkies28.K28Q064.datum190.root
  root2 := Elkies28.K28Q064.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43206, by decide⟩ ⟨43207, by decide⟩ ⟨43208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140870) = [(43206, 2), (43207, 2), (43208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum189 (mem216 Elkies28.K28Q064.datum189 hm0) ⟨43206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum190 (mem216 Elkies28.K28Q064.datum190 hm1) ⟨43207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum191 (mem216 Elkies28.K28Q064.datum191 hm2) ⟨43208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140870

namespace Row140871
local instance : Fact (Nat.Prime 523667) := ⟨Elkies28.K28Q064.datum194.prime⟩
noncomputable def split : SplitData 523667 where
  t0 := Elkies28.K28Q064.datum194.translatedRoot
  t1 := Elkies28.K28Q064.datum195.translatedRoot
  t2 := Elkies28.K28Q064.datum196.translatedRoot
  exponent := Elkies28.K28Q064.datum194.exponent
  root0 := Elkies28.K28Q064.datum194.root
  root1 := Elkies28.K28Q064.datum195.root
  root2 := Elkies28.K28Q064.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43211, by decide⟩ ⟨43212, by decide⟩ ⟨43213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140871) = [(43211, 2), (43212, 2), (43213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum194 (mem216 Elkies28.K28Q064.datum194 hm0) ⟨43211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum195 (mem216 Elkies28.K28Q064.datum195 hm1) ⟨43212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum196 (mem216 Elkies28.K28Q064.datum196 hm2) ⟨43213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140871

namespace Row140872
local instance : Fact (Nat.Prime 523673) := ⟨Elkies28.K28Q064.datum198.prime⟩
noncomputable def split : SplitData 523673 where
  t0 := Elkies28.K28Q064.datum198.translatedRoot
  t1 := Elkies28.K28Q064.datum199.translatedRoot
  t2 := Elkies28.K28Q064.datum200.translatedRoot
  exponent := Elkies28.K28Q064.datum198.exponent
  root0 := Elkies28.K28Q064.datum198.root
  root1 := Elkies28.K28Q064.datum199.root
  root2 := Elkies28.K28Q064.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43215, by decide⟩ ⟨43216, by decide⟩ ⟨43217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140872) = [(43215, 2), (43216, 2), (43217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum198 (mem216 Elkies28.K28Q064.datum198 hm0) ⟨43215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum199 (mem216 Elkies28.K28Q064.datum199 hm1) ⟨43216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum200 (mem216 Elkies28.K28Q064.datum200 hm2) ⟨43217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140872

namespace Row140873
local instance : Fact (Nat.Prime 523793) := ⟨Elkies28.K28Q064.datum207.prime⟩
noncomputable def split : SplitData 523793 where
  t0 := Elkies28.K28Q064.datum207.translatedRoot
  t1 := Elkies28.K28Q064.datum208.translatedRoot
  t2 := Elkies28.K28Q064.datum209.translatedRoot
  exponent := Elkies28.K28Q064.datum207.exponent
  root0 := Elkies28.K28Q064.datum207.root
  root1 := Elkies28.K28Q064.datum208.root
  root2 := Elkies28.K28Q064.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43224, by decide⟩ ⟨43225, by decide⟩ ⟨43226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140873) = [(43224, 2), (43225, 2), (43226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum207 (mem216 Elkies28.K28Q064.datum207 hm0) ⟨43224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum208 (mem216 Elkies28.K28Q064.datum208 hm1) ⟨43225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum209 (mem216 Elkies28.K28Q064.datum209 hm2) ⟨43226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140873

namespace Row140874
local instance : Fact (Nat.Prime 523997) := ⟨Elkies28.K28Q064.datum218.prime⟩
noncomputable def split : SplitData 523997 where
  t0 := Elkies28.K28Q064.datum218.translatedRoot
  t1 := Elkies28.K28Q064.datum219.translatedRoot
  t2 := Elkies28.K28Q064.datum220.translatedRoot
  exponent := Elkies28.K28Q064.datum218.exponent
  root0 := Elkies28.K28Q064.datum218.root
  root1 := Elkies28.K28Q064.datum219.root
  root2 := Elkies28.K28Q064.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43235, by decide⟩ ⟨43236, by decide⟩ ⟨43237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140874) = [(43235, 2), (43236, 2), (43237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum218 (mem216 Elkies28.K28Q064.datum218 hm0) ⟨43235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum219 (mem216 Elkies28.K28Q064.datum219 hm1) ⟨43236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum220 (mem216 Elkies28.K28Q064.datum220 hm2) ⟨43237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140874

namespace Row140875
local instance : Fact (Nat.Prime 524197) := ⟨Elkies28.K28Q064.datum232.prime⟩
noncomputable def split : SplitData 524197 where
  t0 := Elkies28.K28Q064.datum232.translatedRoot
  t1 := Elkies28.K28Q064.datum233.translatedRoot
  t2 := Elkies28.K28Q064.datum234.translatedRoot
  exponent := Elkies28.K28Q064.datum232.exponent
  root0 := Elkies28.K28Q064.datum232.root
  root1 := Elkies28.K28Q064.datum233.root
  root2 := Elkies28.K28Q064.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43249, by decide⟩ ⟨43250, by decide⟩ ⟨43251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140875) = [(43249, 2), (43250, 2), (43251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum232 (mem216 Elkies28.K28Q064.datum232 hm0) ⟨43249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum233 (mem216 Elkies28.K28Q064.datum233 hm1) ⟨43250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum234 (mem216 Elkies28.K28Q064.datum234 hm2) ⟨43251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140875

namespace Row140876
local instance : Fact (Nat.Prime 524231) := ⟨Elkies28.K28Q064.datum237.prime⟩
noncomputable def split : SplitData 524231 where
  t0 := Elkies28.K28Q064.datum237.translatedRoot
  t1 := Elkies28.K28Q064.datum238.translatedRoot
  t2 := Elkies28.K28Q064.datum239.translatedRoot
  exponent := Elkies28.K28Q064.datum237.exponent
  root0 := Elkies28.K28Q064.datum237.root
  root1 := Elkies28.K28Q064.datum238.root
  root2 := Elkies28.K28Q064.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43254, by decide⟩ ⟨43255, by decide⟩ ⟨43256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140876) = [(43254, 2), (43255, 2), (43256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum237 (mem216 Elkies28.K28Q064.datum237 hm0) ⟨43254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum238 (mem216 Elkies28.K28Q064.datum238 hm1) ⟨43255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum239 (mem216 Elkies28.K28Q064.datum239 hm2) ⟨43256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140876

namespace Row140877
local instance : Fact (Nat.Prime 524257) := ⟨Elkies28.K28Q064.datum241.prime⟩
noncomputable def split : SplitData 524257 where
  t0 := Elkies28.K28Q064.datum241.translatedRoot
  t1 := Elkies28.K28Q064.datum242.translatedRoot
  t2 := Elkies28.K28Q064.datum243.translatedRoot
  exponent := Elkies28.K28Q064.datum241.exponent
  root0 := Elkies28.K28Q064.datum241.root
  root1 := Elkies28.K28Q064.datum242.root
  root2 := Elkies28.K28Q064.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43258, by decide⟩ ⟨43259, by decide⟩ ⟨43260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140877) = [(43258, 2), (43259, 2), (43260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum241 (mem216 Elkies28.K28Q064.datum241 hm0) ⟨43258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum242 (mem216 Elkies28.K28Q064.datum242 hm1) ⟨43259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum243 (mem216 Elkies28.K28Q064.datum243 hm2) ⟨43260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140877

namespace Row140878
local instance : Fact (Nat.Prime 524309) := ⟨Elkies28.K28Q064.datum245.prime⟩
noncomputable def split : SplitData 524309 where
  t0 := Elkies28.K28Q064.datum245.translatedRoot
  t1 := Elkies28.K28Q064.datum246.translatedRoot
  t2 := Elkies28.K28Q064.datum247.translatedRoot
  exponent := Elkies28.K28Q064.datum245.exponent
  root0 := Elkies28.K28Q064.datum245.root
  root1 := Elkies28.K28Q064.datum246.root
  root2 := Elkies28.K28Q064.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43262, by decide⟩ ⟨43263, by decide⟩ ⟨43264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140878) = [(43262, 2), (43263, 2), (43264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum245 (mem216 Elkies28.K28Q064.datum245 hm0) ⟨43262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum246 (mem216 Elkies28.K28Q064.datum246 hm1) ⟨43263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum247 (mem216 Elkies28.K28Q064.datum247 hm2) ⟨43264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140878

namespace Row140879
local instance : Fact (Nat.Prime 524347) := ⟨Elkies28.K28Q064.datum249.prime⟩
noncomputable def split : SplitData 524347 where
  t0 := Elkies28.K28Q064.datum249.translatedRoot
  t1 := Elkies28.K28Q064.datum250.translatedRoot
  t2 := Elkies28.K28Q064.datum251.translatedRoot
  exponent := Elkies28.K28Q064.datum249.exponent
  root0 := Elkies28.K28Q064.datum249.root
  root1 := Elkies28.K28Q064.datum250.root
  root2 := Elkies28.K28Q064.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43266, by decide⟩ ⟨43267, by decide⟩ ⟨43268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140879) = [(43266, 2), (43267, 2), (43268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum249 (mem216 Elkies28.K28Q064.datum249 hm0) ⟨43266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum250 (mem216 Elkies28.K28Q064.datum250 hm1) ⟨43267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum251 (mem216 Elkies28.K28Q064.datum251 hm2) ⟨43268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140879

namespace Row140880
local instance : Fact (Nat.Prime 524411) := ⟨Elkies28.K28Q064.datum255.prime⟩
noncomputable def split : SplitData 524411 where
  t0 := Elkies28.K28Q064.datum255.translatedRoot
  t1 := Elkies28.K28Q064.datum256.translatedRoot
  t2 := Elkies28.K28Q064.datum257.translatedRoot
  exponent := Elkies28.K28Q064.datum255.exponent
  root0 := Elkies28.K28Q064.datum255.root
  root1 := Elkies28.K28Q064.datum256.root
  root2 := Elkies28.K28Q064.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43272, by decide⟩ ⟨43273, by decide⟩ ⟨43274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140880) = [(43272, 2), (43273, 2), (43274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum255 (mem216 Elkies28.K28Q064.datum255 hm0) ⟨43272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum256 (mem216 Elkies28.K28Q064.datum256 hm1) ⟨43273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum257 (mem216 Elkies28.K28Q064.datum257 hm2) ⟨43274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140880

namespace Row140881
local instance : Fact (Nat.Prime 524497) := ⟨Elkies28.K28Q064.datum259.prime⟩
noncomputable def split : SplitData 524497 where
  t0 := Elkies28.K28Q064.datum259.translatedRoot
  t1 := Elkies28.K28Q064.datum260.translatedRoot
  t2 := Elkies28.K28Q064.datum261.translatedRoot
  exponent := Elkies28.K28Q064.datum259.exponent
  root0 := Elkies28.K28Q064.datum259.root
  root1 := Elkies28.K28Q064.datum260.root
  root2 := Elkies28.K28Q064.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43276, by decide⟩ ⟨43277, by decide⟩ ⟨43278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140881) = [(43276, 2), (43277, 2), (43278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum259 (mem216 Elkies28.K28Q064.datum259 hm0) ⟨43276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum260 (mem216 Elkies28.K28Q064.datum260 hm1) ⟨43277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum261 (mem216 Elkies28.K28Q064.datum261 hm2) ⟨43278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140881

namespace Row140882
local instance : Fact (Nat.Prime 524803) := ⟨Elkies28.K28Q064.datum271.prime⟩
noncomputable def split : SplitData 524803 where
  t0 := Elkies28.K28Q064.datum271.translatedRoot
  t1 := Elkies28.K28Q064.datum272.translatedRoot
  t2 := Elkies28.K28Q064.datum273.translatedRoot
  exponent := Elkies28.K28Q064.datum271.exponent
  root0 := Elkies28.K28Q064.datum271.root
  root1 := Elkies28.K28Q064.datum272.root
  root2 := Elkies28.K28Q064.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43288, by decide⟩ ⟨43289, by decide⟩ ⟨43290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140882) = [(43288, 2), (43289, 2), (43290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum271 (mem216 Elkies28.K28Q064.datum271 hm0) ⟨43288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum272 (mem216 Elkies28.K28Q064.datum272 hm1) ⟨43289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum273 (mem216 Elkies28.K28Q064.datum273 hm2) ⟨43290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140882

namespace Row140883
local instance : Fact (Nat.Prime 524863) := ⟨Elkies28.K28Q064.datum276.prime⟩
noncomputable def split : SplitData 524863 where
  t0 := Elkies28.K28Q064.datum276.translatedRoot
  t1 := Elkies28.K28Q064.datum277.translatedRoot
  t2 := Elkies28.K28Q064.datum278.translatedRoot
  exponent := Elkies28.K28Q064.datum276.exponent
  root0 := Elkies28.K28Q064.datum276.root
  root1 := Elkies28.K28Q064.datum277.root
  root2 := Elkies28.K28Q064.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43293, by decide⟩ ⟨43294, by decide⟩ ⟨43295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140883) = [(43293, 2), (43294, 2), (43295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum276 (mem216 Elkies28.K28Q064.datum276 hm0) ⟨43293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum277 (mem216 Elkies28.K28Q064.datum277 hm1) ⟨43294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum278 (mem216 Elkies28.K28Q064.datum278 hm2) ⟨43295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140883

namespace Row140884
local instance : Fact (Nat.Prime 524893) := ⟨Elkies28.K28Q064.datum281.prime⟩
noncomputable def split : SplitData 524893 where
  t0 := Elkies28.K28Q064.datum281.translatedRoot
  t1 := Elkies28.K28Q064.datum282.translatedRoot
  t2 := Elkies28.K28Q064.datum283.translatedRoot
  exponent := Elkies28.K28Q064.datum281.exponent
  root0 := Elkies28.K28Q064.datum281.root
  root1 := Elkies28.K28Q064.datum282.root
  root2 := Elkies28.K28Q064.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43298, by decide⟩ ⟨43299, by decide⟩ ⟨43300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140884) = [(43298, 2), (43299, 2), (43300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum281 (mem216 Elkies28.K28Q064.datum281 hm0) ⟨43298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum282 (mem216 Elkies28.K28Q064.datum282 hm1) ⟨43299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum283 (mem216 Elkies28.K28Q064.datum283 hm2) ⟨43300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140884

namespace Row140885
local instance : Fact (Nat.Prime 524899) := ⟨Elkies28.K28Q064.datum284.prime⟩
noncomputable def split : SplitData 524899 where
  t0 := Elkies28.K28Q064.datum284.translatedRoot
  t1 := Elkies28.K28Q064.datum285.translatedRoot
  t2 := Elkies28.K28Q064.datum286.translatedRoot
  exponent := Elkies28.K28Q064.datum284.exponent
  root0 := Elkies28.K28Q064.datum284.root
  root1 := Elkies28.K28Q064.datum285.root
  root2 := Elkies28.K28Q064.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43301, by decide⟩ ⟨43302, by decide⟩ ⟨43303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140885) = [(43301, 2), (43302, 2), (43303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum284 (mem216 Elkies28.K28Q064.datum284 hm0) ⟨43301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum285 (mem216 Elkies28.K28Q064.datum285 hm1) ⟨43302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum286 (mem216 Elkies28.K28Q064.datum286 hm2) ⟨43303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140885

namespace Row140886
local instance : Fact (Nat.Prime 524921) := ⟨Elkies28.K28Q064.datum287.prime⟩
noncomputable def split : SplitData 524921 where
  t0 := Elkies28.K28Q064.datum287.translatedRoot
  t1 := Elkies28.K28Q064.datum288.translatedRoot
  t2 := Elkies28.K28Q064.datum289.translatedRoot
  exponent := Elkies28.K28Q064.datum287.exponent
  root0 := Elkies28.K28Q064.datum287.root
  root1 := Elkies28.K28Q064.datum288.root
  root2 := Elkies28.K28Q064.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43304, by decide⟩ ⟨43305, by decide⟩ ⟨43306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140886) = [(43304, 2), (43305, 2), (43306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum287 (mem216 Elkies28.K28Q064.datum287 hm0) ⟨43304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum288 (mem216 Elkies28.K28Q064.datum288 hm1) ⟨43305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum289 (mem216 Elkies28.K28Q064.datum289 hm2) ⟨43306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140886

namespace Row140887
local instance : Fact (Nat.Prime 524941) := ⟨Elkies28.K28Q064.datum291.prime⟩
noncomputable def split : SplitData 524941 where
  t0 := Elkies28.K28Q064.datum291.translatedRoot
  t1 := Elkies28.K28Q064.datum292.translatedRoot
  t2 := Elkies28.K28Q064.datum293.translatedRoot
  exponent := Elkies28.K28Q064.datum291.exponent
  root0 := Elkies28.K28Q064.datum291.root
  root1 := Elkies28.K28Q064.datum292.root
  root2 := Elkies28.K28Q064.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43308, by decide⟩ ⟨43309, by decide⟩ ⟨43310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140887) = [(43308, 2), (43309, 2), (43310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum291 (mem216 Elkies28.K28Q064.datum291 hm0) ⟨43308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum292 (mem216 Elkies28.K28Q064.datum292 hm1) ⟨43309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum293 (mem216 Elkies28.K28Q064.datum293 hm2) ⟨43310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140887

namespace Row140888
local instance : Fact (Nat.Prime 524999) := ⟨Elkies28.K28Q064.datum299.prime⟩
noncomputable def split : SplitData 524999 where
  t0 := Elkies28.K28Q064.datum299.translatedRoot
  t1 := Elkies28.K28Q064.datum300.translatedRoot
  t2 := Elkies28.K28Q064.datum301.translatedRoot
  exponent := Elkies28.K28Q064.datum299.exponent
  root0 := Elkies28.K28Q064.datum299.root
  root1 := Elkies28.K28Q064.datum300.root
  root2 := Elkies28.K28Q064.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43316, by decide⟩ ⟨43317, by decide⟩ ⟨43318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140888) = [(43316, 2), (43317, 2), (43318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum299 (mem216 Elkies28.K28Q064.datum299 hm0) ⟨43316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum300 (mem216 Elkies28.K28Q064.datum300 hm1) ⟨43317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum301 (mem216 Elkies28.K28Q064.datum301 hm2) ⟨43318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140888

namespace Row140889
local instance : Fact (Nat.Prime 525137) := ⟨Elkies28.K28Q064.datum307.prime⟩
noncomputable def split : SplitData 525137 where
  t0 := Elkies28.K28Q064.datum307.translatedRoot
  t1 := Elkies28.K28Q064.datum308.translatedRoot
  t2 := Elkies28.K28Q064.datum309.translatedRoot
  exponent := Elkies28.K28Q064.datum307.exponent
  root0 := Elkies28.K28Q064.datum307.root
  root1 := Elkies28.K28Q064.datum308.root
  root2 := Elkies28.K28Q064.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43324, by decide⟩ ⟨43325, by decide⟩ ⟨43326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140889) = [(43324, 2), (43325, 2), (43326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum307 (mem216 Elkies28.K28Q064.datum307 hm0) ⟨43324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum308 (mem216 Elkies28.K28Q064.datum308 hm1) ⟨43325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum309 (mem216 Elkies28.K28Q064.datum309 hm2) ⟨43326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140889

namespace Row140890
local instance : Fact (Nat.Prime 525257) := ⟨Elkies28.K28Q064.datum319.prime⟩
noncomputable def split : SplitData 525257 where
  t0 := Elkies28.K28Q064.datum319.translatedRoot
  t1 := Elkies28.K28Q064.datum320.translatedRoot
  t2 := Elkies28.K28Q064.datum321.translatedRoot
  exponent := Elkies28.K28Q064.datum319.exponent
  root0 := Elkies28.K28Q064.datum319.root
  root1 := Elkies28.K28Q064.datum320.root
  root2 := Elkies28.K28Q064.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43336, by decide⟩ ⟨43337, by decide⟩ ⟨43338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140890) = [(43336, 2), (43337, 2), (43338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum319 (mem216 Elkies28.K28Q064.datum319 hm0) ⟨43336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum320 (mem216 Elkies28.K28Q064.datum320 hm1) ⟨43337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum321 (mem216 Elkies28.K28Q064.datum321 hm2) ⟨43338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140890

namespace Row140891
local instance : Fact (Nat.Prime 525313) := ⟨Elkies28.K28Q064.datum322.prime⟩
noncomputable def split : SplitData 525313 where
  t0 := Elkies28.K28Q064.datum322.translatedRoot
  t1 := Elkies28.K28Q064.datum323.translatedRoot
  t2 := Elkies28.K28Q064.datum324.translatedRoot
  exponent := Elkies28.K28Q064.datum322.exponent
  root0 := Elkies28.K28Q064.datum322.root
  root1 := Elkies28.K28Q064.datum323.root
  root2 := Elkies28.K28Q064.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43339, by decide⟩ ⟨43340, by decide⟩ ⟨43341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140891) = [(43339, 2), (43340, 2), (43341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum322 (mem216 Elkies28.K28Q064.datum322 hm0) ⟨43339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum323 (mem216 Elkies28.K28Q064.datum323 hm1) ⟨43340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum324 (mem216 Elkies28.K28Q064.datum324 hm2) ⟨43341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140891

namespace Row140892
local instance : Fact (Nat.Prime 525353) := ⟨Elkies28.K28Q064.datum325.prime⟩
noncomputable def split : SplitData 525353 where
  t0 := Elkies28.K28Q064.datum325.translatedRoot
  t1 := Elkies28.K28Q064.datum326.translatedRoot
  t2 := Elkies28.K28Q064.datum327.translatedRoot
  exponent := Elkies28.K28Q064.datum325.exponent
  root0 := Elkies28.K28Q064.datum325.root
  root1 := Elkies28.K28Q064.datum326.root
  root2 := Elkies28.K28Q064.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43342, by decide⟩ ⟨43343, by decide⟩ ⟨43344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140892) = [(43342, 2), (43343, 2), (43344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum325 (mem216 Elkies28.K28Q064.datum325 hm0) ⟨43342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum326 (mem216 Elkies28.K28Q064.datum326 hm1) ⟨43343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum327 (mem216 Elkies28.K28Q064.datum327 hm2) ⟨43344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140892

namespace Row140893
local instance : Fact (Nat.Prime 525461) := ⟨Elkies28.K28Q064.datum334.prime⟩
noncomputable def split : SplitData 525461 where
  t0 := Elkies28.K28Q064.datum334.translatedRoot
  t1 := Elkies28.K28Q064.datum335.translatedRoot
  t2 := Elkies28.K28Q064.datum336.translatedRoot
  exponent := Elkies28.K28Q064.datum334.exponent
  root0 := Elkies28.K28Q064.datum334.root
  root1 := Elkies28.K28Q064.datum335.root
  root2 := Elkies28.K28Q064.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43351, by decide⟩ ⟨43352, by decide⟩ ⟨43353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140893) = [(43351, 2), (43352, 2), (43353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum334 (mem216 Elkies28.K28Q064.datum334 hm0) ⟨43351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum335 (mem216 Elkies28.K28Q064.datum335 hm1) ⟨43352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum336 (mem216 Elkies28.K28Q064.datum336 hm2) ⟨43353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140893

namespace Row140894
local instance : Fact (Nat.Prime 525493) := ⟨Elkies28.K28Q064.datum338.prime⟩
noncomputable def split : SplitData 525493 where
  t0 := Elkies28.K28Q064.datum338.translatedRoot
  t1 := Elkies28.K28Q064.datum339.translatedRoot
  t2 := Elkies28.K28Q064.datum340.translatedRoot
  exponent := Elkies28.K28Q064.datum338.exponent
  root0 := Elkies28.K28Q064.datum338.root
  root1 := Elkies28.K28Q064.datum339.root
  root2 := Elkies28.K28Q064.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43355, by decide⟩ ⟨43356, by decide⟩ ⟨43357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140894) = [(43355, 2), (43356, 2), (43357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum338 (mem216 Elkies28.K28Q064.datum338 hm0) ⟨43355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum339 (mem216 Elkies28.K28Q064.datum339 hm1) ⟨43356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum340 (mem216 Elkies28.K28Q064.datum340 hm2) ⟨43357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140894

namespace Row140895
local instance : Fact (Nat.Prime 525541) := ⟨Elkies28.K28Q064.datum342.prime⟩
noncomputable def split : SplitData 525541 where
  t0 := Elkies28.K28Q064.datum342.translatedRoot
  t1 := Elkies28.K28Q064.datum343.translatedRoot
  t2 := Elkies28.K28Q064.datum344.translatedRoot
  exponent := Elkies28.K28Q064.datum342.exponent
  root0 := Elkies28.K28Q064.datum342.root
  root1 := Elkies28.K28Q064.datum343.root
  root2 := Elkies28.K28Q064.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43359, by decide⟩ ⟨43360, by decide⟩ ⟨43361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140895) = [(43359, 2), (43360, 2), (43361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum342 (mem216 Elkies28.K28Q064.datum342 hm0) ⟨43359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum343 (mem216 Elkies28.K28Q064.datum343 hm1) ⟨43360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum344 (mem216 Elkies28.K28Q064.datum344 hm2) ⟨43361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140895

namespace Row140896
local instance : Fact (Nat.Prime 525599) := ⟨Elkies28.K28Q064.datum346.prime⟩
noncomputable def split : SplitData 525599 where
  t0 := Elkies28.K28Q064.datum346.translatedRoot
  t1 := Elkies28.K28Q064.datum347.translatedRoot
  t2 := Elkies28.K28Q064.datum348.translatedRoot
  exponent := Elkies28.K28Q064.datum346.exponent
  root0 := Elkies28.K28Q064.datum346.root
  root1 := Elkies28.K28Q064.datum347.root
  root2 := Elkies28.K28Q064.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43363, by decide⟩ ⟨43364, by decide⟩ ⟨43365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140896) = [(43363, 2), (43364, 2), (43365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum346 (mem216 Elkies28.K28Q064.datum346 hm0) ⟨43363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum347 (mem216 Elkies28.K28Q064.datum347 hm1) ⟨43364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum348 (mem216 Elkies28.K28Q064.datum348 hm2) ⟨43365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140896

namespace Row140897
local instance : Fact (Nat.Prime 525649) := ⟨Elkies28.K28Q064.datum349.prime⟩
noncomputable def split : SplitData 525649 where
  t0 := Elkies28.K28Q064.datum349.translatedRoot
  t1 := Elkies28.K28Q064.datum350.translatedRoot
  t2 := Elkies28.K28Q064.datum351.translatedRoot
  exponent := Elkies28.K28Q064.datum349.exponent
  root0 := Elkies28.K28Q064.datum349.root
  root1 := Elkies28.K28Q064.datum350.root
  root2 := Elkies28.K28Q064.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43366, by decide⟩ ⟨43367, by decide⟩ ⟨43368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140897) = [(43366, 2), (43367, 2), (43368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum349 (mem216 Elkies28.K28Q064.datum349 hm0) ⟨43366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum350 (mem216 Elkies28.K28Q064.datum350 hm1) ⟨43367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum351 (mem216 Elkies28.K28Q064.datum351 hm2) ⟨43368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140897

namespace Row140898
local instance : Fact (Nat.Prime 525809) := ⟨Elkies28.K28Q064.datum359.prime⟩
noncomputable def split : SplitData 525809 where
  t0 := Elkies28.K28Q064.datum359.translatedRoot
  t1 := Elkies28.K28Q064.datum360.translatedRoot
  t2 := Elkies28.K28Q064.datum361.translatedRoot
  exponent := Elkies28.K28Q064.datum359.exponent
  root0 := Elkies28.K28Q064.datum359.root
  root1 := Elkies28.K28Q064.datum360.root
  root2 := Elkies28.K28Q064.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43376, by decide⟩ ⟨43377, by decide⟩ ⟨43378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140898) = [(43376, 2), (43377, 2), (43378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum359 (mem216 Elkies28.K28Q064.datum359 hm0) ⟨43376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum360 (mem216 Elkies28.K28Q064.datum360 hm1) ⟨43377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum361 (mem216 Elkies28.K28Q064.datum361 hm2) ⟨43378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140898

namespace Row140899
local instance : Fact (Nat.Prime 525871) := ⟨Elkies28.K28Q064.datum364.prime⟩
noncomputable def split : SplitData 525871 where
  t0 := Elkies28.K28Q064.datum364.translatedRoot
  t1 := Elkies28.K28Q064.datum365.translatedRoot
  t2 := Elkies28.K28Q064.datum366.translatedRoot
  exponent := Elkies28.K28Q064.datum364.exponent
  root0 := Elkies28.K28Q064.datum364.root
  root1 := Elkies28.K28Q064.datum365.root
  root2 := Elkies28.K28Q064.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43381, by decide⟩ ⟨43382, by decide⟩ ⟨43383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140899) = [(43381, 2), (43382, 2), (43383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum364 (mem216 Elkies28.K28Q064.datum364 hm0) ⟨43381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum365 (mem216 Elkies28.K28Q064.datum365 hm1) ⟨43382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum366 (mem216 Elkies28.K28Q064.datum366 hm2) ⟨43383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140899

namespace Row140900
local instance : Fact (Nat.Prime 525913) := ⟨Elkies28.K28Q064.datum369.prime⟩
noncomputable def split : SplitData 525913 where
  t0 := Elkies28.K28Q064.datum369.translatedRoot
  t1 := Elkies28.K28Q064.datum370.translatedRoot
  t2 := Elkies28.K28Q064.datum371.translatedRoot
  exponent := Elkies28.K28Q064.datum369.exponent
  root0 := Elkies28.K28Q064.datum369.root
  root1 := Elkies28.K28Q064.datum370.root
  root2 := Elkies28.K28Q064.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43386, by decide⟩ ⟨43387, by decide⟩ ⟨43388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140900) = [(43386, 2), (43387, 2), (43388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum369 (mem216 Elkies28.K28Q064.datum369 hm0) ⟨43386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum370 (mem216 Elkies28.K28Q064.datum370 hm1) ⟨43387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum371 (mem216 Elkies28.K28Q064.datum371 hm2) ⟨43388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140900

namespace Row140901
local instance : Fact (Nat.Prime 525961) := ⟨Elkies28.K28Q064.datum374.prime⟩
noncomputable def split : SplitData 525961 where
  t0 := Elkies28.K28Q064.datum374.translatedRoot
  t1 := Elkies28.K28Q064.datum375.translatedRoot
  t2 := Elkies28.K28Q064.datum376.translatedRoot
  exponent := Elkies28.K28Q064.datum374.exponent
  root0 := Elkies28.K28Q064.datum374.root
  root1 := Elkies28.K28Q064.datum375.root
  root2 := Elkies28.K28Q064.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43391, by decide⟩ ⟨43392, by decide⟩ ⟨43393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140901) = [(43391, 2), (43392, 2), (43393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ Elkies28.K28C216.rawData := by simp [Elkies28.K28C216.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum374 (mem216 Elkies28.K28Q064.datum374 hm0) ⟨43391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum375 (mem216 Elkies28.K28Q064.datum375 hm1) ⟨43392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum376 (mem216 Elkies28.K28Q064.datum376 hm2) ⟨43393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140901

namespace Row140902
local instance : Fact (Nat.Prime 526189) := ⟨Elkies28.K28Q064.datum383.prime⟩
noncomputable def split : SplitData 526189 where
  t0 := Elkies28.K28Q064.datum383.translatedRoot
  t1 := Elkies28.K28Q064.datum384.translatedRoot
  t2 := Elkies28.K28Q064.datum385.translatedRoot
  exponent := Elkies28.K28Q064.datum383.exponent
  root0 := Elkies28.K28Q064.datum383.root
  root1 := Elkies28.K28Q064.datum384.root
  root2 := Elkies28.K28Q064.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43400, by decide⟩ ⟨43401, by decide⟩ ⟨43402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140902) = [(43400, 2), (43401, 2), (43402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum383 (mem217 Elkies28.K28Q064.datum383 hm0) ⟨43400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum384 (mem217 Elkies28.K28Q064.datum384 hm1) ⟨43401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum385 (mem217 Elkies28.K28Q064.datum385 hm2) ⟨43402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140902

namespace Row140903
local instance : Fact (Nat.Prime 526223) := ⟨Elkies28.K28Q064.datum388.prime⟩
noncomputable def split : SplitData 526223 where
  t0 := Elkies28.K28Q064.datum388.translatedRoot
  t1 := Elkies28.K28Q064.datum389.translatedRoot
  t2 := Elkies28.K28Q064.datum390.translatedRoot
  exponent := Elkies28.K28Q064.datum388.exponent
  root0 := Elkies28.K28Q064.datum388.root
  root1 := Elkies28.K28Q064.datum389.root
  root2 := Elkies28.K28Q064.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43405, by decide⟩ ⟨43406, by decide⟩ ⟨43407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140903) = [(43405, 2), (43406, 2), (43407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum388 (mem217 Elkies28.K28Q064.datum388 hm0) ⟨43405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum389 (mem217 Elkies28.K28Q064.datum389 hm1) ⟨43406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum390 (mem217 Elkies28.K28Q064.datum390 hm2) ⟨43407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140903

namespace Row140904
local instance : Fact (Nat.Prime 526367) := ⟨Elkies28.K28Q064.datum396.prime⟩
noncomputable def split : SplitData 526367 where
  t0 := Elkies28.K28Q064.datum396.translatedRoot
  t1 := Elkies28.K28Q064.datum397.translatedRoot
  t2 := Elkies28.K28Q064.datum398.translatedRoot
  exponent := Elkies28.K28Q064.datum396.exponent
  root0 := Elkies28.K28Q064.datum396.root
  root1 := Elkies28.K28Q064.datum397.root
  root2 := Elkies28.K28Q064.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43413, by decide⟩ ⟨43414, by decide⟩ ⟨43415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140904) = [(43413, 2), (43414, 2), (43415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q064.datum396 (mem217 Elkies28.K28Q064.datum396 hm0) ⟨43413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum397 (mem217 Elkies28.K28Q064.datum397 hm1) ⟨43414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q064.datum398 (mem217 Elkies28.K28Q064.datum398 hm2) ⟨43415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140904

namespace Row140905
local instance : Fact (Nat.Prime 526387) := ⟨Elkies28.K28Q065.datum001.prime⟩
noncomputable def split : SplitData 526387 where
  t0 := Elkies28.K28Q065.datum001.translatedRoot
  t1 := Elkies28.K28Q065.datum002.translatedRoot
  t2 := Elkies28.K28Q065.datum003.translatedRoot
  exponent := Elkies28.K28Q065.datum001.exponent
  root0 := Elkies28.K28Q065.datum001.root
  root1 := Elkies28.K28Q065.datum002.root
  root2 := Elkies28.K28Q065.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43418, by decide⟩ ⟨43419, by decide⟩ ⟨43420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140905) = [(43418, 2), (43419, 2), (43420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum001 (mem217 Elkies28.K28Q065.datum001 hm0) ⟨43418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum002 (mem217 Elkies28.K28Q065.datum002 hm1) ⟨43419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum003 (mem217 Elkies28.K28Q065.datum003 hm2) ⟨43420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140905

namespace Row140906
local instance : Fact (Nat.Prime 526583) := ⟨Elkies28.K28Q065.datum018.prime⟩
noncomputable def split : SplitData 526583 where
  t0 := Elkies28.K28Q065.datum018.translatedRoot
  t1 := Elkies28.K28Q065.datum019.translatedRoot
  t2 := Elkies28.K28Q065.datum020.translatedRoot
  exponent := Elkies28.K28Q065.datum018.exponent
  root0 := Elkies28.K28Q065.datum018.root
  root1 := Elkies28.K28Q065.datum019.root
  root2 := Elkies28.K28Q065.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43435, by decide⟩ ⟨43436, by decide⟩ ⟨43437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140906) = [(43435, 2), (43436, 2), (43437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum018 (mem217 Elkies28.K28Q065.datum018 hm0) ⟨43435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum019 (mem217 Elkies28.K28Q065.datum019 hm1) ⟨43436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum020 (mem217 Elkies28.K28Q065.datum020 hm2) ⟨43437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140906

namespace Row140907
local instance : Fact (Nat.Prime 526637) := ⟨Elkies28.K28Q065.datum022.prime⟩
noncomputable def split : SplitData 526637 where
  t0 := Elkies28.K28Q065.datum022.translatedRoot
  t1 := Elkies28.K28Q065.datum023.translatedRoot
  t2 := Elkies28.K28Q065.datum024.translatedRoot
  exponent := Elkies28.K28Q065.datum022.exponent
  root0 := Elkies28.K28Q065.datum022.root
  root1 := Elkies28.K28Q065.datum023.root
  root2 := Elkies28.K28Q065.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43439, by decide⟩ ⟨43440, by decide⟩ ⟨43441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140907) = [(43439, 2), (43440, 2), (43441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum022 (mem217 Elkies28.K28Q065.datum022 hm0) ⟨43439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum023 (mem217 Elkies28.K28Q065.datum023 hm1) ⟨43440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum024 (mem217 Elkies28.K28Q065.datum024 hm2) ⟨43441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140907

namespace Row140908
local instance : Fact (Nat.Prime 526681) := ⟨Elkies28.K28Q065.datum028.prime⟩
noncomputable def split : SplitData 526681 where
  t0 := Elkies28.K28Q065.datum028.translatedRoot
  t1 := Elkies28.K28Q065.datum029.translatedRoot
  t2 := Elkies28.K28Q065.datum030.translatedRoot
  exponent := Elkies28.K28Q065.datum028.exponent
  root0 := Elkies28.K28Q065.datum028.root
  root1 := Elkies28.K28Q065.datum029.root
  root2 := Elkies28.K28Q065.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43445, by decide⟩ ⟨43446, by decide⟩ ⟨43447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140908) = [(43445, 2), (43446, 2), (43447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum028 (mem217 Elkies28.K28Q065.datum028 hm0) ⟨43445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum029 (mem217 Elkies28.K28Q065.datum029 hm1) ⟨43446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum030 (mem217 Elkies28.K28Q065.datum030 hm2) ⟨43447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140908

namespace Row140909
local instance : Fact (Nat.Prime 526709) := ⟨Elkies28.K28Q065.datum032.prime⟩
noncomputable def split : SplitData 526709 where
  t0 := Elkies28.K28Q065.datum032.translatedRoot
  t1 := Elkies28.K28Q065.datum033.translatedRoot
  t2 := Elkies28.K28Q065.datum034.translatedRoot
  exponent := Elkies28.K28Q065.datum032.exponent
  root0 := Elkies28.K28Q065.datum032.root
  root1 := Elkies28.K28Q065.datum033.root
  root2 := Elkies28.K28Q065.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43449, by decide⟩ ⟨43450, by decide⟩ ⟨43451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140909) = [(43449, 2), (43450, 2), (43451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum032 (mem217 Elkies28.K28Q065.datum032 hm0) ⟨43449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum033 (mem217 Elkies28.K28Q065.datum033 hm1) ⟨43450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum034 (mem217 Elkies28.K28Q065.datum034 hm2) ⟨43451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140909

namespace Row140910
local instance : Fact (Nat.Prime 526733) := ⟨Elkies28.K28Q065.datum035.prime⟩
noncomputable def split : SplitData 526733 where
  t0 := Elkies28.K28Q065.datum035.translatedRoot
  t1 := Elkies28.K28Q065.datum036.translatedRoot
  t2 := Elkies28.K28Q065.datum037.translatedRoot
  exponent := Elkies28.K28Q065.datum035.exponent
  root0 := Elkies28.K28Q065.datum035.root
  root1 := Elkies28.K28Q065.datum036.root
  root2 := Elkies28.K28Q065.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43452, by decide⟩ ⟨43453, by decide⟩ ⟨43454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140910) = [(43452, 2), (43453, 2), (43454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum035 (mem217 Elkies28.K28Q065.datum035 hm0) ⟨43452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum036 (mem217 Elkies28.K28Q065.datum036 hm1) ⟨43453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum037 (mem217 Elkies28.K28Q065.datum037 hm2) ⟨43454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140910

namespace Row140911
local instance : Fact (Nat.Prime 526871) := ⟨Elkies28.K28Q065.datum046.prime⟩
noncomputable def split : SplitData 526871 where
  t0 := Elkies28.K28Q065.datum046.translatedRoot
  t1 := Elkies28.K28Q065.datum047.translatedRoot
  t2 := Elkies28.K28Q065.datum048.translatedRoot
  exponent := Elkies28.K28Q065.datum046.exponent
  root0 := Elkies28.K28Q065.datum046.root
  root1 := Elkies28.K28Q065.datum047.root
  root2 := Elkies28.K28Q065.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43463, by decide⟩ ⟨43464, by decide⟩ ⟨43465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140911) = [(43463, 2), (43464, 2), (43465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum046 (mem217 Elkies28.K28Q065.datum046 hm0) ⟨43463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum047 (mem217 Elkies28.K28Q065.datum047 hm1) ⟨43464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum048 (mem217 Elkies28.K28Q065.datum048 hm2) ⟨43465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140911

namespace Row140912
local instance : Fact (Nat.Prime 527123) := ⟨Elkies28.K28Q065.datum058.prime⟩
noncomputable def split : SplitData 527123 where
  t0 := Elkies28.K28Q065.datum058.translatedRoot
  t1 := Elkies28.K28Q065.datum059.translatedRoot
  t2 := Elkies28.K28Q065.datum060.translatedRoot
  exponent := Elkies28.K28Q065.datum058.exponent
  root0 := Elkies28.K28Q065.datum058.root
  root1 := Elkies28.K28Q065.datum059.root
  root2 := Elkies28.K28Q065.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43475, by decide⟩ ⟨43476, by decide⟩ ⟨43477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140912) = [(43475, 2), (43476, 2), (43477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum058 (mem217 Elkies28.K28Q065.datum058 hm0) ⟨43475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum059 (mem217 Elkies28.K28Q065.datum059 hm1) ⟨43476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum060 (mem217 Elkies28.K28Q065.datum060 hm2) ⟨43477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140912

namespace Row140913
local instance : Fact (Nat.Prime 527129) := ⟨Elkies28.K28Q065.datum061.prime⟩
noncomputable def split : SplitData 527129 where
  t0 := Elkies28.K28Q065.datum061.translatedRoot
  t1 := Elkies28.K28Q065.datum062.translatedRoot
  t2 := Elkies28.K28Q065.datum063.translatedRoot
  exponent := Elkies28.K28Q065.datum061.exponent
  root0 := Elkies28.K28Q065.datum061.root
  root1 := Elkies28.K28Q065.datum062.root
  root2 := Elkies28.K28Q065.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43478, by decide⟩ ⟨43479, by decide⟩ ⟨43480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140913) = [(43478, 2), (43479, 2), (43480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum061 (mem217 Elkies28.K28Q065.datum061 hm0) ⟨43478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum062 (mem217 Elkies28.K28Q065.datum062 hm1) ⟨43479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum063 (mem217 Elkies28.K28Q065.datum063 hm2) ⟨43480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140913

namespace Row140914
local instance : Fact (Nat.Prime 527237) := ⟨Elkies28.K28Q065.datum067.prime⟩
noncomputable def split : SplitData 527237 where
  t0 := Elkies28.K28Q065.datum067.translatedRoot
  t1 := Elkies28.K28Q065.datum068.translatedRoot
  t2 := Elkies28.K28Q065.datum069.translatedRoot
  exponent := Elkies28.K28Q065.datum067.exponent
  root0 := Elkies28.K28Q065.datum067.root
  root1 := Elkies28.K28Q065.datum068.root
  root2 := Elkies28.K28Q065.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43484, by decide⟩ ⟨43485, by decide⟩ ⟨43486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140914) = [(43484, 2), (43485, 2), (43486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum067 (mem217 Elkies28.K28Q065.datum067 hm0) ⟨43484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum068 (mem217 Elkies28.K28Q065.datum068 hm1) ⟨43485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum069 (mem217 Elkies28.K28Q065.datum069 hm2) ⟨43486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140914

namespace Row140915
local instance : Fact (Nat.Prime 527333) := ⟨Elkies28.K28Q065.datum075.prime⟩
noncomputable def split : SplitData 527333 where
  t0 := Elkies28.K28Q065.datum075.translatedRoot
  t1 := Elkies28.K28Q065.datum076.translatedRoot
  t2 := Elkies28.K28Q065.datum077.translatedRoot
  exponent := Elkies28.K28Q065.datum075.exponent
  root0 := Elkies28.K28Q065.datum075.root
  root1 := Elkies28.K28Q065.datum076.root
  root2 := Elkies28.K28Q065.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43492, by decide⟩ ⟨43493, by decide⟩ ⟨43494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140915) = [(43492, 2), (43493, 2), (43494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum075 (mem217 Elkies28.K28Q065.datum075 hm0) ⟨43492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum076 (mem217 Elkies28.K28Q065.datum076 hm1) ⟨43493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum077 (mem217 Elkies28.K28Q065.datum077 hm2) ⟨43494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140915

namespace Row140916
local instance : Fact (Nat.Prime 527419) := ⟨Elkies28.K28Q065.datum083.prime⟩
noncomputable def split : SplitData 527419 where
  t0 := Elkies28.K28Q065.datum083.translatedRoot
  t1 := Elkies28.K28Q065.datum084.translatedRoot
  t2 := Elkies28.K28Q065.datum085.translatedRoot
  exponent := Elkies28.K28Q065.datum083.exponent
  root0 := Elkies28.K28Q065.datum083.root
  root1 := Elkies28.K28Q065.datum084.root
  root2 := Elkies28.K28Q065.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43500, by decide⟩ ⟨43501, by decide⟩ ⟨43502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140916) = [(43500, 2), (43501, 2), (43502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum083 (mem217 Elkies28.K28Q065.datum083 hm0) ⟨43500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum084 (mem217 Elkies28.K28Q065.datum084 hm1) ⟨43501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum085 (mem217 Elkies28.K28Q065.datum085 hm2) ⟨43502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140916

namespace Row140917
local instance : Fact (Nat.Prime 527489) := ⟨Elkies28.K28Q065.datum088.prime⟩
noncomputable def split : SplitData 527489 where
  t0 := Elkies28.K28Q065.datum088.translatedRoot
  t1 := Elkies28.K28Q065.datum089.translatedRoot
  t2 := Elkies28.K28Q065.datum090.translatedRoot
  exponent := Elkies28.K28Q065.datum088.exponent
  root0 := Elkies28.K28Q065.datum088.root
  root1 := Elkies28.K28Q065.datum089.root
  root2 := Elkies28.K28Q065.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43505, by decide⟩ ⟨43506, by decide⟩ ⟨43507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140917) = [(43505, 2), (43506, 2), (43507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum088 (mem217 Elkies28.K28Q065.datum088 hm0) ⟨43505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum089 (mem217 Elkies28.K28Q065.datum089 hm1) ⟨43506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum090 (mem217 Elkies28.K28Q065.datum090 hm2) ⟨43507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140917

namespace Row140918
local instance : Fact (Nat.Prime 527563) := ⟨Elkies28.K28Q065.datum091.prime⟩
noncomputable def split : SplitData 527563 where
  t0 := Elkies28.K28Q065.datum091.translatedRoot
  t1 := Elkies28.K28Q065.datum092.translatedRoot
  t2 := Elkies28.K28Q065.datum093.translatedRoot
  exponent := Elkies28.K28Q065.datum091.exponent
  root0 := Elkies28.K28Q065.datum091.root
  root1 := Elkies28.K28Q065.datum092.root
  root2 := Elkies28.K28Q065.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43508, by decide⟩ ⟨43509, by decide⟩ ⟨43510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140918) = [(43508, 2), (43509, 2), (43510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum091 (mem217 Elkies28.K28Q065.datum091 hm0) ⟨43508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum092 (mem217 Elkies28.K28Q065.datum092 hm1) ⟨43509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum093 (mem217 Elkies28.K28Q065.datum093 hm2) ⟨43510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140918

namespace Row140919
local instance : Fact (Nat.Prime 527581) := ⟨Elkies28.K28Q065.datum094.prime⟩
noncomputable def split : SplitData 527581 where
  t0 := Elkies28.K28Q065.datum094.translatedRoot
  t1 := Elkies28.K28Q065.datum095.translatedRoot
  t2 := Elkies28.K28Q065.datum096.translatedRoot
  exponent := Elkies28.K28Q065.datum094.exponent
  root0 := Elkies28.K28Q065.datum094.root
  root1 := Elkies28.K28Q065.datum095.root
  root2 := Elkies28.K28Q065.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43511, by decide⟩ ⟨43512, by decide⟩ ⟨43513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140919) = [(43511, 2), (43512, 2), (43513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum094 (mem217 Elkies28.K28Q065.datum094 hm0) ⟨43511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum095 (mem217 Elkies28.K28Q065.datum095 hm1) ⟨43512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum096 (mem217 Elkies28.K28Q065.datum096 hm2) ⟨43513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140919

namespace Row140920
local instance : Fact (Nat.Prime 527591) := ⟨Elkies28.K28Q065.datum097.prime⟩
noncomputable def split : SplitData 527591 where
  t0 := Elkies28.K28Q065.datum097.translatedRoot
  t1 := Elkies28.K28Q065.datum098.translatedRoot
  t2 := Elkies28.K28Q065.datum099.translatedRoot
  exponent := Elkies28.K28Q065.datum097.exponent
  root0 := Elkies28.K28Q065.datum097.root
  root1 := Elkies28.K28Q065.datum098.root
  root2 := Elkies28.K28Q065.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43514, by decide⟩ ⟨43515, by decide⟩ ⟨43516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140920) = [(43514, 2), (43515, 2), (43516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum097 (mem217 Elkies28.K28Q065.datum097 hm0) ⟨43514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum098 (mem217 Elkies28.K28Q065.datum098 hm1) ⟨43515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum099 (mem217 Elkies28.K28Q065.datum099 hm2) ⟨43516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140920

namespace Row140921
local instance : Fact (Nat.Prime 527701) := ⟨Elkies28.K28Q065.datum105.prime⟩
noncomputable def split : SplitData 527701 where
  t0 := Elkies28.K28Q065.datum105.translatedRoot
  t1 := Elkies28.K28Q065.datum106.translatedRoot
  t2 := Elkies28.K28Q065.datum107.translatedRoot
  exponent := Elkies28.K28Q065.datum105.exponent
  root0 := Elkies28.K28Q065.datum105.root
  root1 := Elkies28.K28Q065.datum106.root
  root2 := Elkies28.K28Q065.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43522, by decide⟩ ⟨43523, by decide⟩ ⟨43524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140921) = [(43522, 2), (43523, 2), (43524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum105 (mem217 Elkies28.K28Q065.datum105 hm0) ⟨43522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum106 (mem217 Elkies28.K28Q065.datum106 hm1) ⟨43523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum107 (mem217 Elkies28.K28Q065.datum107 hm2) ⟨43524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140921

namespace Row140922
local instance : Fact (Nat.Prime 527789) := ⟨Elkies28.K28Q065.datum112.prime⟩
noncomputable def split : SplitData 527789 where
  t0 := Elkies28.K28Q065.datum112.translatedRoot
  t1 := Elkies28.K28Q065.datum113.translatedRoot
  t2 := Elkies28.K28Q065.datum114.translatedRoot
  exponent := Elkies28.K28Q065.datum112.exponent
  root0 := Elkies28.K28Q065.datum112.root
  root1 := Elkies28.K28Q065.datum113.root
  root2 := Elkies28.K28Q065.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43529, by decide⟩ ⟨43530, by decide⟩ ⟨43531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140922) = [(43529, 2), (43530, 2), (43531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum112 (mem217 Elkies28.K28Q065.datum112 hm0) ⟨43529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum113 (mem217 Elkies28.K28Q065.datum113 hm1) ⟨43530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum114 (mem217 Elkies28.K28Q065.datum114 hm2) ⟨43531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140922

namespace Row140923
local instance : Fact (Nat.Prime 527909) := ⟨Elkies28.K28Q065.datum117.prime⟩
noncomputable def split : SplitData 527909 where
  t0 := Elkies28.K28Q065.datum117.translatedRoot
  t1 := Elkies28.K28Q065.datum118.translatedRoot
  t2 := Elkies28.K28Q065.datum119.translatedRoot
  exponent := Elkies28.K28Q065.datum117.exponent
  root0 := Elkies28.K28Q065.datum117.root
  root1 := Elkies28.K28Q065.datum118.root
  root2 := Elkies28.K28Q065.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43534, by decide⟩ ⟨43535, by decide⟩ ⟨43536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140923) = [(43534, 2), (43535, 2), (43536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum117 (mem217 Elkies28.K28Q065.datum117 hm0) ⟨43534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum118 (mem217 Elkies28.K28Q065.datum118 hm1) ⟨43535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum119 (mem217 Elkies28.K28Q065.datum119 hm2) ⟨43536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140923

namespace Row140924
local instance : Fact (Nat.Prime 527929) := ⟨Elkies28.K28Q065.datum120.prime⟩
noncomputable def split : SplitData 527929 where
  t0 := Elkies28.K28Q065.datum120.translatedRoot
  t1 := Elkies28.K28Q065.datum121.translatedRoot
  t2 := Elkies28.K28Q065.datum122.translatedRoot
  exponent := Elkies28.K28Q065.datum120.exponent
  root0 := Elkies28.K28Q065.datum120.root
  root1 := Elkies28.K28Q065.datum121.root
  root2 := Elkies28.K28Q065.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43537, by decide⟩ ⟨43538, by decide⟩ ⟨43539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140924) = [(43537, 2), (43538, 2), (43539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum120 (mem217 Elkies28.K28Q065.datum120 hm0) ⟨43537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum121 (mem217 Elkies28.K28Q065.datum121 hm1) ⟨43538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum122 (mem217 Elkies28.K28Q065.datum122 hm2) ⟨43539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140924

namespace Row140925
local instance : Fact (Nat.Prime 527981) := ⟨Elkies28.K28Q065.datum124.prime⟩
noncomputable def split : SplitData 527981 where
  t0 := Elkies28.K28Q065.datum124.translatedRoot
  t1 := Elkies28.K28Q065.datum125.translatedRoot
  t2 := Elkies28.K28Q065.datum126.translatedRoot
  exponent := Elkies28.K28Q065.datum124.exponent
  root0 := Elkies28.K28Q065.datum124.root
  root1 := Elkies28.K28Q065.datum125.root
  root2 := Elkies28.K28Q065.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43541, by decide⟩ ⟨43542, by decide⟩ ⟨43543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140925) = [(43541, 2), (43542, 2), (43543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum124 (mem217 Elkies28.K28Q065.datum124 hm0) ⟨43541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum125 (mem217 Elkies28.K28Q065.datum125 hm1) ⟨43542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum126 (mem217 Elkies28.K28Q065.datum126 hm2) ⟨43543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140925

namespace Row140926
local instance : Fact (Nat.Prime 527983) := ⟨Elkies28.K28Q065.datum127.prime⟩
noncomputable def split : SplitData 527983 where
  t0 := Elkies28.K28Q065.datum127.translatedRoot
  t1 := Elkies28.K28Q065.datum128.translatedRoot
  t2 := Elkies28.K28Q065.datum129.translatedRoot
  exponent := Elkies28.K28Q065.datum127.exponent
  root0 := Elkies28.K28Q065.datum127.root
  root1 := Elkies28.K28Q065.datum128.root
  root2 := Elkies28.K28Q065.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43544, by decide⟩ ⟨43545, by decide⟩ ⟨43546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140926) = [(43544, 2), (43545, 2), (43546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum127 (mem217 Elkies28.K28Q065.datum127 hm0) ⟨43544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum128 (mem217 Elkies28.K28Q065.datum128 hm1) ⟨43545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum129 (mem217 Elkies28.K28Q065.datum129 hm2) ⟨43546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140926

namespace Row140927
local instance : Fact (Nat.Prime 528013) := ⟨Elkies28.K28Q065.datum132.prime⟩
noncomputable def split : SplitData 528013 where
  t0 := Elkies28.K28Q065.datum132.translatedRoot
  t1 := Elkies28.K28Q065.datum133.translatedRoot
  t2 := Elkies28.K28Q065.datum134.translatedRoot
  exponent := Elkies28.K28Q065.datum132.exponent
  root0 := Elkies28.K28Q065.datum132.root
  root1 := Elkies28.K28Q065.datum133.root
  root2 := Elkies28.K28Q065.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43549, by decide⟩ ⟨43550, by decide⟩ ⟨43551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140927) = [(43549, 2), (43550, 2), (43551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum132 (mem217 Elkies28.K28Q065.datum132 hm0) ⟨43549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum133 (mem217 Elkies28.K28Q065.datum133 hm1) ⟨43550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum134 (mem217 Elkies28.K28Q065.datum134 hm2) ⟨43551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140927

namespace Row140928
local instance : Fact (Nat.Prime 528043) := ⟨Elkies28.K28Q065.datum136.prime⟩
noncomputable def split : SplitData 528043 where
  t0 := Elkies28.K28Q065.datum136.translatedRoot
  t1 := Elkies28.K28Q065.datum137.translatedRoot
  t2 := Elkies28.K28Q065.datum138.translatedRoot
  exponent := Elkies28.K28Q065.datum136.exponent
  root0 := Elkies28.K28Q065.datum136.root
  root1 := Elkies28.K28Q065.datum137.root
  root2 := Elkies28.K28Q065.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43553, by decide⟩ ⟨43554, by decide⟩ ⟨43555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140928) = [(43553, 2), (43554, 2), (43555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum136 (mem217 Elkies28.K28Q065.datum136 hm0) ⟨43553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum137 (mem217 Elkies28.K28Q065.datum137 hm1) ⟨43554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum138 (mem217 Elkies28.K28Q065.datum138 hm2) ⟨43555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140928

namespace Row140929
local instance : Fact (Nat.Prime 528131) := ⟨Elkies28.K28Q065.datum141.prime⟩
noncomputable def split : SplitData 528131 where
  t0 := Elkies28.K28Q065.datum141.translatedRoot
  t1 := Elkies28.K28Q065.datum142.translatedRoot
  t2 := Elkies28.K28Q065.datum143.translatedRoot
  exponent := Elkies28.K28Q065.datum141.exponent
  root0 := Elkies28.K28Q065.datum141.root
  root1 := Elkies28.K28Q065.datum142.root
  root2 := Elkies28.K28Q065.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43558, by decide⟩ ⟨43559, by decide⟩ ⟨43560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140929) = [(43558, 2), (43559, 2), (43560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum141 (mem217 Elkies28.K28Q065.datum141 hm0) ⟨43558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum142 (mem217 Elkies28.K28Q065.datum142 hm1) ⟨43559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum143 (mem217 Elkies28.K28Q065.datum143 hm2) ⟨43560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140929

namespace Row140930
local instance : Fact (Nat.Prime 528137) := ⟨Elkies28.K28Q065.datum144.prime⟩
noncomputable def split : SplitData 528137 where
  t0 := Elkies28.K28Q065.datum144.translatedRoot
  t1 := Elkies28.K28Q065.datum145.translatedRoot
  t2 := Elkies28.K28Q065.datum146.translatedRoot
  exponent := Elkies28.K28Q065.datum144.exponent
  root0 := Elkies28.K28Q065.datum144.root
  root1 := Elkies28.K28Q065.datum145.root
  root2 := Elkies28.K28Q065.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43561, by decide⟩ ⟨43562, by decide⟩ ⟨43563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140930) = [(43561, 2), (43562, 2), (43563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum144 (mem217 Elkies28.K28Q065.datum144 hm0) ⟨43561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum145 (mem217 Elkies28.K28Q065.datum145 hm1) ⟨43562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum146 (mem217 Elkies28.K28Q065.datum146 hm2) ⟨43563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140930

namespace Row140931
local instance : Fact (Nat.Prime 528197) := ⟨Elkies28.K28Q065.datum150.prime⟩
noncomputable def split : SplitData 528197 where
  t0 := Elkies28.K28Q065.datum150.translatedRoot
  t1 := Elkies28.K28Q065.datum151.translatedRoot
  t2 := Elkies28.K28Q065.datum152.translatedRoot
  exponent := Elkies28.K28Q065.datum150.exponent
  root0 := Elkies28.K28Q065.datum150.root
  root1 := Elkies28.K28Q065.datum151.root
  root2 := Elkies28.K28Q065.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43567, by decide⟩ ⟨43568, by decide⟩ ⟨43569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140931) = [(43567, 2), (43568, 2), (43569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum150 (mem217 Elkies28.K28Q065.datum150 hm0) ⟨43567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum151 (mem217 Elkies28.K28Q065.datum151 hm1) ⟨43568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum152 (mem217 Elkies28.K28Q065.datum152 hm2) ⟨43569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140931

namespace Row140932
local instance : Fact (Nat.Prime 528329) := ⟨Elkies28.K28Q065.datum160.prime⟩
noncomputable def split : SplitData 528329 where
  t0 := Elkies28.K28Q065.datum160.translatedRoot
  t1 := Elkies28.K28Q065.datum161.translatedRoot
  t2 := Elkies28.K28Q065.datum162.translatedRoot
  exponent := Elkies28.K28Q065.datum160.exponent
  root0 := Elkies28.K28Q065.datum160.root
  root1 := Elkies28.K28Q065.datum161.root
  root2 := Elkies28.K28Q065.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43577, by decide⟩ ⟨43578, by decide⟩ ⟨43579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140932) = [(43577, 2), (43578, 2), (43579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum160 (mem217 Elkies28.K28Q065.datum160 hm0) ⟨43577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum161 (mem217 Elkies28.K28Q065.datum161 hm1) ⟨43578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum162 (mem217 Elkies28.K28Q065.datum162 hm2) ⟨43579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140932

namespace Row140933
local instance : Fact (Nat.Prime 528401) := ⟨Elkies28.K28Q065.datum165.prime⟩
noncomputable def split : SplitData 528401 where
  t0 := Elkies28.K28Q065.datum165.translatedRoot
  t1 := Elkies28.K28Q065.datum166.translatedRoot
  t2 := Elkies28.K28Q065.datum167.translatedRoot
  exponent := Elkies28.K28Q065.datum165.exponent
  root0 := Elkies28.K28Q065.datum165.root
  root1 := Elkies28.K28Q065.datum166.root
  root2 := Elkies28.K28Q065.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43582, by decide⟩ ⟨43583, by decide⟩ ⟨43584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140933) = [(43582, 2), (43583, 2), (43584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum165 (mem217 Elkies28.K28Q065.datum165 hm0) ⟨43582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum166 (mem217 Elkies28.K28Q065.datum166 hm1) ⟨43583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum167 (mem217 Elkies28.K28Q065.datum167 hm2) ⟨43584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140933

namespace Row140934
local instance : Fact (Nat.Prime 528419) := ⟨Elkies28.K28Q065.datum168.prime⟩
noncomputable def split : SplitData 528419 where
  t0 := Elkies28.K28Q065.datum168.translatedRoot
  t1 := Elkies28.K28Q065.datum169.translatedRoot
  t2 := Elkies28.K28Q065.datum170.translatedRoot
  exponent := Elkies28.K28Q065.datum168.exponent
  root0 := Elkies28.K28Q065.datum168.root
  root1 := Elkies28.K28Q065.datum169.root
  root2 := Elkies28.K28Q065.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43585, by decide⟩ ⟨43586, by decide⟩ ⟨43587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140934) = [(43585, 2), (43586, 2), (43587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum168 (mem217 Elkies28.K28Q065.datum168 hm0) ⟨43585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum169 (mem217 Elkies28.K28Q065.datum169 hm1) ⟨43586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum170 (mem217 Elkies28.K28Q065.datum170 hm2) ⟨43587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140934

namespace Row140935
local instance : Fact (Nat.Prime 528487) := ⟨Elkies28.K28Q065.datum172.prime⟩
noncomputable def split : SplitData 528487 where
  t0 := Elkies28.K28Q065.datum172.translatedRoot
  t1 := Elkies28.K28Q065.datum173.translatedRoot
  t2 := Elkies28.K28Q065.datum174.translatedRoot
  exponent := Elkies28.K28Q065.datum172.exponent
  root0 := Elkies28.K28Q065.datum172.root
  root1 := Elkies28.K28Q065.datum173.root
  root2 := Elkies28.K28Q065.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43589, by decide⟩ ⟨43590, by decide⟩ ⟨43591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140935) = [(43589, 2), (43590, 2), (43591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum172 (mem217 Elkies28.K28Q065.datum172 hm0) ⟨43589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum173 (mem217 Elkies28.K28Q065.datum173 hm1) ⟨43590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum174 (mem217 Elkies28.K28Q065.datum174 hm2) ⟨43591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140935

namespace Row140936
local instance : Fact (Nat.Prime 528511) := ⟨Elkies28.K28Q065.datum175.prime⟩
noncomputable def split : SplitData 528511 where
  t0 := Elkies28.K28Q065.datum175.translatedRoot
  t1 := Elkies28.K28Q065.datum176.translatedRoot
  t2 := Elkies28.K28Q065.datum177.translatedRoot
  exponent := Elkies28.K28Q065.datum175.exponent
  root0 := Elkies28.K28Q065.datum175.root
  root1 := Elkies28.K28Q065.datum176.root
  root2 := Elkies28.K28Q065.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43592, by decide⟩ ⟨43593, by decide⟩ ⟨43594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140936) = [(43592, 2), (43593, 2), (43594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ Elkies28.K28C217.rawData := by simp [Elkies28.K28C217.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum175 (mem217 Elkies28.K28Q065.datum175 hm0) ⟨43592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum176 (mem217 Elkies28.K28Q065.datum176 hm1) ⟨43593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum177 (mem217 Elkies28.K28Q065.datum177 hm2) ⟨43594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140936

namespace Row140937
local instance : Fact (Nat.Prime 528799) := ⟨Elkies28.K28Q065.datum194.prime⟩
noncomputable def split : SplitData 528799 where
  t0 := Elkies28.K28Q065.datum194.translatedRoot
  t1 := Elkies28.K28Q065.datum195.translatedRoot
  t2 := Elkies28.K28Q065.datum196.translatedRoot
  exponent := Elkies28.K28Q065.datum194.exponent
  root0 := Elkies28.K28Q065.datum194.root
  root1 := Elkies28.K28Q065.datum195.root
  root2 := Elkies28.K28Q065.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43611, by decide⟩ ⟨43612, by decide⟩ ⟨43613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140937) = [(43611, 2), (43612, 2), (43613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum194 (mem218 Elkies28.K28Q065.datum194 hm0) ⟨43611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum195 (mem218 Elkies28.K28Q065.datum195 hm1) ⟨43612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum196 (mem218 Elkies28.K28Q065.datum196 hm2) ⟨43613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140937

namespace Row140938
local instance : Fact (Nat.Prime 528823) := ⟨Elkies28.K28Q065.datum198.prime⟩
noncomputable def split : SplitData 528823 where
  t0 := Elkies28.K28Q065.datum198.translatedRoot
  t1 := Elkies28.K28Q065.datum199.translatedRoot
  t2 := Elkies28.K28Q065.datum200.translatedRoot
  exponent := Elkies28.K28Q065.datum198.exponent
  root0 := Elkies28.K28Q065.datum198.root
  root1 := Elkies28.K28Q065.datum199.root
  root2 := Elkies28.K28Q065.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43615, by decide⟩ ⟨43616, by decide⟩ ⟨43617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140938) = [(43615, 2), (43616, 2), (43617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum198 (mem218 Elkies28.K28Q065.datum198 hm0) ⟨43615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum199 (mem218 Elkies28.K28Q065.datum199 hm1) ⟨43616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum200 (mem218 Elkies28.K28Q065.datum200 hm2) ⟨43617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140938

namespace Row140939
local instance : Fact (Nat.Prime 529003) := ⟨Elkies28.K28Q065.datum208.prime⟩
noncomputable def split : SplitData 529003 where
  t0 := Elkies28.K28Q065.datum208.translatedRoot
  t1 := Elkies28.K28Q065.datum209.translatedRoot
  t2 := Elkies28.K28Q065.datum210.translatedRoot
  exponent := Elkies28.K28Q065.datum208.exponent
  root0 := Elkies28.K28Q065.datum208.root
  root1 := Elkies28.K28Q065.datum209.root
  root2 := Elkies28.K28Q065.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43625, by decide⟩ ⟨43626, by decide⟩ ⟨43627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140939) = [(43625, 2), (43626, 2), (43627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum208 (mem218 Elkies28.K28Q065.datum208 hm0) ⟨43625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum209 (mem218 Elkies28.K28Q065.datum209 hm1) ⟨43626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum210 (mem218 Elkies28.K28Q065.datum210 hm2) ⟨43627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140939

namespace Row140940
local instance : Fact (Nat.Prime 529007) := ⟨Elkies28.K28Q065.datum211.prime⟩
noncomputable def split : SplitData 529007 where
  t0 := Elkies28.K28Q065.datum211.translatedRoot
  t1 := Elkies28.K28Q065.datum212.translatedRoot
  t2 := Elkies28.K28Q065.datum213.translatedRoot
  exponent := Elkies28.K28Q065.datum211.exponent
  root0 := Elkies28.K28Q065.datum211.root
  root1 := Elkies28.K28Q065.datum212.root
  root2 := Elkies28.K28Q065.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43628, by decide⟩ ⟨43629, by decide⟩ ⟨43630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140940) = [(43628, 2), (43629, 2), (43630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum211 (mem218 Elkies28.K28Q065.datum211 hm0) ⟨43628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum212 (mem218 Elkies28.K28Q065.datum212 hm1) ⟨43629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum213 (mem218 Elkies28.K28Q065.datum213 hm2) ⟨43630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140940

namespace Row140941
local instance : Fact (Nat.Prime 529049) := ⟨Elkies28.K28Q065.datum215.prime⟩
noncomputable def split : SplitData 529049 where
  t0 := Elkies28.K28Q065.datum215.translatedRoot
  t1 := Elkies28.K28Q065.datum216.translatedRoot
  t2 := Elkies28.K28Q065.datum217.translatedRoot
  exponent := Elkies28.K28Q065.datum215.exponent
  root0 := Elkies28.K28Q065.datum215.root
  root1 := Elkies28.K28Q065.datum216.root
  root2 := Elkies28.K28Q065.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43632, by decide⟩ ⟨43633, by decide⟩ ⟨43634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140941) = [(43632, 2), (43633, 2), (43634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum215 (mem218 Elkies28.K28Q065.datum215 hm0) ⟨43632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum216 (mem218 Elkies28.K28Q065.datum216 hm1) ⟨43633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum217 (mem218 Elkies28.K28Q065.datum217 hm2) ⟨43634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140941

namespace Row140942
local instance : Fact (Nat.Prime 529051) := ⟨Elkies28.K28Q065.datum218.prime⟩
noncomputable def split : SplitData 529051 where
  t0 := Elkies28.K28Q065.datum218.translatedRoot
  t1 := Elkies28.K28Q065.datum219.translatedRoot
  t2 := Elkies28.K28Q065.datum220.translatedRoot
  exponent := Elkies28.K28Q065.datum218.exponent
  root0 := Elkies28.K28Q065.datum218.root
  root1 := Elkies28.K28Q065.datum219.root
  root2 := Elkies28.K28Q065.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43635, by decide⟩ ⟨43636, by decide⟩ ⟨43637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140942) = [(43635, 2), (43636, 2), (43637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum218 (mem218 Elkies28.K28Q065.datum218 hm0) ⟨43635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum219 (mem218 Elkies28.K28Q065.datum219 hm1) ⟨43636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum220 (mem218 Elkies28.K28Q065.datum220 hm2) ⟨43637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140942

namespace Row140943
local instance : Fact (Nat.Prime 529181) := ⟨Elkies28.K28Q065.datum227.prime⟩
noncomputable def split : SplitData 529181 where
  t0 := Elkies28.K28Q065.datum227.translatedRoot
  t1 := Elkies28.K28Q065.datum228.translatedRoot
  t2 := Elkies28.K28Q065.datum229.translatedRoot
  exponent := Elkies28.K28Q065.datum227.exponent
  root0 := Elkies28.K28Q065.datum227.root
  root1 := Elkies28.K28Q065.datum228.root
  root2 := Elkies28.K28Q065.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43644, by decide⟩ ⟨43645, by decide⟩ ⟨43646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140943) = [(43644, 2), (43645, 2), (43646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum227 (mem218 Elkies28.K28Q065.datum227 hm0) ⟨43644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum228 (mem218 Elkies28.K28Q065.datum228 hm1) ⟨43645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum229 (mem218 Elkies28.K28Q065.datum229 hm2) ⟨43646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140943

namespace Row140944
local instance : Fact (Nat.Prime 529489) := ⟨Elkies28.K28Q065.datum243.prime⟩
noncomputable def split : SplitData 529489 where
  t0 := Elkies28.K28Q065.datum243.translatedRoot
  t1 := Elkies28.K28Q065.datum244.translatedRoot
  t2 := Elkies28.K28Q065.datum245.translatedRoot
  exponent := Elkies28.K28Q065.datum243.exponent
  root0 := Elkies28.K28Q065.datum243.root
  root1 := Elkies28.K28Q065.datum244.root
  root2 := Elkies28.K28Q065.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43660, by decide⟩ ⟨43661, by decide⟩ ⟨43662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140944) = [(43660, 2), (43661, 2), (43662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum243 (mem218 Elkies28.K28Q065.datum243 hm0) ⟨43660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum244 (mem218 Elkies28.K28Q065.datum244 hm1) ⟨43661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum245 (mem218 Elkies28.K28Q065.datum245 hm2) ⟨43662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140944

namespace Row140945
local instance : Fact (Nat.Prime 529517) := ⟨Elkies28.K28Q065.datum247.prime⟩
noncomputable def split : SplitData 529517 where
  t0 := Elkies28.K28Q065.datum247.translatedRoot
  t1 := Elkies28.K28Q065.datum248.translatedRoot
  t2 := Elkies28.K28Q065.datum249.translatedRoot
  exponent := Elkies28.K28Q065.datum247.exponent
  root0 := Elkies28.K28Q065.datum247.root
  root1 := Elkies28.K28Q065.datum248.root
  root2 := Elkies28.K28Q065.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43664, by decide⟩ ⟨43665, by decide⟩ ⟨43666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140945) = [(43664, 2), (43665, 2), (43666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum247 (mem218 Elkies28.K28Q065.datum247 hm0) ⟨43664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum248 (mem218 Elkies28.K28Q065.datum248 hm1) ⟨43665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum249 (mem218 Elkies28.K28Q065.datum249 hm2) ⟨43666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140945

namespace Row140946
local instance : Fact (Nat.Prime 529649) := ⟨Elkies28.K28Q065.datum252.prime⟩
noncomputable def split : SplitData 529649 where
  t0 := Elkies28.K28Q065.datum252.translatedRoot
  t1 := Elkies28.K28Q065.datum253.translatedRoot
  t2 := Elkies28.K28Q065.datum254.translatedRoot
  exponent := Elkies28.K28Q065.datum252.exponent
  root0 := Elkies28.K28Q065.datum252.root
  root1 := Elkies28.K28Q065.datum253.root
  root2 := Elkies28.K28Q065.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43669, by decide⟩ ⟨43670, by decide⟩ ⟨43671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140946) = [(43669, 2), (43670, 2), (43671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum252 (mem218 Elkies28.K28Q065.datum252 hm0) ⟨43669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum253 (mem218 Elkies28.K28Q065.datum253 hm1) ⟨43670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum254 (mem218 Elkies28.K28Q065.datum254 hm2) ⟨43671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140946

namespace Row140947
local instance : Fact (Nat.Prime 529673) := ⟨Elkies28.K28Q065.datum256.prime⟩
noncomputable def split : SplitData 529673 where
  t0 := Elkies28.K28Q065.datum256.translatedRoot
  t1 := Elkies28.K28Q065.datum257.translatedRoot
  t2 := Elkies28.K28Q065.datum258.translatedRoot
  exponent := Elkies28.K28Q065.datum256.exponent
  root0 := Elkies28.K28Q065.datum256.root
  root1 := Elkies28.K28Q065.datum257.root
  root2 := Elkies28.K28Q065.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43673, by decide⟩ ⟨43674, by decide⟩ ⟨43675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140947) = [(43673, 2), (43674, 2), (43675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum256 (mem218 Elkies28.K28Q065.datum256 hm0) ⟨43673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum257 (mem218 Elkies28.K28Q065.datum257 hm1) ⟨43674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum258 (mem218 Elkies28.K28Q065.datum258 hm2) ⟨43675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140947

def part000 : List (Fin 149155) := [rowFin 140848, rowFin 140849, rowFin 140850, rowFin 140851, rowFin 140852, rowFin 140853, rowFin 140854, rowFin 140855, rowFin 140856, rowFin 140857]

def part001 : List (Fin 149155) := [rowFin 140858, rowFin 140859, rowFin 140860, rowFin 140861, rowFin 140862, rowFin 140863, rowFin 140864, rowFin 140865, rowFin 140866, rowFin 140867]

def part002 : List (Fin 149155) := [rowFin 140868, rowFin 140869, rowFin 140870, rowFin 140871, rowFin 140872, rowFin 140873, rowFin 140874, rowFin 140875, rowFin 140876, rowFin 140877]

def part003 : List (Fin 149155) := [rowFin 140878, rowFin 140879, rowFin 140880, rowFin 140881, rowFin 140882, rowFin 140883, rowFin 140884, rowFin 140885, rowFin 140886, rowFin 140887]

def part004 : List (Fin 149155) := [rowFin 140888, rowFin 140889, rowFin 140890, rowFin 140891, rowFin 140892, rowFin 140893, rowFin 140894, rowFin 140895, rowFin 140896, rowFin 140897]

def part005 : List (Fin 149155) := [rowFin 140898, rowFin 140899, rowFin 140900, rowFin 140901, rowFin 140902, rowFin 140903, rowFin 140904, rowFin 140905, rowFin 140906, rowFin 140907]

def part006 : List (Fin 149155) := [rowFin 140908, rowFin 140909, rowFin 140910, rowFin 140911, rowFin 140912, rowFin 140913, rowFin 140914, rowFin 140915, rowFin 140916, rowFin 140917]

def part007 : List (Fin 149155) := [rowFin 140918, rowFin 140919, rowFin 140920, rowFin 140921, rowFin 140922, rowFin 140923, rowFin 140924, rowFin 140925, rowFin 140926, rowFin 140927]

def part008 : List (Fin 149155) := [rowFin 140928, rowFin 140929, rowFin 140930, rowFin 140931, rowFin 140932, rowFin 140933, rowFin 140934, rowFin 140935, rowFin 140936, rowFin 140937]

def part009 : List (Fin 149155) := [rowFin 140938, rowFin 140939, rowFin 140940, rowFin 140941, rowFin 140942, rowFin 140943, rowFin 140944, rowFin 140945, rowFin 140946, rowFin 140947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140848.done (And.intro Row140849.done (And.intro Row140850.done (And.intro Row140851.done (And.intro Row140852.done (And.intro Row140853.done (And.intro Row140854.done (And.intro Row140855.done (And.intro Row140856.done (Row140857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140858.done (And.intro Row140859.done (And.intro Row140860.done (And.intro Row140861.done (And.intro Row140862.done (And.intro Row140863.done (And.intro Row140864.done (And.intro Row140865.done (And.intro Row140866.done (Row140867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140868.done (And.intro Row140869.done (And.intro Row140870.done (And.intro Row140871.done (And.intro Row140872.done (And.intro Row140873.done (And.intro Row140874.done (And.intro Row140875.done (And.intro Row140876.done (Row140877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140878.done (And.intro Row140879.done (And.intro Row140880.done (And.intro Row140881.done (And.intro Row140882.done (And.intro Row140883.done (And.intro Row140884.done (And.intro Row140885.done (And.intro Row140886.done (Row140887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140888.done (And.intro Row140889.done (And.intro Row140890.done (And.intro Row140891.done (And.intro Row140892.done (And.intro Row140893.done (And.intro Row140894.done (And.intro Row140895.done (And.intro Row140896.done (Row140897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140898.done (And.intro Row140899.done (And.intro Row140900.done (And.intro Row140901.done (And.intro Row140902.done (And.intro Row140903.done (And.intro Row140904.done (And.intro Row140905.done (And.intro Row140906.done (Row140907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140908.done (And.intro Row140909.done (And.intro Row140910.done (And.intro Row140911.done (And.intro Row140912.done (And.intro Row140913.done (And.intro Row140914.done (And.intro Row140915.done (And.intro Row140916.done (Row140917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140918.done (And.intro Row140919.done (And.intro Row140920.done (And.intro Row140921.done (And.intro Row140922.done (And.intro Row140923.done (And.intro Row140924.done (And.intro Row140925.done (And.intro Row140926.done (Row140927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140928.done (And.intro Row140929.done (And.intro Row140930.done (And.intro Row140931.done (And.intro Row140932.done (And.intro Row140933.done (And.intro Row140934.done (And.intro Row140935.done (And.intro Row140936.done (Row140937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140938.done (And.intro Row140939.done (And.intro Row140940.done (And.intro Row140941.done (And.intro Row140942.done (And.intro Row140943.done (And.intro Row140944.done (And.intro Row140945.done (And.intro Row140946.done (Row140947.done)))))))))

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
end Elkies28.ScalarShards.G073
