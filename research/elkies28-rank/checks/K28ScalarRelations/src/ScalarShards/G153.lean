import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z043
import roots.K28Z044

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G153
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem455 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C455.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))

private lemma mem456 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C456.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))

private lemma mem457 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C457.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem458 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C458.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

namespace Row148848
local instance : Fact (Nat.Prime 1176949) := ⟨Elkies28.K28Z043.datum683.prime⟩
noncomputable def split : SplitData 1176949 where
  t0 := Elkies28.K28Z043.datum683.translatedRoot
  t1 := Elkies28.K28Z043.datum684.translatedRoot
  t2 := Elkies28.K28Z043.datum685.translatedRoot
  exponent := Elkies28.K28Z043.datum683.exponent
  root0 := Elkies28.K28Z043.datum683.root
  root1 := Elkies28.K28Z043.datum684.root
  root2 := Elkies28.K28Z043.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91100, by decide⟩ ⟨91101, by decide⟩ ⟨91102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148848) = [(91100, 2), (91101, 2), (91102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum683 (mem455 Elkies28.K28Z043.datum683 hm0) ⟨91100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum684 (mem455 Elkies28.K28Z043.datum684 hm1) ⟨91101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum685 (mem455 Elkies28.K28Z043.datum685 hm2) ⟨91102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148848

namespace Row148849
local instance : Fact (Nat.Prime 1176983) := ⟨Elkies28.K28Z043.datum686.prime⟩
noncomputable def split : SplitData 1176983 where
  t0 := Elkies28.K28Z043.datum686.translatedRoot
  t1 := Elkies28.K28Z043.datum687.translatedRoot
  t2 := Elkies28.K28Z043.datum688.translatedRoot
  exponent := Elkies28.K28Z043.datum686.exponent
  root0 := Elkies28.K28Z043.datum686.root
  root1 := Elkies28.K28Z043.datum687.root
  root2 := Elkies28.K28Z043.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91103, by decide⟩ ⟨91104, by decide⟩ ⟨91105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148849) = [(91103, 2), (91104, 2), (91105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum686 (mem455 Elkies28.K28Z043.datum686 hm0) ⟨91103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum687 (mem455 Elkies28.K28Z043.datum687 hm1) ⟨91104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum688 (mem455 Elkies28.K28Z043.datum688 hm2) ⟨91105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148849

namespace Row148850
local instance : Fact (Nat.Prime 1177093) := ⟨Elkies28.K28Z043.datum691.prime⟩
noncomputable def split : SplitData 1177093 where
  t0 := Elkies28.K28Z043.datum691.translatedRoot
  t1 := Elkies28.K28Z043.datum692.translatedRoot
  t2 := Elkies28.K28Z043.datum693.translatedRoot
  exponent := Elkies28.K28Z043.datum691.exponent
  root0 := Elkies28.K28Z043.datum691.root
  root1 := Elkies28.K28Z043.datum692.root
  root2 := Elkies28.K28Z043.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91108, by decide⟩ ⟨91109, by decide⟩ ⟨91110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148850) = [(91108, 2), (91109, 2), (91110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum691 (mem455 Elkies28.K28Z043.datum691 hm0) ⟨91108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum692 (mem455 Elkies28.K28Z043.datum692 hm1) ⟨91109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum693 (mem455 Elkies28.K28Z043.datum693 hm2) ⟨91110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148850

namespace Row148851
local instance : Fact (Nat.Prime 1177129) := ⟨Elkies28.K28Z043.datum695.prime⟩
noncomputable def split : SplitData 1177129 where
  t0 := Elkies28.K28Z043.datum695.translatedRoot
  t1 := Elkies28.K28Z043.datum696.translatedRoot
  t2 := Elkies28.K28Z043.datum697.translatedRoot
  exponent := Elkies28.K28Z043.datum695.exponent
  root0 := Elkies28.K28Z043.datum695.root
  root1 := Elkies28.K28Z043.datum696.root
  root2 := Elkies28.K28Z043.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91112, by decide⟩ ⟨91113, by decide⟩ ⟨91114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148851) = [(91112, 2), (91113, 2), (91114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum695 (mem455 Elkies28.K28Z043.datum695 hm0) ⟨91112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum696 (mem455 Elkies28.K28Z043.datum696 hm1) ⟨91113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum697 (mem455 Elkies28.K28Z043.datum697 hm2) ⟨91114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148851

namespace Row148852
local instance : Fact (Nat.Prime 1177157) := ⟨Elkies28.K28Z043.datum699.prime⟩
noncomputable def split : SplitData 1177157 where
  t0 := Elkies28.K28Z043.datum699.translatedRoot
  t1 := Elkies28.K28Z043.datum700.translatedRoot
  t2 := Elkies28.K28Z043.datum701.translatedRoot
  exponent := Elkies28.K28Z043.datum699.exponent
  root0 := Elkies28.K28Z043.datum699.root
  root1 := Elkies28.K28Z043.datum700.root
  root2 := Elkies28.K28Z043.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91116, by decide⟩ ⟨91117, by decide⟩ ⟨91118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148852) = [(91116, 2), (91117, 2), (91118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum699 (mem455 Elkies28.K28Z043.datum699 hm0) ⟨91116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum700 (mem455 Elkies28.K28Z043.datum700 hm1) ⟨91117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum701 (mem455 Elkies28.K28Z043.datum701 hm2) ⟨91118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148852

namespace Row148853
local instance : Fact (Nat.Prime 1177207) := ⟨Elkies28.K28Z043.datum704.prime⟩
noncomputable def split : SplitData 1177207 where
  t0 := Elkies28.K28Z043.datum704.translatedRoot
  t1 := Elkies28.K28Z043.datum705.translatedRoot
  t2 := Elkies28.K28Z043.datum706.translatedRoot
  exponent := Elkies28.K28Z043.datum704.exponent
  root0 := Elkies28.K28Z043.datum704.root
  root1 := Elkies28.K28Z043.datum705.root
  root2 := Elkies28.K28Z043.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91121, by decide⟩ ⟨91122, by decide⟩ ⟨91123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148853) = [(91121, 2), (91122, 2), (91123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum704 (mem455 Elkies28.K28Z043.datum704 hm0) ⟨91121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum705 (mem455 Elkies28.K28Z043.datum705 hm1) ⟨91122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum706 (mem455 Elkies28.K28Z043.datum706 hm2) ⟨91123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148853

namespace Row148854
local instance : Fact (Nat.Prime 1177331) := ⟨Elkies28.K28Z043.datum711.prime⟩
noncomputable def split : SplitData 1177331 where
  t0 := Elkies28.K28Z043.datum711.translatedRoot
  t1 := Elkies28.K28Z043.datum712.translatedRoot
  t2 := Elkies28.K28Z043.datum713.translatedRoot
  exponent := Elkies28.K28Z043.datum711.exponent
  root0 := Elkies28.K28Z043.datum711.root
  root1 := Elkies28.K28Z043.datum712.root
  root2 := Elkies28.K28Z043.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91128, by decide⟩ ⟨91129, by decide⟩ ⟨91130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148854) = [(91128, 2), (91129, 2), (91130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum711 (mem455 Elkies28.K28Z043.datum711 hm0) ⟨91128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum712 (mem455 Elkies28.K28Z043.datum712 hm1) ⟨91129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum713 (mem455 Elkies28.K28Z043.datum713 hm2) ⟨91130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148854

namespace Row148855
local instance : Fact (Nat.Prime 1177427) := ⟨Elkies28.K28Z043.datum714.prime⟩
noncomputable def split : SplitData 1177427 where
  t0 := Elkies28.K28Z043.datum714.translatedRoot
  t1 := Elkies28.K28Z043.datum715.translatedRoot
  t2 := Elkies28.K28Z043.datum716.translatedRoot
  exponent := Elkies28.K28Z043.datum714.exponent
  root0 := Elkies28.K28Z043.datum714.root
  root1 := Elkies28.K28Z043.datum715.root
  root2 := Elkies28.K28Z043.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91131, by decide⟩ ⟨91132, by decide⟩ ⟨91133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148855) = [(91131, 2), (91132, 2), (91133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum714 (mem455 Elkies28.K28Z043.datum714 hm0) ⟨91131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum715 (mem455 Elkies28.K28Z043.datum715 hm1) ⟨91132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum716 (mem455 Elkies28.K28Z043.datum716 hm2) ⟨91133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148855

namespace Row148856
local instance : Fact (Nat.Prime 1177447) := ⟨Elkies28.K28Z043.datum718.prime⟩
noncomputable def split : SplitData 1177447 where
  t0 := Elkies28.K28Z043.datum718.translatedRoot
  t1 := Elkies28.K28Z043.datum719.translatedRoot
  t2 := Elkies28.K28Z043.datum720.translatedRoot
  exponent := Elkies28.K28Z043.datum718.exponent
  root0 := Elkies28.K28Z043.datum718.root
  root1 := Elkies28.K28Z043.datum719.root
  root2 := Elkies28.K28Z043.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91135, by decide⟩ ⟨91136, by decide⟩ ⟨91137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148856) = [(91135, 2), (91136, 2), (91137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum718 (mem455 Elkies28.K28Z043.datum718 hm0) ⟨91135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum719 (mem455 Elkies28.K28Z043.datum719 hm1) ⟨91136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum720 (mem455 Elkies28.K28Z043.datum720 hm2) ⟨91137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148856

namespace Row148857
local instance : Fact (Nat.Prime 1177513) := ⟨Elkies28.K28Z043.datum726.prime⟩
noncomputable def split : SplitData 1177513 where
  t0 := Elkies28.K28Z043.datum726.translatedRoot
  t1 := Elkies28.K28Z043.datum727.translatedRoot
  t2 := Elkies28.K28Z043.datum728.translatedRoot
  exponent := Elkies28.K28Z043.datum726.exponent
  root0 := Elkies28.K28Z043.datum726.root
  root1 := Elkies28.K28Z043.datum727.root
  root2 := Elkies28.K28Z043.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91143, by decide⟩ ⟨91144, by decide⟩ ⟨91145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148857) = [(91143, 2), (91144, 2), (91145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum726 (mem455 Elkies28.K28Z043.datum726 hm0) ⟨91143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum727 (mem455 Elkies28.K28Z043.datum727 hm1) ⟨91144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum728 (mem455 Elkies28.K28Z043.datum728 hm2) ⟨91145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148857

namespace Row148858
local instance : Fact (Nat.Prime 1177529) := ⟨Elkies28.K28Z043.datum729.prime⟩
noncomputable def split : SplitData 1177529 where
  t0 := Elkies28.K28Z043.datum729.translatedRoot
  t1 := Elkies28.K28Z043.datum730.translatedRoot
  t2 := Elkies28.K28Z043.datum731.translatedRoot
  exponent := Elkies28.K28Z043.datum729.exponent
  root0 := Elkies28.K28Z043.datum729.root
  root1 := Elkies28.K28Z043.datum730.root
  root2 := Elkies28.K28Z043.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91146, by decide⟩ ⟨91147, by decide⟩ ⟨91148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148858) = [(91146, 2), (91147, 2), (91148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum729 (mem455 Elkies28.K28Z043.datum729 hm0) ⟨91146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum730 (mem455 Elkies28.K28Z043.datum730 hm1) ⟨91147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum731 (mem455 Elkies28.K28Z043.datum731 hm2) ⟨91148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148858

namespace Row148859
local instance : Fact (Nat.Prime 1177621) := ⟨Elkies28.K28Z043.datum734.prime⟩
noncomputable def split : SplitData 1177621 where
  t0 := Elkies28.K28Z043.datum734.translatedRoot
  t1 := Elkies28.K28Z043.datum735.translatedRoot
  t2 := Elkies28.K28Z043.datum736.translatedRoot
  exponent := Elkies28.K28Z043.datum734.exponent
  root0 := Elkies28.K28Z043.datum734.root
  root1 := Elkies28.K28Z043.datum735.root
  root2 := Elkies28.K28Z043.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91151, by decide⟩ ⟨91152, by decide⟩ ⟨91153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148859) = [(91151, 2), (91152, 2), (91153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum734 (mem455 Elkies28.K28Z043.datum734 hm0) ⟨91151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum735 (mem455 Elkies28.K28Z043.datum735 hm1) ⟨91152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum736 (mem455 Elkies28.K28Z043.datum736 hm2) ⟨91153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148859

namespace Row148860
local instance : Fact (Nat.Prime 1177751) := ⟨Elkies28.K28Z043.datum741.prime⟩
noncomputable def split : SplitData 1177751 where
  t0 := Elkies28.K28Z043.datum741.translatedRoot
  t1 := Elkies28.K28Z043.datum742.translatedRoot
  t2 := Elkies28.K28Z043.datum743.translatedRoot
  exponent := Elkies28.K28Z043.datum741.exponent
  root0 := Elkies28.K28Z043.datum741.root
  root1 := Elkies28.K28Z043.datum742.root
  root2 := Elkies28.K28Z043.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91158, by decide⟩ ⟨91159, by decide⟩ ⟨91160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148860) = [(91158, 2), (91159, 2), (91160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum741 (mem455 Elkies28.K28Z043.datum741 hm0) ⟨91158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum742 (mem455 Elkies28.K28Z043.datum742 hm1) ⟨91159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum743 (mem455 Elkies28.K28Z043.datum743 hm2) ⟨91160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148860

namespace Row148861
local instance : Fact (Nat.Prime 1177763) := ⟨Elkies28.K28Z043.datum744.prime⟩
noncomputable def split : SplitData 1177763 where
  t0 := Elkies28.K28Z043.datum744.translatedRoot
  t1 := Elkies28.K28Z043.datum745.translatedRoot
  t2 := Elkies28.K28Z043.datum746.translatedRoot
  exponent := Elkies28.K28Z043.datum744.exponent
  root0 := Elkies28.K28Z043.datum744.root
  root1 := Elkies28.K28Z043.datum745.root
  root2 := Elkies28.K28Z043.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91161, by decide⟩ ⟨91162, by decide⟩ ⟨91163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148861) = [(91161, 2), (91162, 2), (91163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum744 (mem455 Elkies28.K28Z043.datum744 hm0) ⟨91161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum745 (mem455 Elkies28.K28Z043.datum745 hm1) ⟨91162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum746 (mem455 Elkies28.K28Z043.datum746 hm2) ⟨91163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148861

namespace Row148862
local instance : Fact (Nat.Prime 1177801) := ⟨Elkies28.K28Z043.datum748.prime⟩
noncomputable def split : SplitData 1177801 where
  t0 := Elkies28.K28Z043.datum748.translatedRoot
  t1 := Elkies28.K28Z043.datum749.translatedRoot
  t2 := Elkies28.K28Z043.datum750.translatedRoot
  exponent := Elkies28.K28Z043.datum748.exponent
  root0 := Elkies28.K28Z043.datum748.root
  root1 := Elkies28.K28Z043.datum749.root
  root2 := Elkies28.K28Z043.datum750.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91165, by decide⟩ ⟨91166, by decide⟩ ⟨91167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148862) = [(91165, 2), (91166, 2), (91167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum748 (mem455 Elkies28.K28Z043.datum748 hm0) ⟨91165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum749 (mem455 Elkies28.K28Z043.datum749 hm1) ⟨91166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum750 (mem455 Elkies28.K28Z043.datum750 hm2) ⟨91167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148862

namespace Row148863
local instance : Fact (Nat.Prime 1178039) := ⟨Elkies28.K28Z043.datum759.prime⟩
noncomputable def split : SplitData 1178039 where
  t0 := Elkies28.K28Z043.datum759.translatedRoot
  t1 := Elkies28.K28Z043.datum760.translatedRoot
  t2 := Elkies28.K28Z043.datum761.translatedRoot
  exponent := Elkies28.K28Z043.datum759.exponent
  root0 := Elkies28.K28Z043.datum759.root
  root1 := Elkies28.K28Z043.datum760.root
  root2 := Elkies28.K28Z043.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91176, by decide⟩ ⟨91177, by decide⟩ ⟨91178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148863) = [(91176, 2), (91177, 2), (91178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum759 (mem455 Elkies28.K28Z043.datum759 hm0) ⟨91176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum760 (mem455 Elkies28.K28Z043.datum760 hm1) ⟨91177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum761 (mem455 Elkies28.K28Z043.datum761 hm2) ⟨91178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148863

namespace Row148864
local instance : Fact (Nat.Prime 1178087) := ⟨Elkies28.K28Z043.datum763.prime⟩
noncomputable def split : SplitData 1178087 where
  t0 := Elkies28.K28Z043.datum763.translatedRoot
  t1 := Elkies28.K28Z043.datum764.translatedRoot
  t2 := Elkies28.K28Z043.datum765.translatedRoot
  exponent := Elkies28.K28Z043.datum763.exponent
  root0 := Elkies28.K28Z043.datum763.root
  root1 := Elkies28.K28Z043.datum764.root
  root2 := Elkies28.K28Z043.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91180, by decide⟩ ⟨91181, by decide⟩ ⟨91182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148864) = [(91180, 2), (91181, 2), (91182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum763 (mem455 Elkies28.K28Z043.datum763 hm0) ⟨91180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum764 (mem455 Elkies28.K28Z043.datum764 hm1) ⟨91181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum765 (mem455 Elkies28.K28Z043.datum765 hm2) ⟨91182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148864

namespace Row148865
local instance : Fact (Nat.Prime 1178167) := ⟨Elkies28.K28Z043.datum771.prime⟩
noncomputable def split : SplitData 1178167 where
  t0 := Elkies28.K28Z043.datum771.translatedRoot
  t1 := Elkies28.K28Z043.datum772.translatedRoot
  t2 := Elkies28.K28Z043.datum773.translatedRoot
  exponent := Elkies28.K28Z043.datum771.exponent
  root0 := Elkies28.K28Z043.datum771.root
  root1 := Elkies28.K28Z043.datum772.root
  root2 := Elkies28.K28Z043.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91188, by decide⟩ ⟨91189, by decide⟩ ⟨91190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148865) = [(91188, 2), (91189, 2), (91190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum771 (mem455 Elkies28.K28Z043.datum771 hm0) ⟨91188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum772 (mem455 Elkies28.K28Z043.datum772 hm1) ⟨91189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum773 (mem455 Elkies28.K28Z043.datum773 hm2) ⟨91190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148865

namespace Row148866
local instance : Fact (Nat.Prime 1178207) := ⟨Elkies28.K28Z043.datum778.prime⟩
noncomputable def split : SplitData 1178207 where
  t0 := Elkies28.K28Z043.datum778.translatedRoot
  t1 := Elkies28.K28Z043.datum779.translatedRoot
  t2 := Elkies28.K28Z043.datum780.translatedRoot
  exponent := Elkies28.K28Z043.datum778.exponent
  root0 := Elkies28.K28Z043.datum778.root
  root1 := Elkies28.K28Z043.datum779.root
  root2 := Elkies28.K28Z043.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91195, by decide⟩ ⟨91196, by decide⟩ ⟨91197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148866) = [(91195, 2), (91196, 2), (91197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum778 (mem455 Elkies28.K28Z043.datum778 hm0) ⟨91195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum779 (mem455 Elkies28.K28Z043.datum779 hm1) ⟨91196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum780 (mem455 Elkies28.K28Z043.datum780 hm2) ⟨91197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148866

namespace Row148867
local instance : Fact (Nat.Prime 1178227) := ⟨Elkies28.K28Z043.datum782.prime⟩
noncomputable def split : SplitData 1178227 where
  t0 := Elkies28.K28Z043.datum782.translatedRoot
  t1 := Elkies28.K28Z043.datum783.translatedRoot
  t2 := Elkies28.K28Z043.datum784.translatedRoot
  exponent := Elkies28.K28Z043.datum782.exponent
  root0 := Elkies28.K28Z043.datum782.root
  root1 := Elkies28.K28Z043.datum783.root
  root2 := Elkies28.K28Z043.datum784.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91199, by decide⟩ ⟨91200, by decide⟩ ⟨91201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148867) = [(91199, 2), (91200, 2), (91201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum782 (mem455 Elkies28.K28Z043.datum782 hm0) ⟨91199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum783 (mem456 Elkies28.K28Z043.datum783 hm1) ⟨91200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum784 (mem456 Elkies28.K28Z043.datum784 hm2) ⟨91201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148867

namespace Row148868
local instance : Fact (Nat.Prime 1178297) := ⟨Elkies28.K28Z043.datum789.prime⟩
noncomputable def split : SplitData 1178297 where
  t0 := Elkies28.K28Z043.datum789.translatedRoot
  t1 := Elkies28.K28Z043.datum790.translatedRoot
  t2 := Elkies28.K28Z043.datum791.translatedRoot
  exponent := Elkies28.K28Z043.datum789.exponent
  root0 := Elkies28.K28Z043.datum789.root
  root1 := Elkies28.K28Z043.datum790.root
  root2 := Elkies28.K28Z043.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91206, by decide⟩ ⟨91207, by decide⟩ ⟨91208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148868) = [(91206, 2), (91207, 2), (91208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum789 (mem456 Elkies28.K28Z043.datum789 hm0) ⟨91206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum790 (mem456 Elkies28.K28Z043.datum790 hm1) ⟨91207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum791 (mem456 Elkies28.K28Z043.datum791 hm2) ⟨91208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148868

namespace Row148869
local instance : Fact (Nat.Prime 1178371) := ⟨Elkies28.K28Z043.datum794.prime⟩
noncomputable def split : SplitData 1178371 where
  t0 := Elkies28.K28Z043.datum794.translatedRoot
  t1 := Elkies28.K28Z043.datum795.translatedRoot
  t2 := Elkies28.K28Z043.datum796.translatedRoot
  exponent := Elkies28.K28Z043.datum794.exponent
  root0 := Elkies28.K28Z043.datum794.root
  root1 := Elkies28.K28Z043.datum795.root
  root2 := Elkies28.K28Z043.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91211, by decide⟩ ⟨91212, by decide⟩ ⟨91213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148869) = [(91211, 2), (91212, 2), (91213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum794 (mem456 Elkies28.K28Z043.datum794 hm0) ⟨91211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum795 (mem456 Elkies28.K28Z043.datum795 hm1) ⟨91212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum796 (mem456 Elkies28.K28Z043.datum796 hm2) ⟨91213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148869

namespace Row148870
local instance : Fact (Nat.Prime 1178417) := ⟨Elkies28.K28Z043.datum799.prime⟩
noncomputable def split : SplitData 1178417 where
  t0 := Elkies28.K28Z043.datum799.translatedRoot
  t1 := Elkies28.K28Z043.datum800.translatedRoot
  t2 := Elkies28.K28Z043.datum801.translatedRoot
  exponent := Elkies28.K28Z043.datum799.exponent
  root0 := Elkies28.K28Z043.datum799.root
  root1 := Elkies28.K28Z043.datum800.root
  root2 := Elkies28.K28Z043.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91216, by decide⟩ ⟨91217, by decide⟩ ⟨91218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148870) = [(91216, 2), (91217, 2), (91218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum799 (mem456 Elkies28.K28Z043.datum799 hm0) ⟨91216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum800 (mem456 Elkies28.K28Z043.datum800 hm1) ⟨91217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum801 (mem456 Elkies28.K28Z043.datum801 hm2) ⟨91218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148870

namespace Row148871
local instance : Fact (Nat.Prime 1178479) := ⟨Elkies28.K28Z043.datum804.prime⟩
noncomputable def split : SplitData 1178479 where
  t0 := Elkies28.K28Z043.datum804.translatedRoot
  t1 := Elkies28.K28Z043.datum805.translatedRoot
  t2 := Elkies28.K28Z043.datum806.translatedRoot
  exponent := Elkies28.K28Z043.datum804.exponent
  root0 := Elkies28.K28Z043.datum804.root
  root1 := Elkies28.K28Z043.datum805.root
  root2 := Elkies28.K28Z043.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91221, by decide⟩ ⟨91222, by decide⟩ ⟨91223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148871) = [(91221, 2), (91222, 2), (91223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum804 (mem456 Elkies28.K28Z043.datum804 hm0) ⟨91221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum805 (mem456 Elkies28.K28Z043.datum805 hm1) ⟨91222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum806 (mem456 Elkies28.K28Z043.datum806 hm2) ⟨91223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148871

namespace Row148872
local instance : Fact (Nat.Prime 1178533) := ⟨Elkies28.K28Z043.datum809.prime⟩
noncomputable def split : SplitData 1178533 where
  t0 := Elkies28.K28Z043.datum809.translatedRoot
  t1 := Elkies28.K28Z043.datum810.translatedRoot
  t2 := Elkies28.K28Z043.datum811.translatedRoot
  exponent := Elkies28.K28Z043.datum809.exponent
  root0 := Elkies28.K28Z043.datum809.root
  root1 := Elkies28.K28Z043.datum810.root
  root2 := Elkies28.K28Z043.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91226, by decide⟩ ⟨91227, by decide⟩ ⟨91228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148872) = [(91226, 2), (91227, 2), (91228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum809 (mem456 Elkies28.K28Z043.datum809 hm0) ⟨91226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum810 (mem456 Elkies28.K28Z043.datum810 hm1) ⟨91227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum811 (mem456 Elkies28.K28Z043.datum811 hm2) ⟨91228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148872

namespace Row148873
local instance : Fact (Nat.Prime 1178549) := ⟨Elkies28.K28Z043.datum813.prime⟩
noncomputable def split : SplitData 1178549 where
  t0 := Elkies28.K28Z043.datum813.translatedRoot
  t1 := Elkies28.K28Z043.datum814.translatedRoot
  t2 := Elkies28.K28Z043.datum815.translatedRoot
  exponent := Elkies28.K28Z043.datum813.exponent
  root0 := Elkies28.K28Z043.datum813.root
  root1 := Elkies28.K28Z043.datum814.root
  root2 := Elkies28.K28Z043.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91230, by decide⟩ ⟨91231, by decide⟩ ⟨91232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148873) = [(91230, 2), (91231, 2), (91232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum813 (mem456 Elkies28.K28Z043.datum813 hm0) ⟨91230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum814 (mem456 Elkies28.K28Z043.datum814 hm1) ⟨91231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum815 (mem456 Elkies28.K28Z043.datum815 hm2) ⟨91232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148873

namespace Row148874
local instance : Fact (Nat.Prime 1178609) := ⟨Elkies28.K28Z043.datum817.prime⟩
noncomputable def split : SplitData 1178609 where
  t0 := Elkies28.K28Z043.datum817.translatedRoot
  t1 := Elkies28.K28Z043.datum818.translatedRoot
  t2 := Elkies28.K28Z043.datum819.translatedRoot
  exponent := Elkies28.K28Z043.datum817.exponent
  root0 := Elkies28.K28Z043.datum817.root
  root1 := Elkies28.K28Z043.datum818.root
  root2 := Elkies28.K28Z043.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91234, by decide⟩ ⟨91235, by decide⟩ ⟨91236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148874) = [(91234, 2), (91235, 2), (91236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum817 (mem456 Elkies28.K28Z043.datum817 hm0) ⟨91234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum818 (mem456 Elkies28.K28Z043.datum818 hm1) ⟨91235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum819 (mem456 Elkies28.K28Z043.datum819 hm2) ⟨91236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148874

namespace Row148875
local instance : Fact (Nat.Prime 1178689) := ⟨Elkies28.K28Z043.datum822.prime⟩
noncomputable def split : SplitData 1178689 where
  t0 := Elkies28.K28Z043.datum822.translatedRoot
  t1 := Elkies28.K28Z043.datum823.translatedRoot
  t2 := Elkies28.K28Z043.datum824.translatedRoot
  exponent := Elkies28.K28Z043.datum822.exponent
  root0 := Elkies28.K28Z043.datum822.root
  root1 := Elkies28.K28Z043.datum823.root
  root2 := Elkies28.K28Z043.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91239, by decide⟩ ⟨91240, by decide⟩ ⟨91241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148875) = [(91239, 2), (91240, 2), (91241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum822 (mem456 Elkies28.K28Z043.datum822 hm0) ⟨91239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum823 (mem456 Elkies28.K28Z043.datum823 hm1) ⟨91240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum824 (mem456 Elkies28.K28Z043.datum824 hm2) ⟨91241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148875

namespace Row148876
local instance : Fact (Nat.Prime 1178717) := ⟨Elkies28.K28Z043.datum827.prime⟩
noncomputable def split : SplitData 1178717 where
  t0 := Elkies28.K28Z043.datum827.translatedRoot
  t1 := Elkies28.K28Z043.datum828.translatedRoot
  t2 := Elkies28.K28Z043.datum829.translatedRoot
  exponent := Elkies28.K28Z043.datum827.exponent
  root0 := Elkies28.K28Z043.datum827.root
  root1 := Elkies28.K28Z043.datum828.root
  root2 := Elkies28.K28Z043.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91244, by decide⟩ ⟨91245, by decide⟩ ⟨91246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148876) = [(91244, 2), (91245, 2), (91246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum827 (mem456 Elkies28.K28Z043.datum827 hm0) ⟨91244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum828 (mem456 Elkies28.K28Z043.datum828 hm1) ⟨91245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum829 (mem456 Elkies28.K28Z043.datum829 hm2) ⟨91246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148876

namespace Row148877
local instance : Fact (Nat.Prime 1178719) := ⟨Elkies28.K28Z043.datum830.prime⟩
noncomputable def split : SplitData 1178719 where
  t0 := Elkies28.K28Z043.datum830.translatedRoot
  t1 := Elkies28.K28Z043.datum831.translatedRoot
  t2 := Elkies28.K28Z043.datum832.translatedRoot
  exponent := Elkies28.K28Z043.datum830.exponent
  root0 := Elkies28.K28Z043.datum830.root
  root1 := Elkies28.K28Z043.datum831.root
  root2 := Elkies28.K28Z043.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91247, by decide⟩ ⟨91248, by decide⟩ ⟨91249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148877) = [(91247, 2), (91248, 2), (91249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum830 (mem456 Elkies28.K28Z043.datum830 hm0) ⟨91247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum831 (mem456 Elkies28.K28Z043.datum831 hm1) ⟨91248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum832 (mem456 Elkies28.K28Z043.datum832 hm2) ⟨91249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148877

namespace Row148878
local instance : Fact (Nat.Prime 1178753) := ⟨Elkies28.K28Z043.datum833.prime⟩
noncomputable def split : SplitData 1178753 where
  t0 := Elkies28.K28Z043.datum833.translatedRoot
  t1 := Elkies28.K28Z043.datum834.translatedRoot
  t2 := Elkies28.K28Z043.datum835.translatedRoot
  exponent := Elkies28.K28Z043.datum833.exponent
  root0 := Elkies28.K28Z043.datum833.root
  root1 := Elkies28.K28Z043.datum834.root
  root2 := Elkies28.K28Z043.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91250, by decide⟩ ⟨91251, by decide⟩ ⟨91252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148878) = [(91250, 2), (91251, 2), (91252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum833 (mem456 Elkies28.K28Z043.datum833 hm0) ⟨91250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum834 (mem456 Elkies28.K28Z043.datum834 hm1) ⟨91251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum835 (mem456 Elkies28.K28Z043.datum835 hm2) ⟨91252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148878

namespace Row148879
local instance : Fact (Nat.Prime 1178851) := ⟨Elkies28.K28Z043.datum840.prime⟩
noncomputable def split : SplitData 1178851 where
  t0 := Elkies28.K28Z043.datum840.translatedRoot
  t1 := Elkies28.K28Z043.datum841.translatedRoot
  t2 := Elkies28.K28Z043.datum842.translatedRoot
  exponent := Elkies28.K28Z043.datum840.exponent
  root0 := Elkies28.K28Z043.datum840.root
  root1 := Elkies28.K28Z043.datum841.root
  root2 := Elkies28.K28Z043.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91257, by decide⟩ ⟨91258, by decide⟩ ⟨91259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148879) = [(91257, 2), (91258, 2), (91259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum840 (mem456 Elkies28.K28Z043.datum840 hm0) ⟨91257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum841 (mem456 Elkies28.K28Z043.datum841 hm1) ⟨91258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum842 (mem456 Elkies28.K28Z043.datum842 hm2) ⟨91259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148879

namespace Row148880
local instance : Fact (Nat.Prime 1178981) := ⟨Elkies28.K28Z043.datum850.prime⟩
noncomputable def split : SplitData 1178981 where
  t0 := Elkies28.K28Z043.datum850.translatedRoot
  t1 := Elkies28.K28Z043.datum851.translatedRoot
  t2 := Elkies28.K28Z043.datum852.translatedRoot
  exponent := Elkies28.K28Z043.datum850.exponent
  root0 := Elkies28.K28Z043.datum850.root
  root1 := Elkies28.K28Z043.datum851.root
  root2 := Elkies28.K28Z043.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91267, by decide⟩ ⟨91268, by decide⟩ ⟨91269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148880) = [(91267, 2), (91268, 2), (91269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum850 (mem456 Elkies28.K28Z043.datum850 hm0) ⟨91267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum851 (mem456 Elkies28.K28Z043.datum851 hm1) ⟨91268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum852 (mem456 Elkies28.K28Z043.datum852 hm2) ⟨91269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148880

namespace Row148881
local instance : Fact (Nat.Prime 1179011) := ⟨Elkies28.K28Z043.datum854.prime⟩
noncomputable def split : SplitData 1179011 where
  t0 := Elkies28.K28Z043.datum854.translatedRoot
  t1 := Elkies28.K28Z043.datum855.translatedRoot
  t2 := Elkies28.K28Z043.datum856.translatedRoot
  exponent := Elkies28.K28Z043.datum854.exponent
  root0 := Elkies28.K28Z043.datum854.root
  root1 := Elkies28.K28Z043.datum855.root
  root2 := Elkies28.K28Z043.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91271, by decide⟩ ⟨91272, by decide⟩ ⟨91273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148881) = [(91271, 2), (91272, 2), (91273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum854 (mem456 Elkies28.K28Z043.datum854 hm0) ⟨91271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum855 (mem456 Elkies28.K28Z043.datum855 hm1) ⟨91272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum856 (mem456 Elkies28.K28Z043.datum856 hm2) ⟨91273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148881

namespace Row148882
local instance : Fact (Nat.Prime 1179019) := ⟨Elkies28.K28Z043.datum857.prime⟩
noncomputable def split : SplitData 1179019 where
  t0 := Elkies28.K28Z043.datum857.translatedRoot
  t1 := Elkies28.K28Z043.datum858.translatedRoot
  t2 := Elkies28.K28Z043.datum859.translatedRoot
  exponent := Elkies28.K28Z043.datum857.exponent
  root0 := Elkies28.K28Z043.datum857.root
  root1 := Elkies28.K28Z043.datum858.root
  root2 := Elkies28.K28Z043.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91274, by decide⟩ ⟨91275, by decide⟩ ⟨91276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148882) = [(91274, 2), (91275, 2), (91276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum857 (mem456 Elkies28.K28Z043.datum857 hm0) ⟨91274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum858 (mem456 Elkies28.K28Z043.datum858 hm1) ⟨91275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum859 (mem456 Elkies28.K28Z043.datum859 hm2) ⟨91276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148882

namespace Row148883
local instance : Fact (Nat.Prime 1179281) := ⟨Elkies28.K28Z043.datum865.prime⟩
noncomputable def split : SplitData 1179281 where
  t0 := Elkies28.K28Z043.datum865.translatedRoot
  t1 := Elkies28.K28Z043.datum866.translatedRoot
  t2 := Elkies28.K28Z043.datum867.translatedRoot
  exponent := Elkies28.K28Z043.datum865.exponent
  root0 := Elkies28.K28Z043.datum865.root
  root1 := Elkies28.K28Z043.datum866.root
  root2 := Elkies28.K28Z043.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91282, by decide⟩ ⟨91283, by decide⟩ ⟨91284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148883) = [(91282, 2), (91283, 2), (91284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum865 (mem456 Elkies28.K28Z043.datum865 hm0) ⟨91282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum866 (mem456 Elkies28.K28Z043.datum866 hm1) ⟨91283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum867 (mem456 Elkies28.K28Z043.datum867 hm2) ⟨91284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148883

namespace Row148884
local instance : Fact (Nat.Prime 1179317) := ⟨Elkies28.K28Z043.datum870.prime⟩
noncomputable def split : SplitData 1179317 where
  t0 := Elkies28.K28Z043.datum870.translatedRoot
  t1 := Elkies28.K28Z043.datum871.translatedRoot
  t2 := Elkies28.K28Z043.datum872.translatedRoot
  exponent := Elkies28.K28Z043.datum870.exponent
  root0 := Elkies28.K28Z043.datum870.root
  root1 := Elkies28.K28Z043.datum871.root
  root2 := Elkies28.K28Z043.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91287, by decide⟩ ⟨91288, by decide⟩ ⟨91289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148884) = [(91287, 2), (91288, 2), (91289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum870 (mem456 Elkies28.K28Z043.datum870 hm0) ⟨91287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum871 (mem456 Elkies28.K28Z043.datum871 hm1) ⟨91288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum872 (mem456 Elkies28.K28Z043.datum872 hm2) ⟨91289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148884

namespace Row148885
local instance : Fact (Nat.Prime 1179319) := ⟨Elkies28.K28Z043.datum873.prime⟩
noncomputable def split : SplitData 1179319 where
  t0 := Elkies28.K28Z043.datum873.translatedRoot
  t1 := Elkies28.K28Z043.datum874.translatedRoot
  t2 := Elkies28.K28Z043.datum875.translatedRoot
  exponent := Elkies28.K28Z043.datum873.exponent
  root0 := Elkies28.K28Z043.datum873.root
  root1 := Elkies28.K28Z043.datum874.root
  root2 := Elkies28.K28Z043.datum875.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91290, by decide⟩ ⟨91291, by decide⟩ ⟨91292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148885) = [(91290, 2), (91291, 2), (91292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum873 (mem456 Elkies28.K28Z043.datum873 hm0) ⟨91290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum874 (mem456 Elkies28.K28Z043.datum874 hm1) ⟨91291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum875 (mem456 Elkies28.K28Z043.datum875 hm2) ⟨91292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148885

namespace Row148886
local instance : Fact (Nat.Prime 1179323) := ⟨Elkies28.K28Z043.datum876.prime⟩
noncomputable def split : SplitData 1179323 where
  t0 := Elkies28.K28Z043.datum876.translatedRoot
  t1 := Elkies28.K28Z043.datum877.translatedRoot
  t2 := Elkies28.K28Z043.datum878.translatedRoot
  exponent := Elkies28.K28Z043.datum876.exponent
  root0 := Elkies28.K28Z043.datum876.root
  root1 := Elkies28.K28Z043.datum877.root
  root2 := Elkies28.K28Z043.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91293, by decide⟩ ⟨91294, by decide⟩ ⟨91295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148886) = [(91293, 2), (91294, 2), (91295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum876 (mem456 Elkies28.K28Z043.datum876 hm0) ⟨91293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum877 (mem456 Elkies28.K28Z043.datum877 hm1) ⟨91294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum878 (mem456 Elkies28.K28Z043.datum878 hm2) ⟨91295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148886

namespace Row148887
local instance : Fact (Nat.Prime 1179329) := ⟨Elkies28.K28Z043.datum879.prime⟩
noncomputable def split : SplitData 1179329 where
  t0 := Elkies28.K28Z043.datum879.translatedRoot
  t1 := Elkies28.K28Z043.datum880.translatedRoot
  t2 := Elkies28.K28Z043.datum881.translatedRoot
  exponent := Elkies28.K28Z043.datum879.exponent
  root0 := Elkies28.K28Z043.datum879.root
  root1 := Elkies28.K28Z043.datum880.root
  root2 := Elkies28.K28Z043.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91296, by decide⟩ ⟨91297, by decide⟩ ⟨91298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148887) = [(91296, 2), (91297, 2), (91298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum879 (mem456 Elkies28.K28Z043.datum879 hm0) ⟨91296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum880 (mem456 Elkies28.K28Z043.datum880 hm1) ⟨91297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum881 (mem456 Elkies28.K28Z043.datum881 hm2) ⟨91298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148887

namespace Row148888
local instance : Fact (Nat.Prime 1179383) := ⟨Elkies28.K28Z043.datum882.prime⟩
noncomputable def split : SplitData 1179383 where
  t0 := Elkies28.K28Z043.datum882.translatedRoot
  t1 := Elkies28.K28Z043.datum883.translatedRoot
  t2 := Elkies28.K28Z043.datum884.translatedRoot
  exponent := Elkies28.K28Z043.datum882.exponent
  root0 := Elkies28.K28Z043.datum882.root
  root1 := Elkies28.K28Z043.datum883.root
  root2 := Elkies28.K28Z043.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91299, by decide⟩ ⟨91300, by decide⟩ ⟨91301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148888) = [(91299, 2), (91300, 2), (91301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum882 (mem456 Elkies28.K28Z043.datum882 hm0) ⟨91299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum883 (mem456 Elkies28.K28Z043.datum883 hm1) ⟨91300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum884 (mem456 Elkies28.K28Z043.datum884 hm2) ⟨91301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148888

namespace Row148889
local instance : Fact (Nat.Prime 1179389) := ⟨Elkies28.K28Z043.datum885.prime⟩
noncomputable def split : SplitData 1179389 where
  t0 := Elkies28.K28Z043.datum885.translatedRoot
  t1 := Elkies28.K28Z043.datum886.translatedRoot
  t2 := Elkies28.K28Z043.datum887.translatedRoot
  exponent := Elkies28.K28Z043.datum885.exponent
  root0 := Elkies28.K28Z043.datum885.root
  root1 := Elkies28.K28Z043.datum886.root
  root2 := Elkies28.K28Z043.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91302, by decide⟩ ⟨91303, by decide⟩ ⟨91304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148889) = [(91302, 2), (91303, 2), (91304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum885 (mem456 Elkies28.K28Z043.datum885 hm0) ⟨91302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum886 (mem456 Elkies28.K28Z043.datum886 hm1) ⟨91303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum887 (mem456 Elkies28.K28Z043.datum887 hm2) ⟨91304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148889

namespace Row148890
local instance : Fact (Nat.Prime 1179547) := ⟨Elkies28.K28Z043.datum895.prime⟩
noncomputable def split : SplitData 1179547 where
  t0 := Elkies28.K28Z043.datum895.translatedRoot
  t1 := Elkies28.K28Z043.datum896.translatedRoot
  t2 := Elkies28.K28Z043.datum897.translatedRoot
  exponent := Elkies28.K28Z043.datum895.exponent
  root0 := Elkies28.K28Z043.datum895.root
  root1 := Elkies28.K28Z043.datum896.root
  root2 := Elkies28.K28Z043.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91312, by decide⟩ ⟨91313, by decide⟩ ⟨91314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148890) = [(91312, 2), (91313, 2), (91314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum895 (mem456 Elkies28.K28Z043.datum895 hm0) ⟨91312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum896 (mem456 Elkies28.K28Z043.datum896 hm1) ⟨91313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum897 (mem456 Elkies28.K28Z043.datum897 hm2) ⟨91314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148890

namespace Row148891
local instance : Fact (Nat.Prime 1179589) := ⟨Elkies28.K28Z043.datum901.prime⟩
noncomputable def split : SplitData 1179589 where
  t0 := Elkies28.K28Z043.datum901.translatedRoot
  t1 := Elkies28.K28Z043.datum902.translatedRoot
  t2 := Elkies28.K28Z043.datum903.translatedRoot
  exponent := Elkies28.K28Z043.datum901.exponent
  root0 := Elkies28.K28Z043.datum901.root
  root1 := Elkies28.K28Z043.datum902.root
  root2 := Elkies28.K28Z043.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91318, by decide⟩ ⟨91319, by decide⟩ ⟨91320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148891) = [(91318, 2), (91319, 2), (91320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum901 (mem456 Elkies28.K28Z043.datum901 hm0) ⟨91318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum902 (mem456 Elkies28.K28Z043.datum902 hm1) ⟨91319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum903 (mem456 Elkies28.K28Z043.datum903 hm2) ⟨91320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148891

namespace Row148892
local instance : Fact (Nat.Prime 1179839) := ⟨Elkies28.K28Z043.datum910.prime⟩
noncomputable def split : SplitData 1179839 where
  t0 := Elkies28.K28Z043.datum910.translatedRoot
  t1 := Elkies28.K28Z043.datum911.translatedRoot
  t2 := Elkies28.K28Z043.datum912.translatedRoot
  exponent := Elkies28.K28Z043.datum910.exponent
  root0 := Elkies28.K28Z043.datum910.root
  root1 := Elkies28.K28Z043.datum911.root
  root2 := Elkies28.K28Z043.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91327, by decide⟩ ⟨91328, by decide⟩ ⟨91329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148892) = [(91327, 2), (91328, 2), (91329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum910 (mem456 Elkies28.K28Z043.datum910 hm0) ⟨91327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum911 (mem456 Elkies28.K28Z043.datum911 hm1) ⟨91328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum912 (mem456 Elkies28.K28Z043.datum912 hm2) ⟨91329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148892

namespace Row148893
local instance : Fact (Nat.Prime 1179847) := ⟨Elkies28.K28Z043.datum913.prime⟩
noncomputable def split : SplitData 1179847 where
  t0 := Elkies28.K28Z043.datum913.translatedRoot
  t1 := Elkies28.K28Z043.datum914.translatedRoot
  t2 := Elkies28.K28Z043.datum915.translatedRoot
  exponent := Elkies28.K28Z043.datum913.exponent
  root0 := Elkies28.K28Z043.datum913.root
  root1 := Elkies28.K28Z043.datum914.root
  root2 := Elkies28.K28Z043.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91330, by decide⟩ ⟨91331, by decide⟩ ⟨91332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148893) = [(91330, 2), (91331, 2), (91332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum913 (mem456 Elkies28.K28Z043.datum913 hm0) ⟨91330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum914 (mem456 Elkies28.K28Z043.datum914 hm1) ⟨91331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum915 (mem456 Elkies28.K28Z043.datum915 hm2) ⟨91332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148893

namespace Row148894
local instance : Fact (Nat.Prime 1179859) := ⟨Elkies28.K28Z043.datum916.prime⟩
noncomputable def split : SplitData 1179859 where
  t0 := Elkies28.K28Z043.datum916.translatedRoot
  t1 := Elkies28.K28Z043.datum917.translatedRoot
  t2 := Elkies28.K28Z043.datum918.translatedRoot
  exponent := Elkies28.K28Z043.datum916.exponent
  root0 := Elkies28.K28Z043.datum916.root
  root1 := Elkies28.K28Z043.datum917.root
  root2 := Elkies28.K28Z043.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91333, by decide⟩ ⟨91334, by decide⟩ ⟨91335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148894) = [(91333, 2), (91334, 2), (91335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum916 (mem456 Elkies28.K28Z043.datum916 hm0) ⟨91333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum917 (mem456 Elkies28.K28Z043.datum917 hm1) ⟨91334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum918 (mem456 Elkies28.K28Z043.datum918 hm2) ⟨91335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148894

namespace Row148895
local instance : Fact (Nat.Prime 1179883) := ⟨Elkies28.K28Z043.datum921.prime⟩
noncomputable def split : SplitData 1179883 where
  t0 := Elkies28.K28Z043.datum921.translatedRoot
  t1 := Elkies28.K28Z043.datum922.translatedRoot
  t2 := Elkies28.K28Z043.datum923.translatedRoot
  exponent := Elkies28.K28Z043.datum921.exponent
  root0 := Elkies28.K28Z043.datum921.root
  root1 := Elkies28.K28Z043.datum922.root
  root2 := Elkies28.K28Z043.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91338, by decide⟩ ⟨91339, by decide⟩ ⟨91340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148895) = [(91338, 2), (91339, 2), (91340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum921 (mem456 Elkies28.K28Z043.datum921 hm0) ⟨91338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum922 (mem456 Elkies28.K28Z043.datum922 hm1) ⟨91339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum923 (mem456 Elkies28.K28Z043.datum923 hm2) ⟨91340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148895

namespace Row148896
local instance : Fact (Nat.Prime 1179901) := ⟨Elkies28.K28Z043.datum924.prime⟩
noncomputable def split : SplitData 1179901 where
  t0 := Elkies28.K28Z043.datum924.translatedRoot
  t1 := Elkies28.K28Z043.datum925.translatedRoot
  t2 := Elkies28.K28Z043.datum926.translatedRoot
  exponent := Elkies28.K28Z043.datum924.exponent
  root0 := Elkies28.K28Z043.datum924.root
  root1 := Elkies28.K28Z043.datum925.root
  root2 := Elkies28.K28Z043.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91341, by decide⟩ ⟨91342, by decide⟩ ⟨91343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148896) = [(91341, 2), (91342, 2), (91343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum924 (mem456 Elkies28.K28Z043.datum924 hm0) ⟨91341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum925 (mem456 Elkies28.K28Z043.datum925 hm1) ⟨91342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum926 (mem456 Elkies28.K28Z043.datum926 hm2) ⟨91343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148896

namespace Row148897
local instance : Fact (Nat.Prime 1180027) := ⟨Elkies28.K28Z043.datum934.prime⟩
noncomputable def split : SplitData 1180027 where
  t0 := Elkies28.K28Z043.datum934.translatedRoot
  t1 := Elkies28.K28Z043.datum935.translatedRoot
  t2 := Elkies28.K28Z043.datum936.translatedRoot
  exponent := Elkies28.K28Z043.datum934.exponent
  root0 := Elkies28.K28Z043.datum934.root
  root1 := Elkies28.K28Z043.datum935.root
  root2 := Elkies28.K28Z043.datum936.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91351, by decide⟩ ⟨91352, by decide⟩ ⟨91353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148897) = [(91351, 2), (91352, 2), (91353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum934 (mem456 Elkies28.K28Z043.datum934 hm0) ⟨91351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum935 (mem456 Elkies28.K28Z043.datum935 hm1) ⟨91352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum936 (mem456 Elkies28.K28Z043.datum936 hm2) ⟨91353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148897

namespace Row148898
local instance : Fact (Nat.Prime 1180093) := ⟨Elkies28.K28Z043.datum938.prime⟩
noncomputable def split : SplitData 1180093 where
  t0 := Elkies28.K28Z043.datum938.translatedRoot
  t1 := Elkies28.K28Z043.datum939.translatedRoot
  t2 := Elkies28.K28Z043.datum940.translatedRoot
  exponent := Elkies28.K28Z043.datum938.exponent
  root0 := Elkies28.K28Z043.datum938.root
  root1 := Elkies28.K28Z043.datum939.root
  root2 := Elkies28.K28Z043.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91355, by decide⟩ ⟨91356, by decide⟩ ⟨91357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148898) = [(91355, 2), (91356, 2), (91357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum938 (mem456 Elkies28.K28Z043.datum938 hm0) ⟨91355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum939 (mem456 Elkies28.K28Z043.datum939 hm1) ⟨91356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum940 (mem456 Elkies28.K28Z043.datum940 hm2) ⟨91357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148898

namespace Row148899
local instance : Fact (Nat.Prime 1180121) := ⟨Elkies28.K28Z043.datum944.prime⟩
noncomputable def split : SplitData 1180121 where
  t0 := Elkies28.K28Z043.datum944.translatedRoot
  t1 := Elkies28.K28Z043.datum945.translatedRoot
  t2 := Elkies28.K28Z043.datum946.translatedRoot
  exponent := Elkies28.K28Z043.datum944.exponent
  root0 := Elkies28.K28Z043.datum944.root
  root1 := Elkies28.K28Z043.datum945.root
  root2 := Elkies28.K28Z043.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91361, by decide⟩ ⟨91362, by decide⟩ ⟨91363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148899) = [(91361, 2), (91362, 2), (91363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum944 (mem456 Elkies28.K28Z043.datum944 hm0) ⟨91361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum945 (mem456 Elkies28.K28Z043.datum945 hm1) ⟨91362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum946 (mem456 Elkies28.K28Z043.datum946 hm2) ⟨91363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148899

namespace Row148900
local instance : Fact (Nat.Prime 1180159) := ⟨Elkies28.K28Z043.datum948.prime⟩
noncomputable def split : SplitData 1180159 where
  t0 := Elkies28.K28Z043.datum948.translatedRoot
  t1 := Elkies28.K28Z043.datum949.translatedRoot
  t2 := Elkies28.K28Z043.datum950.translatedRoot
  exponent := Elkies28.K28Z043.datum948.exponent
  root0 := Elkies28.K28Z043.datum948.root
  root1 := Elkies28.K28Z043.datum949.root
  root2 := Elkies28.K28Z043.datum950.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91365, by decide⟩ ⟨91366, by decide⟩ ⟨91367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148900) = [(91365, 2), (91366, 2), (91367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum948 (mem456 Elkies28.K28Z043.datum948 hm0) ⟨91365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum949 (mem456 Elkies28.K28Z043.datum949 hm1) ⟨91366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum950 (mem456 Elkies28.K28Z043.datum950 hm2) ⟨91367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148900

namespace Row148901
local instance : Fact (Nat.Prime 1180219) := ⟨Elkies28.K28Z043.datum952.prime⟩
noncomputable def split : SplitData 1180219 where
  t0 := Elkies28.K28Z043.datum952.translatedRoot
  t1 := Elkies28.K28Z043.datum953.translatedRoot
  t2 := Elkies28.K28Z043.datum954.translatedRoot
  exponent := Elkies28.K28Z043.datum952.exponent
  root0 := Elkies28.K28Z043.datum952.root
  root1 := Elkies28.K28Z043.datum953.root
  root2 := Elkies28.K28Z043.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91369, by decide⟩ ⟨91370, by decide⟩ ⟨91371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148901) = [(91369, 2), (91370, 2), (91371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum952 (mem456 Elkies28.K28Z043.datum952 hm0) ⟨91369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum953 (mem456 Elkies28.K28Z043.datum953 hm1) ⟨91370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum954 (mem456 Elkies28.K28Z043.datum954 hm2) ⟨91371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148901

namespace Row148902
local instance : Fact (Nat.Prime 1180447) := ⟨Elkies28.K28Z043.datum962.prime⟩
noncomputable def split : SplitData 1180447 where
  t0 := Elkies28.K28Z043.datum962.translatedRoot
  t1 := Elkies28.K28Z043.datum963.translatedRoot
  t2 := Elkies28.K28Z043.datum964.translatedRoot
  exponent := Elkies28.K28Z043.datum962.exponent
  root0 := Elkies28.K28Z043.datum962.root
  root1 := Elkies28.K28Z043.datum963.root
  root2 := Elkies28.K28Z043.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91379, by decide⟩ ⟨91380, by decide⟩ ⟨91381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148902) = [(91379, 2), (91380, 2), (91381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum962 (mem456 Elkies28.K28Z043.datum962 hm0) ⟨91379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum963 (mem456 Elkies28.K28Z043.datum963 hm1) ⟨91380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum964 (mem456 Elkies28.K28Z043.datum964 hm2) ⟨91381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148902

namespace Row148903
local instance : Fact (Nat.Prime 1180493) := ⟨Elkies28.K28Z043.datum966.prime⟩
noncomputable def split : SplitData 1180493 where
  t0 := Elkies28.K28Z043.datum966.translatedRoot
  t1 := Elkies28.K28Z043.datum967.translatedRoot
  t2 := Elkies28.K28Z043.datum968.translatedRoot
  exponent := Elkies28.K28Z043.datum966.exponent
  root0 := Elkies28.K28Z043.datum966.root
  root1 := Elkies28.K28Z043.datum967.root
  root2 := Elkies28.K28Z043.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91383, by decide⟩ ⟨91384, by decide⟩ ⟨91385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148903) = [(91383, 2), (91384, 2), (91385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum966 (mem456 Elkies28.K28Z043.datum966 hm0) ⟨91383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum967 (mem456 Elkies28.K28Z043.datum967 hm1) ⟨91384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum968 (mem456 Elkies28.K28Z043.datum968 hm2) ⟨91385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148903

namespace Row148904
local instance : Fact (Nat.Prime 1180721) := ⟨Elkies28.K28Z043.datum978.prime⟩
noncomputable def split : SplitData 1180721 where
  t0 := Elkies28.K28Z043.datum978.translatedRoot
  t1 := Elkies28.K28Z043.datum979.translatedRoot
  t2 := Elkies28.K28Z043.datum980.translatedRoot
  exponent := Elkies28.K28Z043.datum978.exponent
  root0 := Elkies28.K28Z043.datum978.root
  root1 := Elkies28.K28Z043.datum979.root
  root2 := Elkies28.K28Z043.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91395, by decide⟩ ⟨91396, by decide⟩ ⟨91397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148904) = [(91395, 2), (91396, 2), (91397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ Elkies28.K28C456.rawData := by simp [Elkies28.K28C456.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum978 (mem456 Elkies28.K28Z043.datum978 hm0) ⟨91395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum979 (mem456 Elkies28.K28Z043.datum979 hm1) ⟨91396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum980 (mem456 Elkies28.K28Z043.datum980 hm2) ⟨91397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148904

namespace Row148905
local instance : Fact (Nat.Prime 1180771) := ⟨Elkies28.K28Z043.datum983.prime⟩
noncomputable def split : SplitData 1180771 where
  t0 := Elkies28.K28Z043.datum983.translatedRoot
  t1 := Elkies28.K28Z043.datum984.translatedRoot
  t2 := Elkies28.K28Z043.datum985.translatedRoot
  exponent := Elkies28.K28Z043.datum983.exponent
  root0 := Elkies28.K28Z043.datum983.root
  root1 := Elkies28.K28Z043.datum984.root
  root2 := Elkies28.K28Z043.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91400, by decide⟩ ⟨91401, by decide⟩ ⟨91402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148905) = [(91400, 2), (91401, 2), (91402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum983 (mem457 Elkies28.K28Z043.datum983 hm0) ⟨91400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum984 (mem457 Elkies28.K28Z043.datum984 hm1) ⟨91401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum985 (mem457 Elkies28.K28Z043.datum985 hm2) ⟨91402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148905

namespace Row148906
local instance : Fact (Nat.Prime 1180811) := ⟨Elkies28.K28Z043.datum987.prime⟩
noncomputable def split : SplitData 1180811 where
  t0 := Elkies28.K28Z043.datum987.translatedRoot
  t1 := Elkies28.K28Z043.datum988.translatedRoot
  t2 := Elkies28.K28Z043.datum989.translatedRoot
  exponent := Elkies28.K28Z043.datum987.exponent
  root0 := Elkies28.K28Z043.datum987.root
  root1 := Elkies28.K28Z043.datum988.root
  root2 := Elkies28.K28Z043.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91404, by decide⟩ ⟨91405, by decide⟩ ⟨91406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148906) = [(91404, 2), (91405, 2), (91406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum987 (mem457 Elkies28.K28Z043.datum987 hm0) ⟨91404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum988 (mem457 Elkies28.K28Z043.datum988 hm1) ⟨91405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum989 (mem457 Elkies28.K28Z043.datum989 hm2) ⟨91406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148906

namespace Row148907
local instance : Fact (Nat.Prime 1180819) := ⟨Elkies28.K28Z043.datum990.prime⟩
noncomputable def split : SplitData 1180819 where
  t0 := Elkies28.K28Z043.datum990.translatedRoot
  t1 := Elkies28.K28Z043.datum991.translatedRoot
  t2 := Elkies28.K28Z043.datum992.translatedRoot
  exponent := Elkies28.K28Z043.datum990.exponent
  root0 := Elkies28.K28Z043.datum990.root
  root1 := Elkies28.K28Z043.datum991.root
  root2 := Elkies28.K28Z043.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91407, by decide⟩ ⟨91408, by decide⟩ ⟨91409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148907) = [(91407, 2), (91408, 2), (91409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum990 (mem457 Elkies28.K28Z043.datum990 hm0) ⟨91407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum991 (mem457 Elkies28.K28Z043.datum991 hm1) ⟨91408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum992 (mem457 Elkies28.K28Z043.datum992 hm2) ⟨91409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148907

namespace Row148908
local instance : Fact (Nat.Prime 1180847) := ⟨Elkies28.K28Z043.datum993.prime⟩
noncomputable def split : SplitData 1180847 where
  t0 := Elkies28.K28Z043.datum993.translatedRoot
  t1 := Elkies28.K28Z043.datum994.translatedRoot
  t2 := Elkies28.K28Z043.datum995.translatedRoot
  exponent := Elkies28.K28Z043.datum993.exponent
  root0 := Elkies28.K28Z043.datum993.root
  root1 := Elkies28.K28Z043.datum994.root
  root2 := Elkies28.K28Z043.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91410, by decide⟩ ⟨91411, by decide⟩ ⟨91412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148908) = [(91410, 2), (91411, 2), (91412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum993 (mem457 Elkies28.K28Z043.datum993 hm0) ⟨91410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum994 (mem457 Elkies28.K28Z043.datum994 hm1) ⟨91411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum995 (mem457 Elkies28.K28Z043.datum995 hm2) ⟨91412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148908

namespace Row148909
local instance : Fact (Nat.Prime 1180901) := ⟨Elkies28.K28Z044.datum000.prime⟩
noncomputable def split : SplitData 1180901 where
  t0 := Elkies28.K28Z044.datum000.translatedRoot
  t1 := Elkies28.K28Z044.datum001.translatedRoot
  t2 := Elkies28.K28Z044.datum002.translatedRoot
  exponent := Elkies28.K28Z044.datum000.exponent
  root0 := Elkies28.K28Z044.datum000.root
  root1 := Elkies28.K28Z044.datum001.root
  root2 := Elkies28.K28Z044.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91417, by decide⟩ ⟨91418, by decide⟩ ⟨91419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148909) = [(91417, 2), (91418, 2), (91419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum000 (mem457 Elkies28.K28Z044.datum000 hm0) ⟨91417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum001 (mem457 Elkies28.K28Z044.datum001 hm1) ⟨91418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum002 (mem457 Elkies28.K28Z044.datum002 hm2) ⟨91419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148909

namespace Row148910
local instance : Fact (Nat.Prime 1180931) := ⟨Elkies28.K28Z044.datum005.prime⟩
noncomputable def split : SplitData 1180931 where
  t0 := Elkies28.K28Z044.datum005.translatedRoot
  t1 := Elkies28.K28Z044.datum006.translatedRoot
  t2 := Elkies28.K28Z044.datum007.translatedRoot
  exponent := Elkies28.K28Z044.datum005.exponent
  root0 := Elkies28.K28Z044.datum005.root
  root1 := Elkies28.K28Z044.datum006.root
  root2 := Elkies28.K28Z044.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91422, by decide⟩ ⟨91423, by decide⟩ ⟨91424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148910) = [(91422, 2), (91423, 2), (91424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum005 (mem457 Elkies28.K28Z044.datum005 hm0) ⟨91422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum006 (mem457 Elkies28.K28Z044.datum006 hm1) ⟨91423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum007 (mem457 Elkies28.K28Z044.datum007 hm2) ⟨91424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148910

namespace Row148911
local instance : Fact (Nat.Prime 1180937) := ⟨Elkies28.K28Z044.datum008.prime⟩
noncomputable def split : SplitData 1180937 where
  t0 := Elkies28.K28Z044.datum008.translatedRoot
  t1 := Elkies28.K28Z044.datum009.translatedRoot
  t2 := Elkies28.K28Z044.datum010.translatedRoot
  exponent := Elkies28.K28Z044.datum008.exponent
  root0 := Elkies28.K28Z044.datum008.root
  root1 := Elkies28.K28Z044.datum009.root
  root2 := Elkies28.K28Z044.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91425, by decide⟩ ⟨91426, by decide⟩ ⟨91427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148911) = [(91425, 2), (91426, 2), (91427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum008 (mem457 Elkies28.K28Z044.datum008 hm0) ⟨91425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum009 (mem457 Elkies28.K28Z044.datum009 hm1) ⟨91426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum010 (mem457 Elkies28.K28Z044.datum010 hm2) ⟨91427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148911

namespace Row148912
local instance : Fact (Nat.Prime 1180987) := ⟨Elkies28.K28Z044.datum012.prime⟩
noncomputable def split : SplitData 1180987 where
  t0 := Elkies28.K28Z044.datum012.translatedRoot
  t1 := Elkies28.K28Z044.datum013.translatedRoot
  t2 := Elkies28.K28Z044.datum014.translatedRoot
  exponent := Elkies28.K28Z044.datum012.exponent
  root0 := Elkies28.K28Z044.datum012.root
  root1 := Elkies28.K28Z044.datum013.root
  root2 := Elkies28.K28Z044.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91429, by decide⟩ ⟨91430, by decide⟩ ⟨91431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148912) = [(91429, 2), (91430, 2), (91431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum012 (mem457 Elkies28.K28Z044.datum012 hm0) ⟨91429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum013 (mem457 Elkies28.K28Z044.datum013 hm1) ⟨91430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum014 (mem457 Elkies28.K28Z044.datum014 hm2) ⟨91431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148912

namespace Row148913
local instance : Fact (Nat.Prime 1181039) := ⟨Elkies28.K28Z044.datum017.prime⟩
noncomputable def split : SplitData 1181039 where
  t0 := Elkies28.K28Z044.datum017.translatedRoot
  t1 := Elkies28.K28Z044.datum018.translatedRoot
  t2 := Elkies28.K28Z044.datum019.translatedRoot
  exponent := Elkies28.K28Z044.datum017.exponent
  root0 := Elkies28.K28Z044.datum017.root
  root1 := Elkies28.K28Z044.datum018.root
  root2 := Elkies28.K28Z044.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91434, by decide⟩ ⟨91435, by decide⟩ ⟨91436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148913) = [(91434, 2), (91435, 2), (91436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum017 (mem457 Elkies28.K28Z044.datum017 hm0) ⟨91434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum018 (mem457 Elkies28.K28Z044.datum018 hm1) ⟨91435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum019 (mem457 Elkies28.K28Z044.datum019 hm2) ⟨91436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148913

namespace Row148914
local instance : Fact (Nat.Prime 1181149) := ⟨Elkies28.K28Z044.datum025.prime⟩
noncomputable def split : SplitData 1181149 where
  t0 := Elkies28.K28Z044.datum025.translatedRoot
  t1 := Elkies28.K28Z044.datum026.translatedRoot
  t2 := Elkies28.K28Z044.datum027.translatedRoot
  exponent := Elkies28.K28Z044.datum025.exponent
  root0 := Elkies28.K28Z044.datum025.root
  root1 := Elkies28.K28Z044.datum026.root
  root2 := Elkies28.K28Z044.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91442, by decide⟩ ⟨91443, by decide⟩ ⟨91444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148914) = [(91442, 2), (91443, 2), (91444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum025 (mem457 Elkies28.K28Z044.datum025 hm0) ⟨91442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum026 (mem457 Elkies28.K28Z044.datum026 hm1) ⟨91443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum027 (mem457 Elkies28.K28Z044.datum027 hm2) ⟨91444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148914

namespace Row148915
local instance : Fact (Nat.Prime 1181237) := ⟨Elkies28.K28Z044.datum031.prime⟩
noncomputable def split : SplitData 1181237 where
  t0 := Elkies28.K28Z044.datum031.translatedRoot
  t1 := Elkies28.K28Z044.datum032.translatedRoot
  t2 := Elkies28.K28Z044.datum033.translatedRoot
  exponent := Elkies28.K28Z044.datum031.exponent
  root0 := Elkies28.K28Z044.datum031.root
  root1 := Elkies28.K28Z044.datum032.root
  root2 := Elkies28.K28Z044.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91448, by decide⟩ ⟨91449, by decide⟩ ⟨91450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148915) = [(91448, 2), (91449, 2), (91450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum031 (mem457 Elkies28.K28Z044.datum031 hm0) ⟨91448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum032 (mem457 Elkies28.K28Z044.datum032 hm1) ⟨91449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum033 (mem457 Elkies28.K28Z044.datum033 hm2) ⟨91450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148915

namespace Row148916
local instance : Fact (Nat.Prime 1181269) := ⟨Elkies28.K28Z044.datum036.prime⟩
noncomputable def split : SplitData 1181269 where
  t0 := Elkies28.K28Z044.datum036.translatedRoot
  t1 := Elkies28.K28Z044.datum037.translatedRoot
  t2 := Elkies28.K28Z044.datum038.translatedRoot
  exponent := Elkies28.K28Z044.datum036.exponent
  root0 := Elkies28.K28Z044.datum036.root
  root1 := Elkies28.K28Z044.datum037.root
  root2 := Elkies28.K28Z044.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91453, by decide⟩ ⟨91454, by decide⟩ ⟨91455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148916) = [(91453, 2), (91454, 2), (91455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum036 (mem457 Elkies28.K28Z044.datum036 hm0) ⟨91453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum037 (mem457 Elkies28.K28Z044.datum037 hm1) ⟨91454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum038 (mem457 Elkies28.K28Z044.datum038 hm2) ⟨91455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148916

namespace Row148917
local instance : Fact (Nat.Prime 1181437) := ⟨Elkies28.K28Z044.datum041.prime⟩
noncomputable def split : SplitData 1181437 where
  t0 := Elkies28.K28Z044.datum041.translatedRoot
  t1 := Elkies28.K28Z044.datum042.translatedRoot
  t2 := Elkies28.K28Z044.datum043.translatedRoot
  exponent := Elkies28.K28Z044.datum041.exponent
  root0 := Elkies28.K28Z044.datum041.root
  root1 := Elkies28.K28Z044.datum042.root
  root2 := Elkies28.K28Z044.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91458, by decide⟩ ⟨91459, by decide⟩ ⟨91460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148917) = [(91458, 2), (91459, 2), (91460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum041 (mem457 Elkies28.K28Z044.datum041 hm0) ⟨91458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum042 (mem457 Elkies28.K28Z044.datum042 hm1) ⟨91459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum043 (mem457 Elkies28.K28Z044.datum043 hm2) ⟨91460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148917

namespace Row148918
local instance : Fact (Nat.Prime 1181731) := ⟨Elkies28.K28Z044.datum057.prime⟩
noncomputable def split : SplitData 1181731 where
  t0 := Elkies28.K28Z044.datum057.translatedRoot
  t1 := Elkies28.K28Z044.datum058.translatedRoot
  t2 := Elkies28.K28Z044.datum059.translatedRoot
  exponent := Elkies28.K28Z044.datum057.exponent
  root0 := Elkies28.K28Z044.datum057.root
  root1 := Elkies28.K28Z044.datum058.root
  root2 := Elkies28.K28Z044.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91474, by decide⟩ ⟨91475, by decide⟩ ⟨91476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148918) = [(91474, 2), (91475, 2), (91476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum057 (mem457 Elkies28.K28Z044.datum057 hm0) ⟨91474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum058 (mem457 Elkies28.K28Z044.datum058 hm1) ⟨91475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum059 (mem457 Elkies28.K28Z044.datum059 hm2) ⟨91476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148918

namespace Row148919
local instance : Fact (Nat.Prime 1181969) := ⟨Elkies28.K28Z044.datum068.prime⟩
noncomputable def split : SplitData 1181969 where
  t0 := Elkies28.K28Z044.datum068.translatedRoot
  t1 := Elkies28.K28Z044.datum069.translatedRoot
  t2 := Elkies28.K28Z044.datum070.translatedRoot
  exponent := Elkies28.K28Z044.datum068.exponent
  root0 := Elkies28.K28Z044.datum068.root
  root1 := Elkies28.K28Z044.datum069.root
  root2 := Elkies28.K28Z044.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91485, by decide⟩ ⟨91486, by decide⟩ ⟨91487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148919) = [(91485, 2), (91486, 2), (91487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum068 (mem457 Elkies28.K28Z044.datum068 hm0) ⟨91485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum069 (mem457 Elkies28.K28Z044.datum069 hm1) ⟨91486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum070 (mem457 Elkies28.K28Z044.datum070 hm2) ⟨91487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148919

namespace Row148920
local instance : Fact (Nat.Prime 1181981) := ⟨Elkies28.K28Z044.datum071.prime⟩
noncomputable def split : SplitData 1181981 where
  t0 := Elkies28.K28Z044.datum071.translatedRoot
  t1 := Elkies28.K28Z044.datum072.translatedRoot
  t2 := Elkies28.K28Z044.datum073.translatedRoot
  exponent := Elkies28.K28Z044.datum071.exponent
  root0 := Elkies28.K28Z044.datum071.root
  root1 := Elkies28.K28Z044.datum072.root
  root2 := Elkies28.K28Z044.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91488, by decide⟩ ⟨91489, by decide⟩ ⟨91490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148920) = [(91488, 2), (91489, 2), (91490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum071 (mem457 Elkies28.K28Z044.datum071 hm0) ⟨91488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum072 (mem457 Elkies28.K28Z044.datum072 hm1) ⟨91489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum073 (mem457 Elkies28.K28Z044.datum073 hm2) ⟨91490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148920

namespace Row148921
local instance : Fact (Nat.Prime 1182211) := ⟨Elkies28.K28Z044.datum082.prime⟩
noncomputable def split : SplitData 1182211 where
  t0 := Elkies28.K28Z044.datum082.translatedRoot
  t1 := Elkies28.K28Z044.datum083.translatedRoot
  t2 := Elkies28.K28Z044.datum084.translatedRoot
  exponent := Elkies28.K28Z044.datum082.exponent
  root0 := Elkies28.K28Z044.datum082.root
  root1 := Elkies28.K28Z044.datum083.root
  root2 := Elkies28.K28Z044.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91499, by decide⟩ ⟨91500, by decide⟩ ⟨91501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148921) = [(91499, 2), (91500, 2), (91501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum082 (mem457 Elkies28.K28Z044.datum082 hm0) ⟨91499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum083 (mem457 Elkies28.K28Z044.datum083 hm1) ⟨91500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum084 (mem457 Elkies28.K28Z044.datum084 hm2) ⟨91501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148921

namespace Row148922
local instance : Fact (Nat.Prime 1182353) := ⟨Elkies28.K28Z044.datum090.prime⟩
noncomputable def split : SplitData 1182353 where
  t0 := Elkies28.K28Z044.datum090.translatedRoot
  t1 := Elkies28.K28Z044.datum091.translatedRoot
  t2 := Elkies28.K28Z044.datum092.translatedRoot
  exponent := Elkies28.K28Z044.datum090.exponent
  root0 := Elkies28.K28Z044.datum090.root
  root1 := Elkies28.K28Z044.datum091.root
  root2 := Elkies28.K28Z044.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91507, by decide⟩ ⟨91508, by decide⟩ ⟨91509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148922) = [(91507, 2), (91508, 2), (91509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum090 (mem457 Elkies28.K28Z044.datum090 hm0) ⟨91507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum091 (mem457 Elkies28.K28Z044.datum091 hm1) ⟨91508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum092 (mem457 Elkies28.K28Z044.datum092 hm2) ⟨91509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148922

namespace Row148923
local instance : Fact (Nat.Prime 1182413) := ⟨Elkies28.K28Z044.datum095.prime⟩
noncomputable def split : SplitData 1182413 where
  t0 := Elkies28.K28Z044.datum095.translatedRoot
  t1 := Elkies28.K28Z044.datum096.translatedRoot
  t2 := Elkies28.K28Z044.datum097.translatedRoot
  exponent := Elkies28.K28Z044.datum095.exponent
  root0 := Elkies28.K28Z044.datum095.root
  root1 := Elkies28.K28Z044.datum096.root
  root2 := Elkies28.K28Z044.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91512, by decide⟩ ⟨91513, by decide⟩ ⟨91514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148923) = [(91512, 2), (91513, 2), (91514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum095 (mem457 Elkies28.K28Z044.datum095 hm0) ⟨91512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum096 (mem457 Elkies28.K28Z044.datum096 hm1) ⟨91513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum097 (mem457 Elkies28.K28Z044.datum097 hm2) ⟨91514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148923

namespace Row148924
local instance : Fact (Nat.Prime 1182463) := ⟨Elkies28.K28Z044.datum100.prime⟩
noncomputable def split : SplitData 1182463 where
  t0 := Elkies28.K28Z044.datum100.translatedRoot
  t1 := Elkies28.K28Z044.datum101.translatedRoot
  t2 := Elkies28.K28Z044.datum102.translatedRoot
  exponent := Elkies28.K28Z044.datum100.exponent
  root0 := Elkies28.K28Z044.datum100.root
  root1 := Elkies28.K28Z044.datum101.root
  root2 := Elkies28.K28Z044.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91517, by decide⟩ ⟨91518, by decide⟩ ⟨91519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148924) = [(91517, 2), (91518, 2), (91519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum100 (mem457 Elkies28.K28Z044.datum100 hm0) ⟨91517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum101 (mem457 Elkies28.K28Z044.datum101 hm1) ⟨91518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum102 (mem457 Elkies28.K28Z044.datum102 hm2) ⟨91519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148924

namespace Row148925
local instance : Fact (Nat.Prime 1182539) := ⟨Elkies28.K28Z044.datum108.prime⟩
noncomputable def split : SplitData 1182539 where
  t0 := Elkies28.K28Z044.datum108.translatedRoot
  t1 := Elkies28.K28Z044.datum109.translatedRoot
  t2 := Elkies28.K28Z044.datum110.translatedRoot
  exponent := Elkies28.K28Z044.datum108.exponent
  root0 := Elkies28.K28Z044.datum108.root
  root1 := Elkies28.K28Z044.datum109.root
  root2 := Elkies28.K28Z044.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91525, by decide⟩ ⟨91526, by decide⟩ ⟨91527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148925) = [(91525, 2), (91526, 2), (91527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum108 (mem457 Elkies28.K28Z044.datum108 hm0) ⟨91525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum109 (mem457 Elkies28.K28Z044.datum109 hm1) ⟨91526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum110 (mem457 Elkies28.K28Z044.datum110 hm2) ⟨91527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148925

namespace Row148926
local instance : Fact (Nat.Prime 1182593) := ⟨Elkies28.K28Z044.datum113.prime⟩
noncomputable def split : SplitData 1182593 where
  t0 := Elkies28.K28Z044.datum113.translatedRoot
  t1 := Elkies28.K28Z044.datum114.translatedRoot
  t2 := Elkies28.K28Z044.datum115.translatedRoot
  exponent := Elkies28.K28Z044.datum113.exponent
  root0 := Elkies28.K28Z044.datum113.root
  root1 := Elkies28.K28Z044.datum114.root
  root2 := Elkies28.K28Z044.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91530, by decide⟩ ⟨91531, by decide⟩ ⟨91532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148926) = [(91530, 2), (91531, 2), (91532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum113 (mem457 Elkies28.K28Z044.datum113 hm0) ⟨91530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum114 (mem457 Elkies28.K28Z044.datum114 hm1) ⟨91531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum115 (mem457 Elkies28.K28Z044.datum115 hm2) ⟨91532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148926

namespace Row148927
local instance : Fact (Nat.Prime 1182611) := ⟨Elkies28.K28Z044.datum116.prime⟩
noncomputable def split : SplitData 1182611 where
  t0 := Elkies28.K28Z044.datum116.translatedRoot
  t1 := Elkies28.K28Z044.datum117.translatedRoot
  t2 := Elkies28.K28Z044.datum118.translatedRoot
  exponent := Elkies28.K28Z044.datum116.exponent
  root0 := Elkies28.K28Z044.datum116.root
  root1 := Elkies28.K28Z044.datum117.root
  root2 := Elkies28.K28Z044.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91533, by decide⟩ ⟨91534, by decide⟩ ⟨91535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148927) = [(91533, 2), (91534, 2), (91535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum116 (mem457 Elkies28.K28Z044.datum116 hm0) ⟨91533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum117 (mem457 Elkies28.K28Z044.datum117 hm1) ⟨91534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum118 (mem457 Elkies28.K28Z044.datum118 hm2) ⟨91535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148927

namespace Row148928
local instance : Fact (Nat.Prime 1182739) := ⟨Elkies28.K28Z044.datum122.prime⟩
noncomputable def split : SplitData 1182739 where
  t0 := Elkies28.K28Z044.datum122.translatedRoot
  t1 := Elkies28.K28Z044.datum123.translatedRoot
  t2 := Elkies28.K28Z044.datum124.translatedRoot
  exponent := Elkies28.K28Z044.datum122.exponent
  root0 := Elkies28.K28Z044.datum122.root
  root1 := Elkies28.K28Z044.datum123.root
  root2 := Elkies28.K28Z044.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91539, by decide⟩ ⟨91540, by decide⟩ ⟨91541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148928) = [(91539, 2), (91540, 2), (91541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum122 (mem457 Elkies28.K28Z044.datum122 hm0) ⟨91539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum123 (mem457 Elkies28.K28Z044.datum123 hm1) ⟨91540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum124 (mem457 Elkies28.K28Z044.datum124 hm2) ⟨91541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148928

namespace Row148929
local instance : Fact (Nat.Prime 1182817) := ⟨Elkies28.K28Z044.datum129.prime⟩
noncomputable def split : SplitData 1182817 where
  t0 := Elkies28.K28Z044.datum129.translatedRoot
  t1 := Elkies28.K28Z044.datum130.translatedRoot
  t2 := Elkies28.K28Z044.datum131.translatedRoot
  exponent := Elkies28.K28Z044.datum129.exponent
  root0 := Elkies28.K28Z044.datum129.root
  root1 := Elkies28.K28Z044.datum130.root
  root2 := Elkies28.K28Z044.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91546, by decide⟩ ⟨91547, by decide⟩ ⟨91548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148929) = [(91546, 2), (91547, 2), (91548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum129 (mem457 Elkies28.K28Z044.datum129 hm0) ⟨91546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum130 (mem457 Elkies28.K28Z044.datum130 hm1) ⟨91547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum131 (mem457 Elkies28.K28Z044.datum131 hm2) ⟨91548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148929

namespace Row148930
local instance : Fact (Nat.Prime 1182919) := ⟨Elkies28.K28Z044.datum136.prime⟩
noncomputable def split : SplitData 1182919 where
  t0 := Elkies28.K28Z044.datum136.translatedRoot
  t1 := Elkies28.K28Z044.datum137.translatedRoot
  t2 := Elkies28.K28Z044.datum138.translatedRoot
  exponent := Elkies28.K28Z044.datum136.exponent
  root0 := Elkies28.K28Z044.datum136.root
  root1 := Elkies28.K28Z044.datum137.root
  root2 := Elkies28.K28Z044.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91553, by decide⟩ ⟨91554, by decide⟩ ⟨91555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148930) = [(91553, 2), (91554, 2), (91555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum136 (mem457 Elkies28.K28Z044.datum136 hm0) ⟨91553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum137 (mem457 Elkies28.K28Z044.datum137 hm1) ⟨91554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum138 (mem457 Elkies28.K28Z044.datum138 hm2) ⟨91555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148930

namespace Row148931
local instance : Fact (Nat.Prime 1182947) := ⟨Elkies28.K28Z044.datum139.prime⟩
noncomputable def split : SplitData 1182947 where
  t0 := Elkies28.K28Z044.datum139.translatedRoot
  t1 := Elkies28.K28Z044.datum140.translatedRoot
  t2 := Elkies28.K28Z044.datum141.translatedRoot
  exponent := Elkies28.K28Z044.datum139.exponent
  root0 := Elkies28.K28Z044.datum139.root
  root1 := Elkies28.K28Z044.datum140.root
  root2 := Elkies28.K28Z044.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91556, by decide⟩ ⟨91557, by decide⟩ ⟨91558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148931) = [(91556, 2), (91557, 2), (91558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum139 (mem457 Elkies28.K28Z044.datum139 hm0) ⟨91556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum140 (mem457 Elkies28.K28Z044.datum140 hm1) ⟨91557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum141 (mem457 Elkies28.K28Z044.datum141 hm2) ⟨91558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148931

namespace Row148932
local instance : Fact (Nat.Prime 1183079) := ⟨Elkies28.K28Z044.datum147.prime⟩
noncomputable def split : SplitData 1183079 where
  t0 := Elkies28.K28Z044.datum147.translatedRoot
  t1 := Elkies28.K28Z044.datum148.translatedRoot
  t2 := Elkies28.K28Z044.datum149.translatedRoot
  exponent := Elkies28.K28Z044.datum147.exponent
  root0 := Elkies28.K28Z044.datum147.root
  root1 := Elkies28.K28Z044.datum148.root
  root2 := Elkies28.K28Z044.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91564, by decide⟩ ⟨91565, by decide⟩ ⟨91566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148932) = [(91564, 2), (91565, 2), (91566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum147 (mem457 Elkies28.K28Z044.datum147 hm0) ⟨91564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum148 (mem457 Elkies28.K28Z044.datum148 hm1) ⟨91565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum149 (mem457 Elkies28.K28Z044.datum149 hm2) ⟨91566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148932

namespace Row148933
local instance : Fact (Nat.Prime 1183349) := ⟨Elkies28.K28Z044.datum162.prime⟩
noncomputable def split : SplitData 1183349 where
  t0 := Elkies28.K28Z044.datum162.translatedRoot
  t1 := Elkies28.K28Z044.datum163.translatedRoot
  t2 := Elkies28.K28Z044.datum164.translatedRoot
  exponent := Elkies28.K28Z044.datum162.exponent
  root0 := Elkies28.K28Z044.datum162.root
  root1 := Elkies28.K28Z044.datum163.root
  root2 := Elkies28.K28Z044.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91579, by decide⟩ ⟨91580, by decide⟩ ⟨91581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148933) = [(91579, 2), (91580, 2), (91581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum162 (mem457 Elkies28.K28Z044.datum162 hm0) ⟨91579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum163 (mem457 Elkies28.K28Z044.datum163 hm1) ⟨91580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum164 (mem457 Elkies28.K28Z044.datum164 hm2) ⟨91581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148933

namespace Row148934
local instance : Fact (Nat.Prime 1183393) := ⟨Elkies28.K28Z044.datum165.prime⟩
noncomputable def split : SplitData 1183393 where
  t0 := Elkies28.K28Z044.datum165.translatedRoot
  t1 := Elkies28.K28Z044.datum166.translatedRoot
  t2 := Elkies28.K28Z044.datum167.translatedRoot
  exponent := Elkies28.K28Z044.datum165.exponent
  root0 := Elkies28.K28Z044.datum165.root
  root1 := Elkies28.K28Z044.datum166.root
  root2 := Elkies28.K28Z044.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91582, by decide⟩ ⟨91583, by decide⟩ ⟨91584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148934) = [(91582, 2), (91583, 2), (91584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum165 (mem457 Elkies28.K28Z044.datum165 hm0) ⟨91582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum166 (mem457 Elkies28.K28Z044.datum166 hm1) ⟨91583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum167 (mem457 Elkies28.K28Z044.datum167 hm2) ⟨91584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148934

namespace Row148935
local instance : Fact (Nat.Prime 1183451) := ⟨Elkies28.K28Z044.datum172.prime⟩
noncomputable def split : SplitData 1183451 where
  t0 := Elkies28.K28Z044.datum172.translatedRoot
  t1 := Elkies28.K28Z044.datum173.translatedRoot
  t2 := Elkies28.K28Z044.datum174.translatedRoot
  exponent := Elkies28.K28Z044.datum172.exponent
  root0 := Elkies28.K28Z044.datum172.root
  root1 := Elkies28.K28Z044.datum173.root
  root2 := Elkies28.K28Z044.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91589, by decide⟩ ⟨91590, by decide⟩ ⟨91591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148935) = [(91589, 2), (91590, 2), (91591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum172 (mem457 Elkies28.K28Z044.datum172 hm0) ⟨91589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum173 (mem457 Elkies28.K28Z044.datum173 hm1) ⟨91590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum174 (mem457 Elkies28.K28Z044.datum174 hm2) ⟨91591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148935

namespace Row148936
local instance : Fact (Nat.Prime 1183571) := ⟨Elkies28.K28Z044.datum178.prime⟩
noncomputable def split : SplitData 1183571 where
  t0 := Elkies28.K28Z044.datum178.translatedRoot
  t1 := Elkies28.K28Z044.datum179.translatedRoot
  t2 := Elkies28.K28Z044.datum180.translatedRoot
  exponent := Elkies28.K28Z044.datum178.exponent
  root0 := Elkies28.K28Z044.datum178.root
  root1 := Elkies28.K28Z044.datum179.root
  root2 := Elkies28.K28Z044.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91595, by decide⟩ ⟨91596, by decide⟩ ⟨91597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148936) = [(91595, 2), (91596, 2), (91597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum178 (mem457 Elkies28.K28Z044.datum178 hm0) ⟨91595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum179 (mem457 Elkies28.K28Z044.datum179 hm1) ⟨91596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum180 (mem457 Elkies28.K28Z044.datum180 hm2) ⟨91597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148936

namespace Row148937
local instance : Fact (Nat.Prime 1183697) := ⟨Elkies28.K28Z044.datum182.prime⟩
noncomputable def split : SplitData 1183697 where
  t0 := Elkies28.K28Z044.datum182.translatedRoot
  t1 := Elkies28.K28Z044.datum183.translatedRoot
  t2 := Elkies28.K28Z044.datum184.translatedRoot
  exponent := Elkies28.K28Z044.datum182.exponent
  root0 := Elkies28.K28Z044.datum182.root
  root1 := Elkies28.K28Z044.datum183.root
  root2 := Elkies28.K28Z044.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91599, by decide⟩ ⟨91600, by decide⟩ ⟨91601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148937) = [(91599, 2), (91600, 2), (91601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ Elkies28.K28C457.rawData := by simp [Elkies28.K28C457.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum182 (mem457 Elkies28.K28Z044.datum182 hm0) ⟨91599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum183 (mem458 Elkies28.K28Z044.datum183 hm1) ⟨91600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum184 (mem458 Elkies28.K28Z044.datum184 hm2) ⟨91601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148937

namespace Row148938
local instance : Fact (Nat.Prime 1183733) := ⟨Elkies28.K28Z044.datum186.prime⟩
noncomputable def split : SplitData 1183733 where
  t0 := Elkies28.K28Z044.datum186.translatedRoot
  t1 := Elkies28.K28Z044.datum187.translatedRoot
  t2 := Elkies28.K28Z044.datum188.translatedRoot
  exponent := Elkies28.K28Z044.datum186.exponent
  root0 := Elkies28.K28Z044.datum186.root
  root1 := Elkies28.K28Z044.datum187.root
  root2 := Elkies28.K28Z044.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91603, by decide⟩ ⟨91604, by decide⟩ ⟨91605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148938) = [(91603, 2), (91604, 2), (91605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum186 (mem458 Elkies28.K28Z044.datum186 hm0) ⟨91603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum187 (mem458 Elkies28.K28Z044.datum187 hm1) ⟨91604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum188 (mem458 Elkies28.K28Z044.datum188 hm2) ⟨91605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148938

namespace Row148939
local instance : Fact (Nat.Prime 1183811) := ⟨Elkies28.K28Z044.datum193.prime⟩
noncomputable def split : SplitData 1183811 where
  t0 := Elkies28.K28Z044.datum193.translatedRoot
  t1 := Elkies28.K28Z044.datum194.translatedRoot
  t2 := Elkies28.K28Z044.datum195.translatedRoot
  exponent := Elkies28.K28Z044.datum193.exponent
  root0 := Elkies28.K28Z044.datum193.root
  root1 := Elkies28.K28Z044.datum194.root
  root2 := Elkies28.K28Z044.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91610, by decide⟩ ⟨91611, by decide⟩ ⟨91612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148939) = [(91610, 2), (91611, 2), (91612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum193 (mem458 Elkies28.K28Z044.datum193 hm0) ⟨91610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum194 (mem458 Elkies28.K28Z044.datum194 hm1) ⟨91611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum195 (mem458 Elkies28.K28Z044.datum195 hm2) ⟨91612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148939

namespace Row148940
local instance : Fact (Nat.Prime 1183813) := ⟨Elkies28.K28Z044.datum196.prime⟩
noncomputable def split : SplitData 1183813 where
  t0 := Elkies28.K28Z044.datum196.translatedRoot
  t1 := Elkies28.K28Z044.datum197.translatedRoot
  t2 := Elkies28.K28Z044.datum198.translatedRoot
  exponent := Elkies28.K28Z044.datum196.exponent
  root0 := Elkies28.K28Z044.datum196.root
  root1 := Elkies28.K28Z044.datum197.root
  root2 := Elkies28.K28Z044.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91613, by decide⟩ ⟨91614, by decide⟩ ⟨91615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148940) = [(91613, 2), (91614, 2), (91615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum196 (mem458 Elkies28.K28Z044.datum196 hm0) ⟨91613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum197 (mem458 Elkies28.K28Z044.datum197 hm1) ⟨91614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum198 (mem458 Elkies28.K28Z044.datum198 hm2) ⟨91615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148940

namespace Row148941
local instance : Fact (Nat.Prime 1183969) := ⟨Elkies28.K28Z044.datum207.prime⟩
noncomputable def split : SplitData 1183969 where
  t0 := Elkies28.K28Z044.datum207.translatedRoot
  t1 := Elkies28.K28Z044.datum208.translatedRoot
  t2 := Elkies28.K28Z044.datum209.translatedRoot
  exponent := Elkies28.K28Z044.datum207.exponent
  root0 := Elkies28.K28Z044.datum207.root
  root1 := Elkies28.K28Z044.datum208.root
  root2 := Elkies28.K28Z044.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91624, by decide⟩ ⟨91625, by decide⟩ ⟨91626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148941) = [(91624, 2), (91625, 2), (91626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum207 (mem458 Elkies28.K28Z044.datum207 hm0) ⟨91624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum208 (mem458 Elkies28.K28Z044.datum208 hm1) ⟨91625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum209 (mem458 Elkies28.K28Z044.datum209 hm2) ⟨91626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148941

namespace Row148942
local instance : Fact (Nat.Prime 1184003) := ⟨Elkies28.K28Z044.datum211.prime⟩
noncomputable def split : SplitData 1184003 where
  t0 := Elkies28.K28Z044.datum211.translatedRoot
  t1 := Elkies28.K28Z044.datum212.translatedRoot
  t2 := Elkies28.K28Z044.datum213.translatedRoot
  exponent := Elkies28.K28Z044.datum211.exponent
  root0 := Elkies28.K28Z044.datum211.root
  root1 := Elkies28.K28Z044.datum212.root
  root2 := Elkies28.K28Z044.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91628, by decide⟩ ⟨91629, by decide⟩ ⟨91630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148942) = [(91628, 2), (91629, 2), (91630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum211 (mem458 Elkies28.K28Z044.datum211 hm0) ⟨91628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum212 (mem458 Elkies28.K28Z044.datum212 hm1) ⟨91629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum213 (mem458 Elkies28.K28Z044.datum213 hm2) ⟨91630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148942

namespace Row148943
local instance : Fact (Nat.Prime 1184059) := ⟨Elkies28.K28Z044.datum215.prime⟩
noncomputable def split : SplitData 1184059 where
  t0 := Elkies28.K28Z044.datum215.translatedRoot
  t1 := Elkies28.K28Z044.datum216.translatedRoot
  t2 := Elkies28.K28Z044.datum217.translatedRoot
  exponent := Elkies28.K28Z044.datum215.exponent
  root0 := Elkies28.K28Z044.datum215.root
  root1 := Elkies28.K28Z044.datum216.root
  root2 := Elkies28.K28Z044.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91632, by decide⟩ ⟨91633, by decide⟩ ⟨91634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148943) = [(91632, 2), (91633, 2), (91634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum215 (mem458 Elkies28.K28Z044.datum215 hm0) ⟨91632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum216 (mem458 Elkies28.K28Z044.datum216 hm1) ⟨91633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum217 (mem458 Elkies28.K28Z044.datum217 hm2) ⟨91634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148943

namespace Row148944
local instance : Fact (Nat.Prime 1184119) := ⟨Elkies28.K28Z044.datum221.prime⟩
noncomputable def split : SplitData 1184119 where
  t0 := Elkies28.K28Z044.datum221.translatedRoot
  t1 := Elkies28.K28Z044.datum222.translatedRoot
  t2 := Elkies28.K28Z044.datum223.translatedRoot
  exponent := Elkies28.K28Z044.datum221.exponent
  root0 := Elkies28.K28Z044.datum221.root
  root1 := Elkies28.K28Z044.datum222.root
  root2 := Elkies28.K28Z044.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91638, by decide⟩ ⟨91639, by decide⟩ ⟨91640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148944) = [(91638, 2), (91639, 2), (91640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum221 (mem458 Elkies28.K28Z044.datum221 hm0) ⟨91638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum222 (mem458 Elkies28.K28Z044.datum222 hm1) ⟨91639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum223 (mem458 Elkies28.K28Z044.datum223 hm2) ⟨91640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148944

namespace Row148945
local instance : Fact (Nat.Prime 1184129) := ⟨Elkies28.K28Z044.datum224.prime⟩
noncomputable def split : SplitData 1184129 where
  t0 := Elkies28.K28Z044.datum224.translatedRoot
  t1 := Elkies28.K28Z044.datum225.translatedRoot
  t2 := Elkies28.K28Z044.datum226.translatedRoot
  exponent := Elkies28.K28Z044.datum224.exponent
  root0 := Elkies28.K28Z044.datum224.root
  root1 := Elkies28.K28Z044.datum225.root
  root2 := Elkies28.K28Z044.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91641, by decide⟩ ⟨91642, by decide⟩ ⟨91643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148945) = [(91641, 2), (91642, 2), (91643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum224 (mem458 Elkies28.K28Z044.datum224 hm0) ⟨91641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum225 (mem458 Elkies28.K28Z044.datum225 hm1) ⟨91642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum226 (mem458 Elkies28.K28Z044.datum226 hm2) ⟨91643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148945

namespace Row148946
local instance : Fact (Nat.Prime 1184171) := ⟨Elkies28.K28Z044.datum229.prime⟩
noncomputable def split : SplitData 1184171 where
  t0 := Elkies28.K28Z044.datum229.translatedRoot
  t1 := Elkies28.K28Z044.datum230.translatedRoot
  t2 := Elkies28.K28Z044.datum231.translatedRoot
  exponent := Elkies28.K28Z044.datum229.exponent
  root0 := Elkies28.K28Z044.datum229.root
  root1 := Elkies28.K28Z044.datum230.root
  root2 := Elkies28.K28Z044.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91646, by decide⟩ ⟨91647, by decide⟩ ⟨91648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148946) = [(91646, 2), (91647, 2), (91648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum229 (mem458 Elkies28.K28Z044.datum229 hm0) ⟨91646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum230 (mem458 Elkies28.K28Z044.datum230 hm1) ⟨91647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum231 (mem458 Elkies28.K28Z044.datum231 hm2) ⟨91648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148946

namespace Row148947
local instance : Fact (Nat.Prime 1184329) := ⟨Elkies28.K28Z044.datum239.prime⟩
noncomputable def split : SplitData 1184329 where
  t0 := Elkies28.K28Z044.datum239.translatedRoot
  t1 := Elkies28.K28Z044.datum240.translatedRoot
  t2 := Elkies28.K28Z044.datum241.translatedRoot
  exponent := Elkies28.K28Z044.datum239.exponent
  root0 := Elkies28.K28Z044.datum239.root
  root1 := Elkies28.K28Z044.datum240.root
  root2 := Elkies28.K28Z044.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91656, by decide⟩ ⟨91657, by decide⟩ ⟨91658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148947) = [(91656, 2), (91657, 2), (91658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum239 (mem458 Elkies28.K28Z044.datum239 hm0) ⟨91656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum240 (mem458 Elkies28.K28Z044.datum240 hm1) ⟨91657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum241 (mem458 Elkies28.K28Z044.datum241 hm2) ⟨91658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148947

def part000 : List (Fin 149155) := [rowFin 148848, rowFin 148849, rowFin 148850, rowFin 148851, rowFin 148852, rowFin 148853, rowFin 148854, rowFin 148855, rowFin 148856, rowFin 148857]

def part001 : List (Fin 149155) := [rowFin 148858, rowFin 148859, rowFin 148860, rowFin 148861, rowFin 148862, rowFin 148863, rowFin 148864, rowFin 148865, rowFin 148866, rowFin 148867]

def part002 : List (Fin 149155) := [rowFin 148868, rowFin 148869, rowFin 148870, rowFin 148871, rowFin 148872, rowFin 148873, rowFin 148874, rowFin 148875, rowFin 148876, rowFin 148877]

def part003 : List (Fin 149155) := [rowFin 148878, rowFin 148879, rowFin 148880, rowFin 148881, rowFin 148882, rowFin 148883, rowFin 148884, rowFin 148885, rowFin 148886, rowFin 148887]

def part004 : List (Fin 149155) := [rowFin 148888, rowFin 148889, rowFin 148890, rowFin 148891, rowFin 148892, rowFin 148893, rowFin 148894, rowFin 148895, rowFin 148896, rowFin 148897]

def part005 : List (Fin 149155) := [rowFin 148898, rowFin 148899, rowFin 148900, rowFin 148901, rowFin 148902, rowFin 148903, rowFin 148904, rowFin 148905, rowFin 148906, rowFin 148907]

def part006 : List (Fin 149155) := [rowFin 148908, rowFin 148909, rowFin 148910, rowFin 148911, rowFin 148912, rowFin 148913, rowFin 148914, rowFin 148915, rowFin 148916, rowFin 148917]

def part007 : List (Fin 149155) := [rowFin 148918, rowFin 148919, rowFin 148920, rowFin 148921, rowFin 148922, rowFin 148923, rowFin 148924, rowFin 148925, rowFin 148926, rowFin 148927]

def part008 : List (Fin 149155) := [rowFin 148928, rowFin 148929, rowFin 148930, rowFin 148931, rowFin 148932, rowFin 148933, rowFin 148934, rowFin 148935, rowFin 148936, rowFin 148937]

def part009 : List (Fin 149155) := [rowFin 148938, rowFin 148939, rowFin 148940, rowFin 148941, rowFin 148942, rowFin 148943, rowFin 148944, rowFin 148945, rowFin 148946, rowFin 148947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148848.done (And.intro Row148849.done (And.intro Row148850.done (And.intro Row148851.done (And.intro Row148852.done (And.intro Row148853.done (And.intro Row148854.done (And.intro Row148855.done (And.intro Row148856.done (Row148857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148858.done (And.intro Row148859.done (And.intro Row148860.done (And.intro Row148861.done (And.intro Row148862.done (And.intro Row148863.done (And.intro Row148864.done (And.intro Row148865.done (And.intro Row148866.done (Row148867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148868.done (And.intro Row148869.done (And.intro Row148870.done (And.intro Row148871.done (And.intro Row148872.done (And.intro Row148873.done (And.intro Row148874.done (And.intro Row148875.done (And.intro Row148876.done (Row148877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148878.done (And.intro Row148879.done (And.intro Row148880.done (And.intro Row148881.done (And.intro Row148882.done (And.intro Row148883.done (And.intro Row148884.done (And.intro Row148885.done (And.intro Row148886.done (Row148887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148888.done (And.intro Row148889.done (And.intro Row148890.done (And.intro Row148891.done (And.intro Row148892.done (And.intro Row148893.done (And.intro Row148894.done (And.intro Row148895.done (And.intro Row148896.done (Row148897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148898.done (And.intro Row148899.done (And.intro Row148900.done (And.intro Row148901.done (And.intro Row148902.done (And.intro Row148903.done (And.intro Row148904.done (And.intro Row148905.done (And.intro Row148906.done (Row148907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148908.done (And.intro Row148909.done (And.intro Row148910.done (And.intro Row148911.done (And.intro Row148912.done (And.intro Row148913.done (And.intro Row148914.done (And.intro Row148915.done (And.intro Row148916.done (Row148917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148918.done (And.intro Row148919.done (And.intro Row148920.done (And.intro Row148921.done (And.intro Row148922.done (And.intro Row148923.done (And.intro Row148924.done (And.intro Row148925.done (And.intro Row148926.done (Row148927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148928.done (And.intro Row148929.done (And.intro Row148930.done (And.intro Row148931.done (And.intro Row148932.done (And.intro Row148933.done (And.intro Row148934.done (And.intro Row148935.done (And.intro Row148936.done (Row148937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148938.done (And.intro Row148939.done (And.intro Row148940.done (And.intro Row148941.done (And.intro Row148942.done (And.intro Row148943.done (And.intro Row148944.done (And.intro Row148945.done (And.intro Row148946.done (Row148947.done)))))))))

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
end Elkies28.ScalarShards.G153
