import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q049
import roots.K28Q050

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G063
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem185 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C185.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem186 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C186.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem187 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C187.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem188 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C188.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row139848
local instance : Fact (Nat.Prime 443701) := ⟨Elkies28.K28Q049.datum154.prime⟩
noncomputable def split : SplitData 443701 where
  t0 := Elkies28.K28Q049.datum154.translatedRoot
  t1 := Elkies28.K28Q049.datum155.translatedRoot
  t2 := Elkies28.K28Q049.datum156.translatedRoot
  exponent := Elkies28.K28Q049.datum154.exponent
  root0 := Elkies28.K28Q049.datum154.root
  root1 := Elkies28.K28Q049.datum155.root
  root2 := Elkies28.K28Q049.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37171, by decide⟩ ⟨37172, by decide⟩ ⟨37173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139848) = [(37171, 2), (37172, 2), (37173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum154 (mem185 Elkies28.K28Q049.datum154 hm0) ⟨37171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum155 (mem185 Elkies28.K28Q049.datum155 hm1) ⟨37172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum156 (mem185 Elkies28.K28Q049.datum156 hm2) ⟨37173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139848

namespace Row139849
local instance : Fact (Nat.Prime 443759) := ⟨Elkies28.K28Q049.datum159.prime⟩
noncomputable def split : SplitData 443759 where
  t0 := Elkies28.K28Q049.datum159.translatedRoot
  t1 := Elkies28.K28Q049.datum160.translatedRoot
  t2 := Elkies28.K28Q049.datum161.translatedRoot
  exponent := Elkies28.K28Q049.datum159.exponent
  root0 := Elkies28.K28Q049.datum159.root
  root1 := Elkies28.K28Q049.datum160.root
  root2 := Elkies28.K28Q049.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37176, by decide⟩ ⟨37177, by decide⟩ ⟨37178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139849) = [(37176, 2), (37177, 2), (37178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum159 (mem185 Elkies28.K28Q049.datum159 hm0) ⟨37176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum160 (mem185 Elkies28.K28Q049.datum160 hm1) ⟨37177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum161 (mem185 Elkies28.K28Q049.datum161 hm2) ⟨37178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139849

namespace Row139850
local instance : Fact (Nat.Prime 443851) := ⟨Elkies28.K28Q049.datum164.prime⟩
noncomputable def split : SplitData 443851 where
  t0 := Elkies28.K28Q049.datum164.translatedRoot
  t1 := Elkies28.K28Q049.datum165.translatedRoot
  t2 := Elkies28.K28Q049.datum166.translatedRoot
  exponent := Elkies28.K28Q049.datum164.exponent
  root0 := Elkies28.K28Q049.datum164.root
  root1 := Elkies28.K28Q049.datum165.root
  root2 := Elkies28.K28Q049.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37181, by decide⟩ ⟨37182, by decide⟩ ⟨37183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139850) = [(37181, 2), (37182, 2), (37183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum164 (mem185 Elkies28.K28Q049.datum164 hm0) ⟨37181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum165 (mem185 Elkies28.K28Q049.datum165 hm1) ⟨37182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum166 (mem185 Elkies28.K28Q049.datum166 hm2) ⟨37183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139850

namespace Row139851
local instance : Fact (Nat.Prime 443867) := ⟨Elkies28.K28Q049.datum167.prime⟩
noncomputable def split : SplitData 443867 where
  t0 := Elkies28.K28Q049.datum167.translatedRoot
  t1 := Elkies28.K28Q049.datum168.translatedRoot
  t2 := Elkies28.K28Q049.datum169.translatedRoot
  exponent := Elkies28.K28Q049.datum167.exponent
  root0 := Elkies28.K28Q049.datum167.root
  root1 := Elkies28.K28Q049.datum168.root
  root2 := Elkies28.K28Q049.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37184, by decide⟩ ⟨37185, by decide⟩ ⟨37186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139851) = [(37184, 2), (37185, 2), (37186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum167 (mem185 Elkies28.K28Q049.datum167 hm0) ⟨37184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum168 (mem185 Elkies28.K28Q049.datum168 hm1) ⟨37185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum169 (mem185 Elkies28.K28Q049.datum169 hm2) ⟨37186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139851

namespace Row139852
local instance : Fact (Nat.Prime 444121) := ⟨Elkies28.K28Q049.datum182.prime⟩
noncomputable def split : SplitData 444121 where
  t0 := Elkies28.K28Q049.datum182.translatedRoot
  t1 := Elkies28.K28Q049.datum183.translatedRoot
  t2 := Elkies28.K28Q049.datum184.translatedRoot
  exponent := Elkies28.K28Q049.datum182.exponent
  root0 := Elkies28.K28Q049.datum182.root
  root1 := Elkies28.K28Q049.datum183.root
  root2 := Elkies28.K28Q049.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37199, by decide⟩ ⟨37200, by decide⟩ ⟨37201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139852) = [(37199, 2), (37200, 2), (37201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum182 (mem185 Elkies28.K28Q049.datum182 hm0) ⟨37199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum183 (mem186 Elkies28.K28Q049.datum183 hm1) ⟨37200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum184 (mem186 Elkies28.K28Q049.datum184 hm2) ⟨37201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139852

namespace Row139853
local instance : Fact (Nat.Prime 444151) := ⟨Elkies28.K28Q049.datum186.prime⟩
noncomputable def split : SplitData 444151 where
  t0 := Elkies28.K28Q049.datum186.translatedRoot
  t1 := Elkies28.K28Q049.datum187.translatedRoot
  t2 := Elkies28.K28Q049.datum188.translatedRoot
  exponent := Elkies28.K28Q049.datum186.exponent
  root0 := Elkies28.K28Q049.datum186.root
  root1 := Elkies28.K28Q049.datum187.root
  root2 := Elkies28.K28Q049.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37203, by decide⟩ ⟨37204, by decide⟩ ⟨37205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139853) = [(37203, 2), (37204, 2), (37205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum186 (mem186 Elkies28.K28Q049.datum186 hm0) ⟨37203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum187 (mem186 Elkies28.K28Q049.datum187 hm1) ⟨37204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum188 (mem186 Elkies28.K28Q049.datum188 hm2) ⟨37205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139853

namespace Row139854
local instance : Fact (Nat.Prime 444167) := ⟨Elkies28.K28Q049.datum189.prime⟩
noncomputable def split : SplitData 444167 where
  t0 := Elkies28.K28Q049.datum189.translatedRoot
  t1 := Elkies28.K28Q049.datum190.translatedRoot
  t2 := Elkies28.K28Q049.datum191.translatedRoot
  exponent := Elkies28.K28Q049.datum189.exponent
  root0 := Elkies28.K28Q049.datum189.root
  root1 := Elkies28.K28Q049.datum190.root
  root2 := Elkies28.K28Q049.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37206, by decide⟩ ⟨37207, by decide⟩ ⟨37208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139854) = [(37206, 2), (37207, 2), (37208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum189 (mem186 Elkies28.K28Q049.datum189 hm0) ⟨37206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum190 (mem186 Elkies28.K28Q049.datum190 hm1) ⟨37207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum191 (mem186 Elkies28.K28Q049.datum191 hm2) ⟨37208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139854

namespace Row139855
local instance : Fact (Nat.Prime 444289) := ⟨Elkies28.K28Q049.datum199.prime⟩
noncomputable def split : SplitData 444289 where
  t0 := Elkies28.K28Q049.datum199.translatedRoot
  t1 := Elkies28.K28Q049.datum200.translatedRoot
  t2 := Elkies28.K28Q049.datum201.translatedRoot
  exponent := Elkies28.K28Q049.datum199.exponent
  root0 := Elkies28.K28Q049.datum199.root
  root1 := Elkies28.K28Q049.datum200.root
  root2 := Elkies28.K28Q049.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37216, by decide⟩ ⟨37217, by decide⟩ ⟨37218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139855) = [(37216, 2), (37217, 2), (37218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum199 (mem186 Elkies28.K28Q049.datum199 hm0) ⟨37216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum200 (mem186 Elkies28.K28Q049.datum200 hm1) ⟨37217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum201 (mem186 Elkies28.K28Q049.datum201 hm2) ⟨37218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139855

namespace Row139856
local instance : Fact (Nat.Prime 444293) := ⟨Elkies28.K28Q049.datum202.prime⟩
noncomputable def split : SplitData 444293 where
  t0 := Elkies28.K28Q049.datum202.translatedRoot
  t1 := Elkies28.K28Q049.datum203.translatedRoot
  t2 := Elkies28.K28Q049.datum204.translatedRoot
  exponent := Elkies28.K28Q049.datum202.exponent
  root0 := Elkies28.K28Q049.datum202.root
  root1 := Elkies28.K28Q049.datum203.root
  root2 := Elkies28.K28Q049.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37219, by decide⟩ ⟨37220, by decide⟩ ⟨37221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139856) = [(37219, 2), (37220, 2), (37221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum202 (mem186 Elkies28.K28Q049.datum202 hm0) ⟨37219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum203 (mem186 Elkies28.K28Q049.datum203 hm1) ⟨37220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum204 (mem186 Elkies28.K28Q049.datum204 hm2) ⟨37221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139856

namespace Row139857
local instance : Fact (Nat.Prime 444421) := ⟨Elkies28.K28Q049.datum209.prime⟩
noncomputable def split : SplitData 444421 where
  t0 := Elkies28.K28Q049.datum209.translatedRoot
  t1 := Elkies28.K28Q049.datum210.translatedRoot
  t2 := Elkies28.K28Q049.datum211.translatedRoot
  exponent := Elkies28.K28Q049.datum209.exponent
  root0 := Elkies28.K28Q049.datum209.root
  root1 := Elkies28.K28Q049.datum210.root
  root2 := Elkies28.K28Q049.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37226, by decide⟩ ⟨37227, by decide⟩ ⟨37228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139857) = [(37226, 2), (37227, 2), (37228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum209 (mem186 Elkies28.K28Q049.datum209 hm0) ⟨37226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum210 (mem186 Elkies28.K28Q049.datum210 hm1) ⟨37227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum211 (mem186 Elkies28.K28Q049.datum211 hm2) ⟨37228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139857

namespace Row139858
local instance : Fact (Nat.Prime 444449) := ⟨Elkies28.K28Q049.datum213.prime⟩
noncomputable def split : SplitData 444449 where
  t0 := Elkies28.K28Q049.datum213.translatedRoot
  t1 := Elkies28.K28Q049.datum214.translatedRoot
  t2 := Elkies28.K28Q049.datum215.translatedRoot
  exponent := Elkies28.K28Q049.datum213.exponent
  root0 := Elkies28.K28Q049.datum213.root
  root1 := Elkies28.K28Q049.datum214.root
  root2 := Elkies28.K28Q049.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37230, by decide⟩ ⟨37231, by decide⟩ ⟨37232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139858) = [(37230, 2), (37231, 2), (37232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum213 (mem186 Elkies28.K28Q049.datum213 hm0) ⟨37230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum214 (mem186 Elkies28.K28Q049.datum214 hm1) ⟨37231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum215 (mem186 Elkies28.K28Q049.datum215 hm2) ⟨37232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139858

namespace Row139859
local instance : Fact (Nat.Prime 444523) := ⟨Elkies28.K28Q049.datum217.prime⟩
noncomputable def split : SplitData 444523 where
  t0 := Elkies28.K28Q049.datum217.translatedRoot
  t1 := Elkies28.K28Q049.datum218.translatedRoot
  t2 := Elkies28.K28Q049.datum219.translatedRoot
  exponent := Elkies28.K28Q049.datum217.exponent
  root0 := Elkies28.K28Q049.datum217.root
  root1 := Elkies28.K28Q049.datum218.root
  root2 := Elkies28.K28Q049.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37234, by decide⟩ ⟨37235, by decide⟩ ⟨37236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139859) = [(37234, 2), (37235, 2), (37236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum217 (mem186 Elkies28.K28Q049.datum217 hm0) ⟨37234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum218 (mem186 Elkies28.K28Q049.datum218 hm1) ⟨37235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum219 (mem186 Elkies28.K28Q049.datum219 hm2) ⟨37236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139859

namespace Row139860
local instance : Fact (Nat.Prime 444539) := ⟨Elkies28.K28Q049.datum221.prime⟩
noncomputable def split : SplitData 444539 where
  t0 := Elkies28.K28Q049.datum221.translatedRoot
  t1 := Elkies28.K28Q049.datum222.translatedRoot
  t2 := Elkies28.K28Q049.datum223.translatedRoot
  exponent := Elkies28.K28Q049.datum221.exponent
  root0 := Elkies28.K28Q049.datum221.root
  root1 := Elkies28.K28Q049.datum222.root
  root2 := Elkies28.K28Q049.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37238, by decide⟩ ⟨37239, by decide⟩ ⟨37240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139860) = [(37238, 2), (37239, 2), (37240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum221 (mem186 Elkies28.K28Q049.datum221 hm0) ⟨37238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum222 (mem186 Elkies28.K28Q049.datum222 hm1) ⟨37239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum223 (mem186 Elkies28.K28Q049.datum223 hm2) ⟨37240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139860

namespace Row139861
local instance : Fact (Nat.Prime 444767) := ⟨Elkies28.K28Q049.datum230.prime⟩
noncomputable def split : SplitData 444767 where
  t0 := Elkies28.K28Q049.datum230.translatedRoot
  t1 := Elkies28.K28Q049.datum231.translatedRoot
  t2 := Elkies28.K28Q049.datum232.translatedRoot
  exponent := Elkies28.K28Q049.datum230.exponent
  root0 := Elkies28.K28Q049.datum230.root
  root1 := Elkies28.K28Q049.datum231.root
  root2 := Elkies28.K28Q049.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37247, by decide⟩ ⟨37248, by decide⟩ ⟨37249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139861) = [(37247, 2), (37248, 2), (37249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum230 (mem186 Elkies28.K28Q049.datum230 hm0) ⟨37247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum231 (mem186 Elkies28.K28Q049.datum231 hm1) ⟨37248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum232 (mem186 Elkies28.K28Q049.datum232 hm2) ⟨37249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139861

namespace Row139862
local instance : Fact (Nat.Prime 444793) := ⟨Elkies28.K28Q049.datum234.prime⟩
noncomputable def split : SplitData 444793 where
  t0 := Elkies28.K28Q049.datum234.translatedRoot
  t1 := Elkies28.K28Q049.datum235.translatedRoot
  t2 := Elkies28.K28Q049.datum236.translatedRoot
  exponent := Elkies28.K28Q049.datum234.exponent
  root0 := Elkies28.K28Q049.datum234.root
  root1 := Elkies28.K28Q049.datum235.root
  root2 := Elkies28.K28Q049.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37251, by decide⟩ ⟨37252, by decide⟩ ⟨37253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139862) = [(37251, 2), (37252, 2), (37253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum234 (mem186 Elkies28.K28Q049.datum234 hm0) ⟨37251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum235 (mem186 Elkies28.K28Q049.datum235 hm1) ⟨37252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum236 (mem186 Elkies28.K28Q049.datum236 hm2) ⟨37253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139862

namespace Row139863
local instance : Fact (Nat.Prime 444877) := ⟨Elkies28.K28Q049.datum242.prime⟩
noncomputable def split : SplitData 444877 where
  t0 := Elkies28.K28Q049.datum242.translatedRoot
  t1 := Elkies28.K28Q049.datum243.translatedRoot
  t2 := Elkies28.K28Q049.datum244.translatedRoot
  exponent := Elkies28.K28Q049.datum242.exponent
  root0 := Elkies28.K28Q049.datum242.root
  root1 := Elkies28.K28Q049.datum243.root
  root2 := Elkies28.K28Q049.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37259, by decide⟩ ⟨37260, by decide⟩ ⟨37261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139863) = [(37259, 2), (37260, 2), (37261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum242 (mem186 Elkies28.K28Q049.datum242 hm0) ⟨37259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum243 (mem186 Elkies28.K28Q049.datum243 hm1) ⟨37260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum244 (mem186 Elkies28.K28Q049.datum244 hm2) ⟨37261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139863

namespace Row139864
local instance : Fact (Nat.Prime 444971) := ⟨Elkies28.K28Q049.datum253.prime⟩
noncomputable def split : SplitData 444971 where
  t0 := Elkies28.K28Q049.datum253.translatedRoot
  t1 := Elkies28.K28Q049.datum254.translatedRoot
  t2 := Elkies28.K28Q049.datum255.translatedRoot
  exponent := Elkies28.K28Q049.datum253.exponent
  root0 := Elkies28.K28Q049.datum253.root
  root1 := Elkies28.K28Q049.datum254.root
  root2 := Elkies28.K28Q049.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37270, by decide⟩ ⟨37271, by decide⟩ ⟨37272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139864) = [(37270, 2), (37271, 2), (37272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum253 (mem186 Elkies28.K28Q049.datum253 hm0) ⟨37270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum254 (mem186 Elkies28.K28Q049.datum254 hm1) ⟨37271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum255 (mem186 Elkies28.K28Q049.datum255 hm2) ⟨37272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139864

namespace Row139865
local instance : Fact (Nat.Prime 444979) := ⟨Elkies28.K28Q049.datum256.prime⟩
noncomputable def split : SplitData 444979 where
  t0 := Elkies28.K28Q049.datum256.translatedRoot
  t1 := Elkies28.K28Q049.datum257.translatedRoot
  t2 := Elkies28.K28Q049.datum258.translatedRoot
  exponent := Elkies28.K28Q049.datum256.exponent
  root0 := Elkies28.K28Q049.datum256.root
  root1 := Elkies28.K28Q049.datum257.root
  root2 := Elkies28.K28Q049.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37273, by decide⟩ ⟨37274, by decide⟩ ⟨37275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139865) = [(37273, 2), (37274, 2), (37275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum256 (mem186 Elkies28.K28Q049.datum256 hm0) ⟨37273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum257 (mem186 Elkies28.K28Q049.datum257 hm1) ⟨37274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum258 (mem186 Elkies28.K28Q049.datum258 hm2) ⟨37275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139865

namespace Row139866
local instance : Fact (Nat.Prime 445069) := ⟨Elkies28.K28Q049.datum262.prime⟩
noncomputable def split : SplitData 445069 where
  t0 := Elkies28.K28Q049.datum262.translatedRoot
  t1 := Elkies28.K28Q049.datum263.translatedRoot
  t2 := Elkies28.K28Q049.datum264.translatedRoot
  exponent := Elkies28.K28Q049.datum262.exponent
  root0 := Elkies28.K28Q049.datum262.root
  root1 := Elkies28.K28Q049.datum263.root
  root2 := Elkies28.K28Q049.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37279, by decide⟩ ⟨37280, by decide⟩ ⟨37281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139866) = [(37279, 2), (37280, 2), (37281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum262 (mem186 Elkies28.K28Q049.datum262 hm0) ⟨37279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum263 (mem186 Elkies28.K28Q049.datum263 hm1) ⟨37280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum264 (mem186 Elkies28.K28Q049.datum264 hm2) ⟨37281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139866

namespace Row139867
local instance : Fact (Nat.Prime 445169) := ⟨Elkies28.K28Q049.datum271.prime⟩
noncomputable def split : SplitData 445169 where
  t0 := Elkies28.K28Q049.datum271.translatedRoot
  t1 := Elkies28.K28Q049.datum272.translatedRoot
  t2 := Elkies28.K28Q049.datum273.translatedRoot
  exponent := Elkies28.K28Q049.datum271.exponent
  root0 := Elkies28.K28Q049.datum271.root
  root1 := Elkies28.K28Q049.datum272.root
  root2 := Elkies28.K28Q049.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37288, by decide⟩ ⟨37289, by decide⟩ ⟨37290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139867) = [(37288, 2), (37289, 2), (37290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum271 (mem186 Elkies28.K28Q049.datum271 hm0) ⟨37288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum272 (mem186 Elkies28.K28Q049.datum272 hm1) ⟨37289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum273 (mem186 Elkies28.K28Q049.datum273 hm2) ⟨37290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139867

namespace Row139868
local instance : Fact (Nat.Prime 445199) := ⟨Elkies28.K28Q049.datum274.prime⟩
noncomputable def split : SplitData 445199 where
  t0 := Elkies28.K28Q049.datum274.translatedRoot
  t1 := Elkies28.K28Q049.datum275.translatedRoot
  t2 := Elkies28.K28Q049.datum276.translatedRoot
  exponent := Elkies28.K28Q049.datum274.exponent
  root0 := Elkies28.K28Q049.datum274.root
  root1 := Elkies28.K28Q049.datum275.root
  root2 := Elkies28.K28Q049.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37291, by decide⟩ ⟨37292, by decide⟩ ⟨37293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139868) = [(37291, 2), (37292, 2), (37293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum274 (mem186 Elkies28.K28Q049.datum274 hm0) ⟨37291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum275 (mem186 Elkies28.K28Q049.datum275 hm1) ⟨37292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum276 (mem186 Elkies28.K28Q049.datum276 hm2) ⟨37293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139868

namespace Row139869
local instance : Fact (Nat.Prime 445567) := ⟨Elkies28.K28Q049.datum289.prime⟩
noncomputable def split : SplitData 445567 where
  t0 := Elkies28.K28Q049.datum289.translatedRoot
  t1 := Elkies28.K28Q049.datum290.translatedRoot
  t2 := Elkies28.K28Q049.datum291.translatedRoot
  exponent := Elkies28.K28Q049.datum289.exponent
  root0 := Elkies28.K28Q049.datum289.root
  root1 := Elkies28.K28Q049.datum290.root
  root2 := Elkies28.K28Q049.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37306, by decide⟩ ⟨37307, by decide⟩ ⟨37308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139869) = [(37306, 2), (37307, 2), (37308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum289 (mem186 Elkies28.K28Q049.datum289 hm0) ⟨37306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum290 (mem186 Elkies28.K28Q049.datum290 hm1) ⟨37307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum291 (mem186 Elkies28.K28Q049.datum291 hm2) ⟨37308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139869

namespace Row139870
local instance : Fact (Nat.Prime 445589) := ⟨Elkies28.K28Q049.datum293.prime⟩
noncomputable def split : SplitData 445589 where
  t0 := Elkies28.K28Q049.datum293.translatedRoot
  t1 := Elkies28.K28Q049.datum294.translatedRoot
  t2 := Elkies28.K28Q049.datum295.translatedRoot
  exponent := Elkies28.K28Q049.datum293.exponent
  root0 := Elkies28.K28Q049.datum293.root
  root1 := Elkies28.K28Q049.datum294.root
  root2 := Elkies28.K28Q049.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37310, by decide⟩ ⟨37311, by decide⟩ ⟨37312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139870) = [(37310, 2), (37311, 2), (37312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum293 (mem186 Elkies28.K28Q049.datum293 hm0) ⟨37310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum294 (mem186 Elkies28.K28Q049.datum294 hm1) ⟨37311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum295 (mem186 Elkies28.K28Q049.datum295 hm2) ⟨37312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139870

namespace Row139871
local instance : Fact (Nat.Prime 445853) := ⟨Elkies28.K28Q049.datum304.prime⟩
noncomputable def split : SplitData 445853 where
  t0 := Elkies28.K28Q049.datum304.translatedRoot
  t1 := Elkies28.K28Q049.datum305.translatedRoot
  t2 := Elkies28.K28Q049.datum306.translatedRoot
  exponent := Elkies28.K28Q049.datum304.exponent
  root0 := Elkies28.K28Q049.datum304.root
  root1 := Elkies28.K28Q049.datum305.root
  root2 := Elkies28.K28Q049.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37321, by decide⟩ ⟨37322, by decide⟩ ⟨37323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139871) = [(37321, 2), (37322, 2), (37323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum304 (mem186 Elkies28.K28Q049.datum304 hm0) ⟨37321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum305 (mem186 Elkies28.K28Q049.datum305 hm1) ⟨37322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum306 (mem186 Elkies28.K28Q049.datum306 hm2) ⟨37323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139871

namespace Row139872
local instance : Fact (Nat.Prime 445877) := ⟨Elkies28.K28Q049.datum308.prime⟩
noncomputable def split : SplitData 445877 where
  t0 := Elkies28.K28Q049.datum308.translatedRoot
  t1 := Elkies28.K28Q049.datum309.translatedRoot
  t2 := Elkies28.K28Q049.datum310.translatedRoot
  exponent := Elkies28.K28Q049.datum308.exponent
  root0 := Elkies28.K28Q049.datum308.root
  root1 := Elkies28.K28Q049.datum309.root
  root2 := Elkies28.K28Q049.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37325, by decide⟩ ⟨37326, by decide⟩ ⟨37327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139872) = [(37325, 2), (37326, 2), (37327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum308 (mem186 Elkies28.K28Q049.datum308 hm0) ⟨37325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum309 (mem186 Elkies28.K28Q049.datum309 hm1) ⟨37326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum310 (mem186 Elkies28.K28Q049.datum310 hm2) ⟨37327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139872

namespace Row139873
local instance : Fact (Nat.Prime 445883) := ⟨Elkies28.K28Q049.datum311.prime⟩
noncomputable def split : SplitData 445883 where
  t0 := Elkies28.K28Q049.datum311.translatedRoot
  t1 := Elkies28.K28Q049.datum312.translatedRoot
  t2 := Elkies28.K28Q049.datum313.translatedRoot
  exponent := Elkies28.K28Q049.datum311.exponent
  root0 := Elkies28.K28Q049.datum311.root
  root1 := Elkies28.K28Q049.datum312.root
  root2 := Elkies28.K28Q049.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37328, by decide⟩ ⟨37329, by decide⟩ ⟨37330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139873) = [(37328, 2), (37329, 2), (37330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum311 (mem186 Elkies28.K28Q049.datum311 hm0) ⟨37328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum312 (mem186 Elkies28.K28Q049.datum312 hm1) ⟨37329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum313 (mem186 Elkies28.K28Q049.datum313 hm2) ⟨37330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139873

namespace Row139874
local instance : Fact (Nat.Prime 446087) := ⟨Elkies28.K28Q049.datum321.prime⟩
noncomputable def split : SplitData 446087 where
  t0 := Elkies28.K28Q049.datum321.translatedRoot
  t1 := Elkies28.K28Q049.datum322.translatedRoot
  t2 := Elkies28.K28Q049.datum323.translatedRoot
  exponent := Elkies28.K28Q049.datum321.exponent
  root0 := Elkies28.K28Q049.datum321.root
  root1 := Elkies28.K28Q049.datum322.root
  root2 := Elkies28.K28Q049.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37338, by decide⟩ ⟨37339, by decide⟩ ⟨37340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139874) = [(37338, 2), (37339, 2), (37340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum321 (mem186 Elkies28.K28Q049.datum321 hm0) ⟨37338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum322 (mem186 Elkies28.K28Q049.datum322 hm1) ⟨37339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum323 (mem186 Elkies28.K28Q049.datum323 hm2) ⟨37340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139874

namespace Row139875
local instance : Fact (Nat.Prime 446191) := ⟨Elkies28.K28Q049.datum328.prime⟩
noncomputable def split : SplitData 446191 where
  t0 := Elkies28.K28Q049.datum328.translatedRoot
  t1 := Elkies28.K28Q049.datum329.translatedRoot
  t2 := Elkies28.K28Q049.datum330.translatedRoot
  exponent := Elkies28.K28Q049.datum328.exponent
  root0 := Elkies28.K28Q049.datum328.root
  root1 := Elkies28.K28Q049.datum329.root
  root2 := Elkies28.K28Q049.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37345, by decide⟩ ⟨37346, by decide⟩ ⟨37347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139875) = [(37345, 2), (37346, 2), (37347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum328 (mem186 Elkies28.K28Q049.datum328 hm0) ⟨37345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum329 (mem186 Elkies28.K28Q049.datum329 hm1) ⟨37346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum330 (mem186 Elkies28.K28Q049.datum330 hm2) ⟨37347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139875

namespace Row139876
local instance : Fact (Nat.Prime 446293) := ⟨Elkies28.K28Q049.datum335.prime⟩
noncomputable def split : SplitData 446293 where
  t0 := Elkies28.K28Q049.datum335.translatedRoot
  t1 := Elkies28.K28Q049.datum336.translatedRoot
  t2 := Elkies28.K28Q049.datum337.translatedRoot
  exponent := Elkies28.K28Q049.datum335.exponent
  root0 := Elkies28.K28Q049.datum335.root
  root1 := Elkies28.K28Q049.datum336.root
  root2 := Elkies28.K28Q049.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37352, by decide⟩ ⟨37353, by decide⟩ ⟨37354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139876) = [(37352, 2), (37353, 2), (37354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum335 (mem186 Elkies28.K28Q049.datum335 hm0) ⟨37352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum336 (mem186 Elkies28.K28Q049.datum336 hm1) ⟨37353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum337 (mem186 Elkies28.K28Q049.datum337 hm2) ⟨37354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139876

namespace Row139877
local instance : Fact (Nat.Prime 446309) := ⟨Elkies28.K28Q049.datum338.prime⟩
noncomputable def split : SplitData 446309 where
  t0 := Elkies28.K28Q049.datum338.translatedRoot
  t1 := Elkies28.K28Q049.datum339.translatedRoot
  t2 := Elkies28.K28Q049.datum340.translatedRoot
  exponent := Elkies28.K28Q049.datum338.exponent
  root0 := Elkies28.K28Q049.datum338.root
  root1 := Elkies28.K28Q049.datum339.root
  root2 := Elkies28.K28Q049.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37355, by decide⟩ ⟨37356, by decide⟩ ⟨37357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139877) = [(37355, 2), (37356, 2), (37357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum338 (mem186 Elkies28.K28Q049.datum338 hm0) ⟨37355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum339 (mem186 Elkies28.K28Q049.datum339 hm1) ⟨37356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum340 (mem186 Elkies28.K28Q049.datum340 hm2) ⟨37357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139877

namespace Row139878
local instance : Fact (Nat.Prime 446333) := ⟨Elkies28.K28Q049.datum341.prime⟩
noncomputable def split : SplitData 446333 where
  t0 := Elkies28.K28Q049.datum341.translatedRoot
  t1 := Elkies28.K28Q049.datum342.translatedRoot
  t2 := Elkies28.K28Q049.datum343.translatedRoot
  exponent := Elkies28.K28Q049.datum341.exponent
  root0 := Elkies28.K28Q049.datum341.root
  root1 := Elkies28.K28Q049.datum342.root
  root2 := Elkies28.K28Q049.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37358, by decide⟩ ⟨37359, by decide⟩ ⟨37360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139878) = [(37358, 2), (37359, 2), (37360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum341 (mem186 Elkies28.K28Q049.datum341 hm0) ⟨37358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum342 (mem186 Elkies28.K28Q049.datum342 hm1) ⟨37359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum343 (mem186 Elkies28.K28Q049.datum343 hm2) ⟨37360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139878

namespace Row139879
local instance : Fact (Nat.Prime 446417) := ⟨Elkies28.K28Q049.datum348.prime⟩
noncomputable def split : SplitData 446417 where
  t0 := Elkies28.K28Q049.datum348.translatedRoot
  t1 := Elkies28.K28Q049.datum349.translatedRoot
  t2 := Elkies28.K28Q049.datum350.translatedRoot
  exponent := Elkies28.K28Q049.datum348.exponent
  root0 := Elkies28.K28Q049.datum348.root
  root1 := Elkies28.K28Q049.datum349.root
  root2 := Elkies28.K28Q049.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37365, by decide⟩ ⟨37366, by decide⟩ ⟨37367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139879) = [(37365, 2), (37366, 2), (37367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum348 (mem186 Elkies28.K28Q049.datum348 hm0) ⟨37365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum349 (mem186 Elkies28.K28Q049.datum349 hm1) ⟨37366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum350 (mem186 Elkies28.K28Q049.datum350 hm2) ⟨37367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139879

namespace Row139880
local instance : Fact (Nat.Prime 446477) := ⟨Elkies28.K28Q049.datum352.prime⟩
noncomputable def split : SplitData 446477 where
  t0 := Elkies28.K28Q049.datum352.translatedRoot
  t1 := Elkies28.K28Q049.datum353.translatedRoot
  t2 := Elkies28.K28Q049.datum354.translatedRoot
  exponent := Elkies28.K28Q049.datum352.exponent
  root0 := Elkies28.K28Q049.datum352.root
  root1 := Elkies28.K28Q049.datum353.root
  root2 := Elkies28.K28Q049.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37369, by decide⟩ ⟨37370, by decide⟩ ⟨37371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139880) = [(37369, 2), (37370, 2), (37371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum352 (mem186 Elkies28.K28Q049.datum352 hm0) ⟨37369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum353 (mem186 Elkies28.K28Q049.datum353 hm1) ⟨37370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum354 (mem186 Elkies28.K28Q049.datum354 hm2) ⟨37371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139880

namespace Row139881
local instance : Fact (Nat.Prime 446533) := ⟨Elkies28.K28Q049.datum356.prime⟩
noncomputable def split : SplitData 446533 where
  t0 := Elkies28.K28Q049.datum356.translatedRoot
  t1 := Elkies28.K28Q049.datum357.translatedRoot
  t2 := Elkies28.K28Q049.datum358.translatedRoot
  exponent := Elkies28.K28Q049.datum356.exponent
  root0 := Elkies28.K28Q049.datum356.root
  root1 := Elkies28.K28Q049.datum357.root
  root2 := Elkies28.K28Q049.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37373, by decide⟩ ⟨37374, by decide⟩ ⟨37375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139881) = [(37373, 2), (37374, 2), (37375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum356 (mem186 Elkies28.K28Q049.datum356 hm0) ⟨37373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum357 (mem186 Elkies28.K28Q049.datum357 hm1) ⟨37374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum358 (mem186 Elkies28.K28Q049.datum358 hm2) ⟨37375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139881

namespace Row139882
local instance : Fact (Nat.Prime 446561) := ⟨Elkies28.K28Q049.datum359.prime⟩
noncomputable def split : SplitData 446561 where
  t0 := Elkies28.K28Q049.datum359.translatedRoot
  t1 := Elkies28.K28Q049.datum360.translatedRoot
  t2 := Elkies28.K28Q049.datum361.translatedRoot
  exponent := Elkies28.K28Q049.datum359.exponent
  root0 := Elkies28.K28Q049.datum359.root
  root1 := Elkies28.K28Q049.datum360.root
  root2 := Elkies28.K28Q049.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37376, by decide⟩ ⟨37377, by decide⟩ ⟨37378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139882) = [(37376, 2), (37377, 2), (37378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum359 (mem186 Elkies28.K28Q049.datum359 hm0) ⟨37376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum360 (mem186 Elkies28.K28Q049.datum360 hm1) ⟨37377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum361 (mem186 Elkies28.K28Q049.datum361 hm2) ⟨37378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139882

namespace Row139883
local instance : Fact (Nat.Prime 446597) := ⟨Elkies28.K28Q049.datum363.prime⟩
noncomputable def split : SplitData 446597 where
  t0 := Elkies28.K28Q049.datum363.translatedRoot
  t1 := Elkies28.K28Q049.datum364.translatedRoot
  t2 := Elkies28.K28Q049.datum365.translatedRoot
  exponent := Elkies28.K28Q049.datum363.exponent
  root0 := Elkies28.K28Q049.datum363.root
  root1 := Elkies28.K28Q049.datum364.root
  root2 := Elkies28.K28Q049.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37380, by decide⟩ ⟨37381, by decide⟩ ⟨37382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139883) = [(37380, 2), (37381, 2), (37382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum363 (mem186 Elkies28.K28Q049.datum363 hm0) ⟨37380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum364 (mem186 Elkies28.K28Q049.datum364 hm1) ⟨37381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum365 (mem186 Elkies28.K28Q049.datum365 hm2) ⟨37382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139883

namespace Row139884
local instance : Fact (Nat.Prime 446717) := ⟨Elkies28.K28Q049.datum371.prime⟩
noncomputable def split : SplitData 446717 where
  t0 := Elkies28.K28Q049.datum371.translatedRoot
  t1 := Elkies28.K28Q049.datum372.translatedRoot
  t2 := Elkies28.K28Q049.datum373.translatedRoot
  exponent := Elkies28.K28Q049.datum371.exponent
  root0 := Elkies28.K28Q049.datum371.root
  root1 := Elkies28.K28Q049.datum372.root
  root2 := Elkies28.K28Q049.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37388, by decide⟩ ⟨37389, by decide⟩ ⟨37390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139884) = [(37388, 2), (37389, 2), (37390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum371 (mem186 Elkies28.K28Q049.datum371 hm0) ⟨37388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum372 (mem186 Elkies28.K28Q049.datum372 hm1) ⟨37389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum373 (mem186 Elkies28.K28Q049.datum373 hm2) ⟨37390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139884

namespace Row139885
local instance : Fact (Nat.Prime 446767) := ⟨Elkies28.K28Q049.datum377.prime⟩
noncomputable def split : SplitData 446767 where
  t0 := Elkies28.K28Q049.datum377.translatedRoot
  t1 := Elkies28.K28Q049.datum378.translatedRoot
  t2 := Elkies28.K28Q049.datum379.translatedRoot
  exponent := Elkies28.K28Q049.datum377.exponent
  root0 := Elkies28.K28Q049.datum377.root
  root1 := Elkies28.K28Q049.datum378.root
  root2 := Elkies28.K28Q049.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37394, by decide⟩ ⟨37395, by decide⟩ ⟨37396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139885) = [(37394, 2), (37395, 2), (37396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum377 (mem186 Elkies28.K28Q049.datum377 hm0) ⟨37394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum378 (mem186 Elkies28.K28Q049.datum378 hm1) ⟨37395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum379 (mem186 Elkies28.K28Q049.datum379 hm2) ⟨37396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139885

namespace Row139886
local instance : Fact (Nat.Prime 446773) := ⟨Elkies28.K28Q049.datum380.prime⟩
noncomputable def split : SplitData 446773 where
  t0 := Elkies28.K28Q049.datum380.translatedRoot
  t1 := Elkies28.K28Q049.datum381.translatedRoot
  t2 := Elkies28.K28Q049.datum382.translatedRoot
  exponent := Elkies28.K28Q049.datum380.exponent
  root0 := Elkies28.K28Q049.datum380.root
  root1 := Elkies28.K28Q049.datum381.root
  root2 := Elkies28.K28Q049.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37397, by decide⟩ ⟨37398, by decide⟩ ⟨37399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139886) = [(37397, 2), (37398, 2), (37399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ Elkies28.K28C186.rawData := by simp [Elkies28.K28C186.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum380 (mem186 Elkies28.K28Q049.datum380 hm0) ⟨37397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum381 (mem186 Elkies28.K28Q049.datum381 hm1) ⟨37398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum382 (mem186 Elkies28.K28Q049.datum382 hm2) ⟨37399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139886

namespace Row139887
local instance : Fact (Nat.Prime 446863) := ⟨Elkies28.K28Q049.datum386.prime⟩
noncomputable def split : SplitData 446863 where
  t0 := Elkies28.K28Q049.datum386.translatedRoot
  t1 := Elkies28.K28Q049.datum387.translatedRoot
  t2 := Elkies28.K28Q049.datum388.translatedRoot
  exponent := Elkies28.K28Q049.datum386.exponent
  root0 := Elkies28.K28Q049.datum386.root
  root1 := Elkies28.K28Q049.datum387.root
  root2 := Elkies28.K28Q049.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37403, by decide⟩ ⟨37404, by decide⟩ ⟨37405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139887) = [(37403, 2), (37404, 2), (37405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum386 (mem187 Elkies28.K28Q049.datum386 hm0) ⟨37403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum387 (mem187 Elkies28.K28Q049.datum387 hm1) ⟨37404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum388 (mem187 Elkies28.K28Q049.datum388 hm2) ⟨37405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139887

namespace Row139888
local instance : Fact (Nat.Prime 447197) := ⟨Elkies28.K28Q050.datum004.prime⟩
noncomputable def split : SplitData 447197 where
  t0 := Elkies28.K28Q050.datum004.translatedRoot
  t1 := Elkies28.K28Q050.datum005.translatedRoot
  t2 := Elkies28.K28Q050.datum006.translatedRoot
  exponent := Elkies28.K28Q050.datum004.exponent
  root0 := Elkies28.K28Q050.datum004.root
  root1 := Elkies28.K28Q050.datum005.root
  root2 := Elkies28.K28Q050.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37421, by decide⟩ ⟨37422, by decide⟩ ⟨37423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139888) = [(37421, 2), (37422, 2), (37423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum004 (mem187 Elkies28.K28Q050.datum004 hm0) ⟨37421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum005 (mem187 Elkies28.K28Q050.datum005 hm1) ⟨37422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum006 (mem187 Elkies28.K28Q050.datum006 hm2) ⟨37423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139888

namespace Row139889
local instance : Fact (Nat.Prime 447233) := ⟨Elkies28.K28Q050.datum008.prime⟩
noncomputable def split : SplitData 447233 where
  t0 := Elkies28.K28Q050.datum008.translatedRoot
  t1 := Elkies28.K28Q050.datum009.translatedRoot
  t2 := Elkies28.K28Q050.datum010.translatedRoot
  exponent := Elkies28.K28Q050.datum008.exponent
  root0 := Elkies28.K28Q050.datum008.root
  root1 := Elkies28.K28Q050.datum009.root
  root2 := Elkies28.K28Q050.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37425, by decide⟩ ⟨37426, by decide⟩ ⟨37427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139889) = [(37425, 2), (37426, 2), (37427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum008 (mem187 Elkies28.K28Q050.datum008 hm0) ⟨37425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum009 (mem187 Elkies28.K28Q050.datum009 hm1) ⟨37426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum010 (mem187 Elkies28.K28Q050.datum010 hm2) ⟨37427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139889

namespace Row139890
local instance : Fact (Nat.Prime 447259) := ⟨Elkies28.K28Q050.datum012.prime⟩
noncomputable def split : SplitData 447259 where
  t0 := Elkies28.K28Q050.datum012.translatedRoot
  t1 := Elkies28.K28Q050.datum013.translatedRoot
  t2 := Elkies28.K28Q050.datum014.translatedRoot
  exponent := Elkies28.K28Q050.datum012.exponent
  root0 := Elkies28.K28Q050.datum012.root
  root1 := Elkies28.K28Q050.datum013.root
  root2 := Elkies28.K28Q050.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37429, by decide⟩ ⟨37430, by decide⟩ ⟨37431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139890) = [(37429, 2), (37430, 2), (37431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum012 (mem187 Elkies28.K28Q050.datum012 hm0) ⟨37429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum013 (mem187 Elkies28.K28Q050.datum013 hm1) ⟨37430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum014 (mem187 Elkies28.K28Q050.datum014 hm2) ⟨37431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139890

namespace Row139891
local instance : Fact (Nat.Prime 447353) := ⟨Elkies28.K28Q050.datum018.prime⟩
noncomputable def split : SplitData 447353 where
  t0 := Elkies28.K28Q050.datum018.translatedRoot
  t1 := Elkies28.K28Q050.datum019.translatedRoot
  t2 := Elkies28.K28Q050.datum020.translatedRoot
  exponent := Elkies28.K28Q050.datum018.exponent
  root0 := Elkies28.K28Q050.datum018.root
  root1 := Elkies28.K28Q050.datum019.root
  root2 := Elkies28.K28Q050.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37435, by decide⟩ ⟨37436, by decide⟩ ⟨37437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139891) = [(37435, 2), (37436, 2), (37437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum018 (mem187 Elkies28.K28Q050.datum018 hm0) ⟨37435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum019 (mem187 Elkies28.K28Q050.datum019 hm1) ⟨37436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum020 (mem187 Elkies28.K28Q050.datum020 hm2) ⟨37437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139891

namespace Row139892
local instance : Fact (Nat.Prime 447409) := ⟨Elkies28.K28Q050.datum022.prime⟩
noncomputable def split : SplitData 447409 where
  t0 := Elkies28.K28Q050.datum022.translatedRoot
  t1 := Elkies28.K28Q050.datum023.translatedRoot
  t2 := Elkies28.K28Q050.datum024.translatedRoot
  exponent := Elkies28.K28Q050.datum022.exponent
  root0 := Elkies28.K28Q050.datum022.root
  root1 := Elkies28.K28Q050.datum023.root
  root2 := Elkies28.K28Q050.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37439, by decide⟩ ⟨37440, by decide⟩ ⟨37441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139892) = [(37439, 2), (37440, 2), (37441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum022 (mem187 Elkies28.K28Q050.datum022 hm0) ⟨37439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum023 (mem187 Elkies28.K28Q050.datum023 hm1) ⟨37440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum024 (mem187 Elkies28.K28Q050.datum024 hm2) ⟨37441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139892

namespace Row139893
local instance : Fact (Nat.Prime 447451) := ⟨Elkies28.K28Q050.datum028.prime⟩
noncomputable def split : SplitData 447451 where
  t0 := Elkies28.K28Q050.datum028.translatedRoot
  t1 := Elkies28.K28Q050.datum029.translatedRoot
  t2 := Elkies28.K28Q050.datum030.translatedRoot
  exponent := Elkies28.K28Q050.datum028.exponent
  root0 := Elkies28.K28Q050.datum028.root
  root1 := Elkies28.K28Q050.datum029.root
  root2 := Elkies28.K28Q050.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37445, by decide⟩ ⟨37446, by decide⟩ ⟨37447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139893) = [(37445, 2), (37446, 2), (37447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum028 (mem187 Elkies28.K28Q050.datum028 hm0) ⟨37445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum029 (mem187 Elkies28.K28Q050.datum029 hm1) ⟨37446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum030 (mem187 Elkies28.K28Q050.datum030 hm2) ⟨37447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139893

namespace Row139894
local instance : Fact (Nat.Prime 447463) := ⟨Elkies28.K28Q050.datum031.prime⟩
noncomputable def split : SplitData 447463 where
  t0 := Elkies28.K28Q050.datum031.translatedRoot
  t1 := Elkies28.K28Q050.datum032.translatedRoot
  t2 := Elkies28.K28Q050.datum033.translatedRoot
  exponent := Elkies28.K28Q050.datum031.exponent
  root0 := Elkies28.K28Q050.datum031.root
  root1 := Elkies28.K28Q050.datum032.root
  root2 := Elkies28.K28Q050.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37448, by decide⟩ ⟨37449, by decide⟩ ⟨37450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139894) = [(37448, 2), (37449, 2), (37450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum031 (mem187 Elkies28.K28Q050.datum031 hm0) ⟨37448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum032 (mem187 Elkies28.K28Q050.datum032 hm1) ⟨37449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum033 (mem187 Elkies28.K28Q050.datum033 hm2) ⟨37450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139894

namespace Row139895
local instance : Fact (Nat.Prime 447571) := ⟨Elkies28.K28Q050.datum036.prime⟩
noncomputable def split : SplitData 447571 where
  t0 := Elkies28.K28Q050.datum036.translatedRoot
  t1 := Elkies28.K28Q050.datum037.translatedRoot
  t2 := Elkies28.K28Q050.datum038.translatedRoot
  exponent := Elkies28.K28Q050.datum036.exponent
  root0 := Elkies28.K28Q050.datum036.root
  root1 := Elkies28.K28Q050.datum037.root
  root2 := Elkies28.K28Q050.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37453, by decide⟩ ⟨37454, by decide⟩ ⟨37455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139895) = [(37453, 2), (37454, 2), (37455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum036 (mem187 Elkies28.K28Q050.datum036 hm0) ⟨37453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum037 (mem187 Elkies28.K28Q050.datum037 hm1) ⟨37454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum038 (mem187 Elkies28.K28Q050.datum038 hm2) ⟨37455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139895

namespace Row139896
local instance : Fact (Nat.Prime 447677) := ⟨Elkies28.K28Q050.datum040.prime⟩
noncomputable def split : SplitData 447677 where
  t0 := Elkies28.K28Q050.datum040.translatedRoot
  t1 := Elkies28.K28Q050.datum041.translatedRoot
  t2 := Elkies28.K28Q050.datum042.translatedRoot
  exponent := Elkies28.K28Q050.datum040.exponent
  root0 := Elkies28.K28Q050.datum040.root
  root1 := Elkies28.K28Q050.datum041.root
  root2 := Elkies28.K28Q050.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37457, by decide⟩ ⟨37458, by decide⟩ ⟨37459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139896) = [(37457, 2), (37458, 2), (37459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum040 (mem187 Elkies28.K28Q050.datum040 hm0) ⟨37457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum041 (mem187 Elkies28.K28Q050.datum041 hm1) ⟨37458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum042 (mem187 Elkies28.K28Q050.datum042 hm2) ⟨37459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139896

namespace Row139897
local instance : Fact (Nat.Prime 447817) := ⟨Elkies28.K28Q050.datum047.prime⟩
noncomputable def split : SplitData 447817 where
  t0 := Elkies28.K28Q050.datum047.translatedRoot
  t1 := Elkies28.K28Q050.datum048.translatedRoot
  t2 := Elkies28.K28Q050.datum049.translatedRoot
  exponent := Elkies28.K28Q050.datum047.exponent
  root0 := Elkies28.K28Q050.datum047.root
  root1 := Elkies28.K28Q050.datum048.root
  root2 := Elkies28.K28Q050.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37464, by decide⟩ ⟨37465, by decide⟩ ⟨37466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139897) = [(37464, 2), (37465, 2), (37466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum047 (mem187 Elkies28.K28Q050.datum047 hm0) ⟨37464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum048 (mem187 Elkies28.K28Q050.datum048 hm1) ⟨37465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum049 (mem187 Elkies28.K28Q050.datum049 hm2) ⟨37466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139897

namespace Row139898
local instance : Fact (Nat.Prime 447823) := ⟨Elkies28.K28Q050.datum050.prime⟩
noncomputable def split : SplitData 447823 where
  t0 := Elkies28.K28Q050.datum050.translatedRoot
  t1 := Elkies28.K28Q050.datum051.translatedRoot
  t2 := Elkies28.K28Q050.datum052.translatedRoot
  exponent := Elkies28.K28Q050.datum050.exponent
  root0 := Elkies28.K28Q050.datum050.root
  root1 := Elkies28.K28Q050.datum051.root
  root2 := Elkies28.K28Q050.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37467, by decide⟩ ⟨37468, by decide⟩ ⟨37469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139898) = [(37467, 2), (37468, 2), (37469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum050 (mem187 Elkies28.K28Q050.datum050 hm0) ⟨37467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum051 (mem187 Elkies28.K28Q050.datum051 hm1) ⟨37468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum052 (mem187 Elkies28.K28Q050.datum052 hm2) ⟨37469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139898

namespace Row139899
local instance : Fact (Nat.Prime 447859) := ⟨Elkies28.K28Q050.datum053.prime⟩
noncomputable def split : SplitData 447859 where
  t0 := Elkies28.K28Q050.datum053.translatedRoot
  t1 := Elkies28.K28Q050.datum054.translatedRoot
  t2 := Elkies28.K28Q050.datum055.translatedRoot
  exponent := Elkies28.K28Q050.datum053.exponent
  root0 := Elkies28.K28Q050.datum053.root
  root1 := Elkies28.K28Q050.datum054.root
  root2 := Elkies28.K28Q050.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37470, by decide⟩ ⟨37471, by decide⟩ ⟨37472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139899) = [(37470, 2), (37471, 2), (37472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum053 (mem187 Elkies28.K28Q050.datum053 hm0) ⟨37470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum054 (mem187 Elkies28.K28Q050.datum054 hm1) ⟨37471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum055 (mem187 Elkies28.K28Q050.datum055 hm2) ⟨37472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139899

namespace Row139900
local instance : Fact (Nat.Prime 447907) := ⟨Elkies28.K28Q050.datum058.prime⟩
noncomputable def split : SplitData 447907 where
  t0 := Elkies28.K28Q050.datum058.translatedRoot
  t1 := Elkies28.K28Q050.datum059.translatedRoot
  t2 := Elkies28.K28Q050.datum060.translatedRoot
  exponent := Elkies28.K28Q050.datum058.exponent
  root0 := Elkies28.K28Q050.datum058.root
  root1 := Elkies28.K28Q050.datum059.root
  root2 := Elkies28.K28Q050.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37475, by decide⟩ ⟨37476, by decide⟩ ⟨37477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139900) = [(37475, 2), (37476, 2), (37477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum058 (mem187 Elkies28.K28Q050.datum058 hm0) ⟨37475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum059 (mem187 Elkies28.K28Q050.datum059 hm1) ⟨37476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum060 (mem187 Elkies28.K28Q050.datum060 hm2) ⟨37477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139900

namespace Row139901
local instance : Fact (Nat.Prime 447943) := ⟨Elkies28.K28Q050.datum061.prime⟩
noncomputable def split : SplitData 447943 where
  t0 := Elkies28.K28Q050.datum061.translatedRoot
  t1 := Elkies28.K28Q050.datum062.translatedRoot
  t2 := Elkies28.K28Q050.datum063.translatedRoot
  exponent := Elkies28.K28Q050.datum061.exponent
  root0 := Elkies28.K28Q050.datum061.root
  root1 := Elkies28.K28Q050.datum062.root
  root2 := Elkies28.K28Q050.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37478, by decide⟩ ⟨37479, by decide⟩ ⟨37480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139901) = [(37478, 2), (37479, 2), (37480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum061 (mem187 Elkies28.K28Q050.datum061 hm0) ⟨37478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum062 (mem187 Elkies28.K28Q050.datum062 hm1) ⟨37479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum063 (mem187 Elkies28.K28Q050.datum063 hm2) ⟨37480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139901

namespace Row139902
local instance : Fact (Nat.Prime 448003) := ⟨Elkies28.K28Q050.datum066.prime⟩
noncomputable def split : SplitData 448003 where
  t0 := Elkies28.K28Q050.datum066.translatedRoot
  t1 := Elkies28.K28Q050.datum067.translatedRoot
  t2 := Elkies28.K28Q050.datum068.translatedRoot
  exponent := Elkies28.K28Q050.datum066.exponent
  root0 := Elkies28.K28Q050.datum066.root
  root1 := Elkies28.K28Q050.datum067.root
  root2 := Elkies28.K28Q050.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37483, by decide⟩ ⟨37484, by decide⟩ ⟨37485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139902) = [(37483, 2), (37484, 2), (37485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum066 (mem187 Elkies28.K28Q050.datum066 hm0) ⟨37483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum067 (mem187 Elkies28.K28Q050.datum067 hm1) ⟨37484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum068 (mem187 Elkies28.K28Q050.datum068 hm2) ⟨37485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139902

namespace Row139903
local instance : Fact (Nat.Prime 448073) := ⟨Elkies28.K28Q050.datum073.prime⟩
noncomputable def split : SplitData 448073 where
  t0 := Elkies28.K28Q050.datum073.translatedRoot
  t1 := Elkies28.K28Q050.datum074.translatedRoot
  t2 := Elkies28.K28Q050.datum075.translatedRoot
  exponent := Elkies28.K28Q050.datum073.exponent
  root0 := Elkies28.K28Q050.datum073.root
  root1 := Elkies28.K28Q050.datum074.root
  root2 := Elkies28.K28Q050.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37490, by decide⟩ ⟨37491, by decide⟩ ⟨37492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139903) = [(37490, 2), (37491, 2), (37492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum073 (mem187 Elkies28.K28Q050.datum073 hm0) ⟨37490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum074 (mem187 Elkies28.K28Q050.datum074 hm1) ⟨37491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum075 (mem187 Elkies28.K28Q050.datum075 hm2) ⟨37492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139903

namespace Row139904
local instance : Fact (Nat.Prime 448157) := ⟨Elkies28.K28Q050.datum077.prime⟩
noncomputable def split : SplitData 448157 where
  t0 := Elkies28.K28Q050.datum077.translatedRoot
  t1 := Elkies28.K28Q050.datum078.translatedRoot
  t2 := Elkies28.K28Q050.datum079.translatedRoot
  exponent := Elkies28.K28Q050.datum077.exponent
  root0 := Elkies28.K28Q050.datum077.root
  root1 := Elkies28.K28Q050.datum078.root
  root2 := Elkies28.K28Q050.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37494, by decide⟩ ⟨37495, by decide⟩ ⟨37496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139904) = [(37494, 2), (37495, 2), (37496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum077 (mem187 Elkies28.K28Q050.datum077 hm0) ⟨37494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum078 (mem187 Elkies28.K28Q050.datum078 hm1) ⟨37495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum079 (mem187 Elkies28.K28Q050.datum079 hm2) ⟨37496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139904

namespace Row139905
local instance : Fact (Nat.Prime 448193) := ⟨Elkies28.K28Q050.datum082.prime⟩
noncomputable def split : SplitData 448193 where
  t0 := Elkies28.K28Q050.datum082.translatedRoot
  t1 := Elkies28.K28Q050.datum083.translatedRoot
  t2 := Elkies28.K28Q050.datum084.translatedRoot
  exponent := Elkies28.K28Q050.datum082.exponent
  root0 := Elkies28.K28Q050.datum082.root
  root1 := Elkies28.K28Q050.datum083.root
  root2 := Elkies28.K28Q050.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37499, by decide⟩ ⟨37500, by decide⟩ ⟨37501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139905) = [(37499, 2), (37500, 2), (37501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum082 (mem187 Elkies28.K28Q050.datum082 hm0) ⟨37499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum083 (mem187 Elkies28.K28Q050.datum083 hm1) ⟨37500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum084 (mem187 Elkies28.K28Q050.datum084 hm2) ⟨37501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139905

namespace Row139906
local instance : Fact (Nat.Prime 448199) := ⟨Elkies28.K28Q050.datum085.prime⟩
noncomputable def split : SplitData 448199 where
  t0 := Elkies28.K28Q050.datum085.translatedRoot
  t1 := Elkies28.K28Q050.datum086.translatedRoot
  t2 := Elkies28.K28Q050.datum087.translatedRoot
  exponent := Elkies28.K28Q050.datum085.exponent
  root0 := Elkies28.K28Q050.datum085.root
  root1 := Elkies28.K28Q050.datum086.root
  root2 := Elkies28.K28Q050.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37502, by decide⟩ ⟨37503, by decide⟩ ⟨37504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139906) = [(37502, 2), (37503, 2), (37504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum085 (mem187 Elkies28.K28Q050.datum085 hm0) ⟨37502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum086 (mem187 Elkies28.K28Q050.datum086 hm1) ⟨37503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum087 (mem187 Elkies28.K28Q050.datum087 hm2) ⟨37504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139906

namespace Row139907
local instance : Fact (Nat.Prime 448451) := ⟨Elkies28.K28Q050.datum094.prime⟩
noncomputable def split : SplitData 448451 where
  t0 := Elkies28.K28Q050.datum094.translatedRoot
  t1 := Elkies28.K28Q050.datum095.translatedRoot
  t2 := Elkies28.K28Q050.datum096.translatedRoot
  exponent := Elkies28.K28Q050.datum094.exponent
  root0 := Elkies28.K28Q050.datum094.root
  root1 := Elkies28.K28Q050.datum095.root
  root2 := Elkies28.K28Q050.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37511, by decide⟩ ⟨37512, by decide⟩ ⟨37513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139907) = [(37511, 2), (37512, 2), (37513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum094 (mem187 Elkies28.K28Q050.datum094 hm0) ⟨37511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum095 (mem187 Elkies28.K28Q050.datum095 hm1) ⟨37512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum096 (mem187 Elkies28.K28Q050.datum096 hm2) ⟨37513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139907

namespace Row139908
local instance : Fact (Nat.Prime 448807) := ⟨Elkies28.K28Q050.datum105.prime⟩
noncomputable def split : SplitData 448807 where
  t0 := Elkies28.K28Q050.datum105.translatedRoot
  t1 := Elkies28.K28Q050.datum106.translatedRoot
  t2 := Elkies28.K28Q050.datum107.translatedRoot
  exponent := Elkies28.K28Q050.datum105.exponent
  root0 := Elkies28.K28Q050.datum105.root
  root1 := Elkies28.K28Q050.datum106.root
  root2 := Elkies28.K28Q050.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37522, by decide⟩ ⟨37523, by decide⟩ ⟨37524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139908) = [(37522, 2), (37523, 2), (37524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum105 (mem187 Elkies28.K28Q050.datum105 hm0) ⟨37522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum106 (mem187 Elkies28.K28Q050.datum106 hm1) ⟨37523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum107 (mem187 Elkies28.K28Q050.datum107 hm2) ⟨37524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139908

namespace Row139909
local instance : Fact (Nat.Prime 448997) := ⟨Elkies28.K28Q050.datum117.prime⟩
noncomputable def split : SplitData 448997 where
  t0 := Elkies28.K28Q050.datum117.translatedRoot
  t1 := Elkies28.K28Q050.datum118.translatedRoot
  t2 := Elkies28.K28Q050.datum119.translatedRoot
  exponent := Elkies28.K28Q050.datum117.exponent
  root0 := Elkies28.K28Q050.datum117.root
  root1 := Elkies28.K28Q050.datum118.root
  root2 := Elkies28.K28Q050.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37534, by decide⟩ ⟨37535, by decide⟩ ⟨37536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139909) = [(37534, 2), (37535, 2), (37536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum117 (mem187 Elkies28.K28Q050.datum117 hm0) ⟨37534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum118 (mem187 Elkies28.K28Q050.datum118 hm1) ⟨37535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum119 (mem187 Elkies28.K28Q050.datum119 hm2) ⟨37536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139909

namespace Row139910
local instance : Fact (Nat.Prime 449003) := ⟨Elkies28.K28Q050.datum121.prime⟩
noncomputable def split : SplitData 449003 where
  t0 := Elkies28.K28Q050.datum121.translatedRoot
  t1 := Elkies28.K28Q050.datum122.translatedRoot
  t2 := Elkies28.K28Q050.datum123.translatedRoot
  exponent := Elkies28.K28Q050.datum121.exponent
  root0 := Elkies28.K28Q050.datum121.root
  root1 := Elkies28.K28Q050.datum122.root
  root2 := Elkies28.K28Q050.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37538, by decide⟩ ⟨37539, by decide⟩ ⟨37540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139910) = [(37538, 2), (37539, 2), (37540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum121 (mem187 Elkies28.K28Q050.datum121 hm0) ⟨37538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum122 (mem187 Elkies28.K28Q050.datum122 hm1) ⟨37539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum123 (mem187 Elkies28.K28Q050.datum123 hm2) ⟨37540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139910

namespace Row139911
local instance : Fact (Nat.Prime 449201) := ⟨Elkies28.K28Q050.datum135.prime⟩
noncomputable def split : SplitData 449201 where
  t0 := Elkies28.K28Q050.datum135.translatedRoot
  t1 := Elkies28.K28Q050.datum136.translatedRoot
  t2 := Elkies28.K28Q050.datum137.translatedRoot
  exponent := Elkies28.K28Q050.datum135.exponent
  root0 := Elkies28.K28Q050.datum135.root
  root1 := Elkies28.K28Q050.datum136.root
  root2 := Elkies28.K28Q050.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37552, by decide⟩ ⟨37553, by decide⟩ ⟨37554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139911) = [(37552, 2), (37553, 2), (37554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum135 (mem187 Elkies28.K28Q050.datum135 hm0) ⟨37552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum136 (mem187 Elkies28.K28Q050.datum136 hm1) ⟨37553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum137 (mem187 Elkies28.K28Q050.datum137 hm2) ⟨37554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139911

namespace Row139912
local instance : Fact (Nat.Prime 449269) := ⟨Elkies28.K28Q050.datum141.prime⟩
noncomputable def split : SplitData 449269 where
  t0 := Elkies28.K28Q050.datum141.translatedRoot
  t1 := Elkies28.K28Q050.datum142.translatedRoot
  t2 := Elkies28.K28Q050.datum143.translatedRoot
  exponent := Elkies28.K28Q050.datum141.exponent
  root0 := Elkies28.K28Q050.datum141.root
  root1 := Elkies28.K28Q050.datum142.root
  root2 := Elkies28.K28Q050.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37558, by decide⟩ ⟨37559, by decide⟩ ⟨37560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139912) = [(37558, 2), (37559, 2), (37560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum141 (mem187 Elkies28.K28Q050.datum141 hm0) ⟨37558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum142 (mem187 Elkies28.K28Q050.datum142 hm1) ⟨37559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum143 (mem187 Elkies28.K28Q050.datum143 hm2) ⟨37560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139912

namespace Row139913
local instance : Fact (Nat.Prime 449287) := ⟨Elkies28.K28Q050.datum144.prime⟩
noncomputable def split : SplitData 449287 where
  t0 := Elkies28.K28Q050.datum144.translatedRoot
  t1 := Elkies28.K28Q050.datum145.translatedRoot
  t2 := Elkies28.K28Q050.datum146.translatedRoot
  exponent := Elkies28.K28Q050.datum144.exponent
  root0 := Elkies28.K28Q050.datum144.root
  root1 := Elkies28.K28Q050.datum145.root
  root2 := Elkies28.K28Q050.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37561, by decide⟩ ⟨37562, by decide⟩ ⟨37563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139913) = [(37561, 2), (37562, 2), (37563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum144 (mem187 Elkies28.K28Q050.datum144 hm0) ⟨37561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum145 (mem187 Elkies28.K28Q050.datum145 hm1) ⟨37562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum146 (mem187 Elkies28.K28Q050.datum146 hm2) ⟨37563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139913

namespace Row139914
local instance : Fact (Nat.Prime 449353) := ⟨Elkies28.K28Q050.datum148.prime⟩
noncomputable def split : SplitData 449353 where
  t0 := Elkies28.K28Q050.datum148.translatedRoot
  t1 := Elkies28.K28Q050.datum149.translatedRoot
  t2 := Elkies28.K28Q050.datum150.translatedRoot
  exponent := Elkies28.K28Q050.datum148.exponent
  root0 := Elkies28.K28Q050.datum148.root
  root1 := Elkies28.K28Q050.datum149.root
  root2 := Elkies28.K28Q050.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37565, by decide⟩ ⟨37566, by decide⟩ ⟨37567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139914) = [(37565, 2), (37566, 2), (37567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum148 (mem187 Elkies28.K28Q050.datum148 hm0) ⟨37565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum149 (mem187 Elkies28.K28Q050.datum149 hm1) ⟨37566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum150 (mem187 Elkies28.K28Q050.datum150 hm2) ⟨37567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139914

namespace Row139915
local instance : Fact (Nat.Prime 449437) := ⟨Elkies28.K28Q050.datum156.prime⟩
noncomputable def split : SplitData 449437 where
  t0 := Elkies28.K28Q050.datum156.translatedRoot
  t1 := Elkies28.K28Q050.datum157.translatedRoot
  t2 := Elkies28.K28Q050.datum158.translatedRoot
  exponent := Elkies28.K28Q050.datum156.exponent
  root0 := Elkies28.K28Q050.datum156.root
  root1 := Elkies28.K28Q050.datum157.root
  root2 := Elkies28.K28Q050.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37573, by decide⟩ ⟨37574, by decide⟩ ⟨37575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139915) = [(37573, 2), (37574, 2), (37575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum156 (mem187 Elkies28.K28Q050.datum156 hm0) ⟨37573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum157 (mem187 Elkies28.K28Q050.datum157 hm1) ⟨37574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum158 (mem187 Elkies28.K28Q050.datum158 hm2) ⟨37575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139915

namespace Row139916
local instance : Fact (Nat.Prime 449549) := ⟨Elkies28.K28Q050.datum163.prime⟩
noncomputable def split : SplitData 449549 where
  t0 := Elkies28.K28Q050.datum163.translatedRoot
  t1 := Elkies28.K28Q050.datum164.translatedRoot
  t2 := Elkies28.K28Q050.datum165.translatedRoot
  exponent := Elkies28.K28Q050.datum163.exponent
  root0 := Elkies28.K28Q050.datum163.root
  root1 := Elkies28.K28Q050.datum164.root
  root2 := Elkies28.K28Q050.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37580, by decide⟩ ⟨37581, by decide⟩ ⟨37582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139916) = [(37580, 2), (37581, 2), (37582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum163 (mem187 Elkies28.K28Q050.datum163 hm0) ⟨37580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum164 (mem187 Elkies28.K28Q050.datum164 hm1) ⟨37581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum165 (mem187 Elkies28.K28Q050.datum165 hm2) ⟨37582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139916

namespace Row139917
local instance : Fact (Nat.Prime 449591) := ⟨Elkies28.K28Q050.datum168.prime⟩
noncomputable def split : SplitData 449591 where
  t0 := Elkies28.K28Q050.datum168.translatedRoot
  t1 := Elkies28.K28Q050.datum169.translatedRoot
  t2 := Elkies28.K28Q050.datum170.translatedRoot
  exponent := Elkies28.K28Q050.datum168.exponent
  root0 := Elkies28.K28Q050.datum168.root
  root1 := Elkies28.K28Q050.datum169.root
  root2 := Elkies28.K28Q050.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37585, by decide⟩ ⟨37586, by decide⟩ ⟨37587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139917) = [(37585, 2), (37586, 2), (37587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum168 (mem187 Elkies28.K28Q050.datum168 hm0) ⟨37585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum169 (mem187 Elkies28.K28Q050.datum169 hm1) ⟨37586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum170 (mem187 Elkies28.K28Q050.datum170 hm2) ⟨37587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139917

namespace Row139918
local instance : Fact (Nat.Prime 449663) := ⟨Elkies28.K28Q050.datum174.prime⟩
noncomputable def split : SplitData 449663 where
  t0 := Elkies28.K28Q050.datum174.translatedRoot
  t1 := Elkies28.K28Q050.datum175.translatedRoot
  t2 := Elkies28.K28Q050.datum176.translatedRoot
  exponent := Elkies28.K28Q050.datum174.exponent
  root0 := Elkies28.K28Q050.datum174.root
  root1 := Elkies28.K28Q050.datum175.root
  root2 := Elkies28.K28Q050.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37591, by decide⟩ ⟨37592, by decide⟩ ⟨37593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139918) = [(37591, 2), (37592, 2), (37593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum174 (mem187 Elkies28.K28Q050.datum174 hm0) ⟨37591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum175 (mem187 Elkies28.K28Q050.datum175 hm1) ⟨37592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum176 (mem187 Elkies28.K28Q050.datum176 hm2) ⟨37593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139918

namespace Row139919
local instance : Fact (Nat.Prime 449689) := ⟨Elkies28.K28Q050.datum179.prime⟩
noncomputable def split : SplitData 449689 where
  t0 := Elkies28.K28Q050.datum179.translatedRoot
  t1 := Elkies28.K28Q050.datum180.translatedRoot
  t2 := Elkies28.K28Q050.datum181.translatedRoot
  exponent := Elkies28.K28Q050.datum179.exponent
  root0 := Elkies28.K28Q050.datum179.root
  root1 := Elkies28.K28Q050.datum180.root
  root2 := Elkies28.K28Q050.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37596, by decide⟩ ⟨37597, by decide⟩ ⟨37598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139919) = [(37596, 2), (37597, 2), (37598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ Elkies28.K28C187.rawData := by simp [Elkies28.K28C187.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum179 (mem187 Elkies28.K28Q050.datum179 hm0) ⟨37596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum180 (mem187 Elkies28.K28Q050.datum180 hm1) ⟨37597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum181 (mem187 Elkies28.K28Q050.datum181 hm2) ⟨37598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139919

namespace Row139920
local instance : Fact (Nat.Prime 449759) := ⟨Elkies28.K28Q050.datum184.prime⟩
noncomputable def split : SplitData 449759 where
  t0 := Elkies28.K28Q050.datum184.translatedRoot
  t1 := Elkies28.K28Q050.datum185.translatedRoot
  t2 := Elkies28.K28Q050.datum186.translatedRoot
  exponent := Elkies28.K28Q050.datum184.exponent
  root0 := Elkies28.K28Q050.datum184.root
  root1 := Elkies28.K28Q050.datum185.root
  root2 := Elkies28.K28Q050.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37601, by decide⟩ ⟨37602, by decide⟩ ⟨37603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139920) = [(37601, 2), (37602, 2), (37603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum184 (mem188 Elkies28.K28Q050.datum184 hm0) ⟨37601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum185 (mem188 Elkies28.K28Q050.datum185 hm1) ⟨37602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum186 (mem188 Elkies28.K28Q050.datum186 hm2) ⟨37603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139920

namespace Row139921
local instance : Fact (Nat.Prime 449773) := ⟨Elkies28.K28Q050.datum188.prime⟩
noncomputable def split : SplitData 449773 where
  t0 := Elkies28.K28Q050.datum188.translatedRoot
  t1 := Elkies28.K28Q050.datum189.translatedRoot
  t2 := Elkies28.K28Q050.datum190.translatedRoot
  exponent := Elkies28.K28Q050.datum188.exponent
  root0 := Elkies28.K28Q050.datum188.root
  root1 := Elkies28.K28Q050.datum189.root
  root2 := Elkies28.K28Q050.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37605, by decide⟩ ⟨37606, by decide⟩ ⟨37607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139921) = [(37605, 2), (37606, 2), (37607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum188 (mem188 Elkies28.K28Q050.datum188 hm0) ⟨37605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum189 (mem188 Elkies28.K28Q050.datum189 hm1) ⟨37606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum190 (mem188 Elkies28.K28Q050.datum190 hm2) ⟨37607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139921

namespace Row139922
local instance : Fact (Nat.Prime 449921) := ⟨Elkies28.K28Q050.datum195.prime⟩
noncomputable def split : SplitData 449921 where
  t0 := Elkies28.K28Q050.datum195.translatedRoot
  t1 := Elkies28.K28Q050.datum196.translatedRoot
  t2 := Elkies28.K28Q050.datum197.translatedRoot
  exponent := Elkies28.K28Q050.datum195.exponent
  root0 := Elkies28.K28Q050.datum195.root
  root1 := Elkies28.K28Q050.datum196.root
  root2 := Elkies28.K28Q050.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37612, by decide⟩ ⟨37613, by decide⟩ ⟨37614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139922) = [(37612, 2), (37613, 2), (37614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum195 (mem188 Elkies28.K28Q050.datum195 hm0) ⟨37612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum196 (mem188 Elkies28.K28Q050.datum196 hm1) ⟨37613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum197 (mem188 Elkies28.K28Q050.datum197 hm2) ⟨37614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139922

namespace Row139923
local instance : Fact (Nat.Prime 449959) := ⟨Elkies28.K28Q050.datum200.prime⟩
noncomputable def split : SplitData 449959 where
  t0 := Elkies28.K28Q050.datum200.translatedRoot
  t1 := Elkies28.K28Q050.datum201.translatedRoot
  t2 := Elkies28.K28Q050.datum202.translatedRoot
  exponent := Elkies28.K28Q050.datum200.exponent
  root0 := Elkies28.K28Q050.datum200.root
  root1 := Elkies28.K28Q050.datum201.root
  root2 := Elkies28.K28Q050.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37617, by decide⟩ ⟨37618, by decide⟩ ⟨37619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139923) = [(37617, 2), (37618, 2), (37619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum200 (mem188 Elkies28.K28Q050.datum200 hm0) ⟨37617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum201 (mem188 Elkies28.K28Q050.datum201 hm1) ⟨37618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum202 (mem188 Elkies28.K28Q050.datum202 hm2) ⟨37619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139923

namespace Row139924
local instance : Fact (Nat.Prime 450137) := ⟨Elkies28.K28Q050.datum212.prime⟩
noncomputable def split : SplitData 450137 where
  t0 := Elkies28.K28Q050.datum212.translatedRoot
  t1 := Elkies28.K28Q050.datum213.translatedRoot
  t2 := Elkies28.K28Q050.datum214.translatedRoot
  exponent := Elkies28.K28Q050.datum212.exponent
  root0 := Elkies28.K28Q050.datum212.root
  root1 := Elkies28.K28Q050.datum213.root
  root2 := Elkies28.K28Q050.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37629, by decide⟩ ⟨37630, by decide⟩ ⟨37631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139924) = [(37629, 2), (37630, 2), (37631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum212 (mem188 Elkies28.K28Q050.datum212 hm0) ⟨37629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum213 (mem188 Elkies28.K28Q050.datum213 hm1) ⟨37630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum214 (mem188 Elkies28.K28Q050.datum214 hm2) ⟨37631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139924

namespace Row139925
local instance : Fact (Nat.Prime 450161) := ⟨Elkies28.K28Q050.datum215.prime⟩
noncomputable def split : SplitData 450161 where
  t0 := Elkies28.K28Q050.datum215.translatedRoot
  t1 := Elkies28.K28Q050.datum216.translatedRoot
  t2 := Elkies28.K28Q050.datum217.translatedRoot
  exponent := Elkies28.K28Q050.datum215.exponent
  root0 := Elkies28.K28Q050.datum215.root
  root1 := Elkies28.K28Q050.datum216.root
  root2 := Elkies28.K28Q050.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37632, by decide⟩ ⟨37633, by decide⟩ ⟨37634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139925) = [(37632, 2), (37633, 2), (37634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum215 (mem188 Elkies28.K28Q050.datum215 hm0) ⟨37632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum216 (mem188 Elkies28.K28Q050.datum216 hm1) ⟨37633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum217 (mem188 Elkies28.K28Q050.datum217 hm2) ⟨37634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139925

namespace Row139926
local instance : Fact (Nat.Prime 450169) := ⟨Elkies28.K28Q050.datum218.prime⟩
noncomputable def split : SplitData 450169 where
  t0 := Elkies28.K28Q050.datum218.translatedRoot
  t1 := Elkies28.K28Q050.datum219.translatedRoot
  t2 := Elkies28.K28Q050.datum220.translatedRoot
  exponent := Elkies28.K28Q050.datum218.exponent
  root0 := Elkies28.K28Q050.datum218.root
  root1 := Elkies28.K28Q050.datum219.root
  root2 := Elkies28.K28Q050.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37635, by decide⟩ ⟨37636, by decide⟩ ⟨37637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139926) = [(37635, 2), (37636, 2), (37637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum218 (mem188 Elkies28.K28Q050.datum218 hm0) ⟨37635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum219 (mem188 Elkies28.K28Q050.datum219 hm1) ⟨37636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum220 (mem188 Elkies28.K28Q050.datum220 hm2) ⟨37637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139926

namespace Row139927
local instance : Fact (Nat.Prime 450193) := ⟨Elkies28.K28Q050.datum221.prime⟩
noncomputable def split : SplitData 450193 where
  t0 := Elkies28.K28Q050.datum221.translatedRoot
  t1 := Elkies28.K28Q050.datum222.translatedRoot
  t2 := Elkies28.K28Q050.datum223.translatedRoot
  exponent := Elkies28.K28Q050.datum221.exponent
  root0 := Elkies28.K28Q050.datum221.root
  root1 := Elkies28.K28Q050.datum222.root
  root2 := Elkies28.K28Q050.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37638, by decide⟩ ⟨37639, by decide⟩ ⟨37640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139927) = [(37638, 2), (37639, 2), (37640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum221 (mem188 Elkies28.K28Q050.datum221 hm0) ⟨37638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum222 (mem188 Elkies28.K28Q050.datum222 hm1) ⟨37639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum223 (mem188 Elkies28.K28Q050.datum223 hm2) ⟨37640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139927

namespace Row139928
local instance : Fact (Nat.Prime 450209) := ⟨Elkies28.K28Q050.datum224.prime⟩
noncomputable def split : SplitData 450209 where
  t0 := Elkies28.K28Q050.datum224.translatedRoot
  t1 := Elkies28.K28Q050.datum225.translatedRoot
  t2 := Elkies28.K28Q050.datum226.translatedRoot
  exponent := Elkies28.K28Q050.datum224.exponent
  root0 := Elkies28.K28Q050.datum224.root
  root1 := Elkies28.K28Q050.datum225.root
  root2 := Elkies28.K28Q050.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37641, by decide⟩ ⟨37642, by decide⟩ ⟨37643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139928) = [(37641, 2), (37642, 2), (37643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum224 (mem188 Elkies28.K28Q050.datum224 hm0) ⟨37641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum225 (mem188 Elkies28.K28Q050.datum225 hm1) ⟨37642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum226 (mem188 Elkies28.K28Q050.datum226 hm2) ⟨37643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139928

namespace Row139929
local instance : Fact (Nat.Prime 450311) := ⟨Elkies28.K28Q050.datum231.prime⟩
noncomputable def split : SplitData 450311 where
  t0 := Elkies28.K28Q050.datum231.translatedRoot
  t1 := Elkies28.K28Q050.datum232.translatedRoot
  t2 := Elkies28.K28Q050.datum233.translatedRoot
  exponent := Elkies28.K28Q050.datum231.exponent
  root0 := Elkies28.K28Q050.datum231.root
  root1 := Elkies28.K28Q050.datum232.root
  root2 := Elkies28.K28Q050.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37648, by decide⟩ ⟨37649, by decide⟩ ⟨37650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139929) = [(37648, 2), (37649, 2), (37650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum231 (mem188 Elkies28.K28Q050.datum231 hm0) ⟨37648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum232 (mem188 Elkies28.K28Q050.datum232 hm1) ⟨37649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum233 (mem188 Elkies28.K28Q050.datum233 hm2) ⟨37650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139929

namespace Row139930
local instance : Fact (Nat.Prime 450413) := ⟨Elkies28.K28Q050.datum241.prime⟩
noncomputable def split : SplitData 450413 where
  t0 := Elkies28.K28Q050.datum241.translatedRoot
  t1 := Elkies28.K28Q050.datum242.translatedRoot
  t2 := Elkies28.K28Q050.datum243.translatedRoot
  exponent := Elkies28.K28Q050.datum241.exponent
  root0 := Elkies28.K28Q050.datum241.root
  root1 := Elkies28.K28Q050.datum242.root
  root2 := Elkies28.K28Q050.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37658, by decide⟩ ⟨37659, by decide⟩ ⟨37660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139930) = [(37658, 2), (37659, 2), (37660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum241 (mem188 Elkies28.K28Q050.datum241 hm0) ⟨37658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum242 (mem188 Elkies28.K28Q050.datum242 hm1) ⟨37659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum243 (mem188 Elkies28.K28Q050.datum243 hm2) ⟨37660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139930

namespace Row139931
local instance : Fact (Nat.Prime 450431) := ⟨Elkies28.K28Q050.datum245.prime⟩
noncomputable def split : SplitData 450431 where
  t0 := Elkies28.K28Q050.datum245.translatedRoot
  t1 := Elkies28.K28Q050.datum246.translatedRoot
  t2 := Elkies28.K28Q050.datum247.translatedRoot
  exponent := Elkies28.K28Q050.datum245.exponent
  root0 := Elkies28.K28Q050.datum245.root
  root1 := Elkies28.K28Q050.datum246.root
  root2 := Elkies28.K28Q050.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37662, by decide⟩ ⟨37663, by decide⟩ ⟨37664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139931) = [(37662, 2), (37663, 2), (37664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum245 (mem188 Elkies28.K28Q050.datum245 hm0) ⟨37662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum246 (mem188 Elkies28.K28Q050.datum246 hm1) ⟨37663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum247 (mem188 Elkies28.K28Q050.datum247 hm2) ⟨37664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139931

namespace Row139932
local instance : Fact (Nat.Prime 450533) := ⟨Elkies28.K28Q050.datum251.prime⟩
noncomputable def split : SplitData 450533 where
  t0 := Elkies28.K28Q050.datum251.translatedRoot
  t1 := Elkies28.K28Q050.datum252.translatedRoot
  t2 := Elkies28.K28Q050.datum253.translatedRoot
  exponent := Elkies28.K28Q050.datum251.exponent
  root0 := Elkies28.K28Q050.datum251.root
  root1 := Elkies28.K28Q050.datum252.root
  root2 := Elkies28.K28Q050.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37668, by decide⟩ ⟨37669, by decide⟩ ⟨37670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139932) = [(37668, 2), (37669, 2), (37670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum251 (mem188 Elkies28.K28Q050.datum251 hm0) ⟨37668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum252 (mem188 Elkies28.K28Q050.datum252 hm1) ⟨37669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum253 (mem188 Elkies28.K28Q050.datum253 hm2) ⟨37670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139932

namespace Row139933
local instance : Fact (Nat.Prime 450563) := ⟨Elkies28.K28Q050.datum254.prime⟩
noncomputable def split : SplitData 450563 where
  t0 := Elkies28.K28Q050.datum254.translatedRoot
  t1 := Elkies28.K28Q050.datum255.translatedRoot
  t2 := Elkies28.K28Q050.datum256.translatedRoot
  exponent := Elkies28.K28Q050.datum254.exponent
  root0 := Elkies28.K28Q050.datum254.root
  root1 := Elkies28.K28Q050.datum255.root
  root2 := Elkies28.K28Q050.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37671, by decide⟩ ⟨37672, by decide⟩ ⟨37673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139933) = [(37671, 2), (37672, 2), (37673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum254 (mem188 Elkies28.K28Q050.datum254 hm0) ⟨37671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum255 (mem188 Elkies28.K28Q050.datum255 hm1) ⟨37672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum256 (mem188 Elkies28.K28Q050.datum256 hm2) ⟨37673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139933

namespace Row139934
local instance : Fact (Nat.Prime 450581) := ⟨Elkies28.K28Q050.datum257.prime⟩
noncomputable def split : SplitData 450581 where
  t0 := Elkies28.K28Q050.datum257.translatedRoot
  t1 := Elkies28.K28Q050.datum258.translatedRoot
  t2 := Elkies28.K28Q050.datum259.translatedRoot
  exponent := Elkies28.K28Q050.datum257.exponent
  root0 := Elkies28.K28Q050.datum257.root
  root1 := Elkies28.K28Q050.datum258.root
  root2 := Elkies28.K28Q050.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37674, by decide⟩ ⟨37675, by decide⟩ ⟨37676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139934) = [(37674, 2), (37675, 2), (37676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum257 (mem188 Elkies28.K28Q050.datum257 hm0) ⟨37674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum258 (mem188 Elkies28.K28Q050.datum258 hm1) ⟨37675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum259 (mem188 Elkies28.K28Q050.datum259 hm2) ⟨37676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139934

namespace Row139935
local instance : Fact (Nat.Prime 450677) := ⟨Elkies28.K28Q050.datum264.prime⟩
noncomputable def split : SplitData 450677 where
  t0 := Elkies28.K28Q050.datum264.translatedRoot
  t1 := Elkies28.K28Q050.datum265.translatedRoot
  t2 := Elkies28.K28Q050.datum266.translatedRoot
  exponent := Elkies28.K28Q050.datum264.exponent
  root0 := Elkies28.K28Q050.datum264.root
  root1 := Elkies28.K28Q050.datum265.root
  root2 := Elkies28.K28Q050.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37681, by decide⟩ ⟨37682, by decide⟩ ⟨37683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139935) = [(37681, 2), (37682, 2), (37683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum264 (mem188 Elkies28.K28Q050.datum264 hm0) ⟨37681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum265 (mem188 Elkies28.K28Q050.datum265 hm1) ⟨37682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum266 (mem188 Elkies28.K28Q050.datum266 hm2) ⟨37683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139935

namespace Row139936
local instance : Fact (Nat.Prime 450707) := ⟨Elkies28.K28Q050.datum267.prime⟩
noncomputable def split : SplitData 450707 where
  t0 := Elkies28.K28Q050.datum267.translatedRoot
  t1 := Elkies28.K28Q050.datum268.translatedRoot
  t2 := Elkies28.K28Q050.datum269.translatedRoot
  exponent := Elkies28.K28Q050.datum267.exponent
  root0 := Elkies28.K28Q050.datum267.root
  root1 := Elkies28.K28Q050.datum268.root
  root2 := Elkies28.K28Q050.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37684, by decide⟩ ⟨37685, by decide⟩ ⟨37686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139936) = [(37684, 2), (37685, 2), (37686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum267 (mem188 Elkies28.K28Q050.datum267 hm0) ⟨37684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum268 (mem188 Elkies28.K28Q050.datum268 hm1) ⟨37685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum269 (mem188 Elkies28.K28Q050.datum269 hm2) ⟨37686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139936

namespace Row139937
local instance : Fact (Nat.Prime 450799) := ⟨Elkies28.K28Q050.datum271.prime⟩
noncomputable def split : SplitData 450799 where
  t0 := Elkies28.K28Q050.datum271.translatedRoot
  t1 := Elkies28.K28Q050.datum272.translatedRoot
  t2 := Elkies28.K28Q050.datum273.translatedRoot
  exponent := Elkies28.K28Q050.datum271.exponent
  root0 := Elkies28.K28Q050.datum271.root
  root1 := Elkies28.K28Q050.datum272.root
  root2 := Elkies28.K28Q050.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37688, by decide⟩ ⟨37689, by decide⟩ ⟨37690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139937) = [(37688, 2), (37689, 2), (37690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum271 (mem188 Elkies28.K28Q050.datum271 hm0) ⟨37688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum272 (mem188 Elkies28.K28Q050.datum272 hm1) ⟨37689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum273 (mem188 Elkies28.K28Q050.datum273 hm2) ⟨37690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139937

namespace Row139938
local instance : Fact (Nat.Prime 450811) := ⟨Elkies28.K28Q050.datum276.prime⟩
noncomputable def split : SplitData 450811 where
  t0 := Elkies28.K28Q050.datum276.translatedRoot
  t1 := Elkies28.K28Q050.datum277.translatedRoot
  t2 := Elkies28.K28Q050.datum278.translatedRoot
  exponent := Elkies28.K28Q050.datum276.exponent
  root0 := Elkies28.K28Q050.datum276.root
  root1 := Elkies28.K28Q050.datum277.root
  root2 := Elkies28.K28Q050.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37693, by decide⟩ ⟨37694, by decide⟩ ⟨37695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139938) = [(37693, 2), (37694, 2), (37695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum276 (mem188 Elkies28.K28Q050.datum276 hm0) ⟨37693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum277 (mem188 Elkies28.K28Q050.datum277 hm1) ⟨37694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum278 (mem188 Elkies28.K28Q050.datum278 hm2) ⟨37695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139938

namespace Row139939
local instance : Fact (Nat.Prime 450839) := ⟨Elkies28.K28Q050.datum281.prime⟩
noncomputable def split : SplitData 450839 where
  t0 := Elkies28.K28Q050.datum281.translatedRoot
  t1 := Elkies28.K28Q050.datum282.translatedRoot
  t2 := Elkies28.K28Q050.datum283.translatedRoot
  exponent := Elkies28.K28Q050.datum281.exponent
  root0 := Elkies28.K28Q050.datum281.root
  root1 := Elkies28.K28Q050.datum282.root
  root2 := Elkies28.K28Q050.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37698, by decide⟩ ⟨37699, by decide⟩ ⟨37700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139939) = [(37698, 2), (37699, 2), (37700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum281 (mem188 Elkies28.K28Q050.datum281 hm0) ⟨37698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum282 (mem188 Elkies28.K28Q050.datum282 hm1) ⟨37699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum283 (mem188 Elkies28.K28Q050.datum283 hm2) ⟨37700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139939

namespace Row139940
local instance : Fact (Nat.Prime 450949) := ⟨Elkies28.K28Q050.datum291.prime⟩
noncomputable def split : SplitData 450949 where
  t0 := Elkies28.K28Q050.datum291.translatedRoot
  t1 := Elkies28.K28Q050.datum292.translatedRoot
  t2 := Elkies28.K28Q050.datum293.translatedRoot
  exponent := Elkies28.K28Q050.datum291.exponent
  root0 := Elkies28.K28Q050.datum291.root
  root1 := Elkies28.K28Q050.datum292.root
  root2 := Elkies28.K28Q050.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37708, by decide⟩ ⟨37709, by decide⟩ ⟨37710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139940) = [(37708, 2), (37709, 2), (37710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum291 (mem188 Elkies28.K28Q050.datum291 hm0) ⟨37708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum292 (mem188 Elkies28.K28Q050.datum292 hm1) ⟨37709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum293 (mem188 Elkies28.K28Q050.datum293 hm2) ⟨37710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139940

namespace Row139941
local instance : Fact (Nat.Prime 450971) := ⟨Elkies28.K28Q050.datum294.prime⟩
noncomputable def split : SplitData 450971 where
  t0 := Elkies28.K28Q050.datum294.translatedRoot
  t1 := Elkies28.K28Q050.datum295.translatedRoot
  t2 := Elkies28.K28Q050.datum296.translatedRoot
  exponent := Elkies28.K28Q050.datum294.exponent
  root0 := Elkies28.K28Q050.datum294.root
  root1 := Elkies28.K28Q050.datum295.root
  root2 := Elkies28.K28Q050.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37711, by decide⟩ ⟨37712, by decide⟩ ⟨37713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139941) = [(37711, 2), (37712, 2), (37713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum294 (mem188 Elkies28.K28Q050.datum294 hm0) ⟨37711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum295 (mem188 Elkies28.K28Q050.datum295 hm1) ⟨37712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum296 (mem188 Elkies28.K28Q050.datum296 hm2) ⟨37713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139941

namespace Row139942
local instance : Fact (Nat.Prime 451039) := ⟨Elkies28.K28Q050.datum298.prime⟩
noncomputable def split : SplitData 451039 where
  t0 := Elkies28.K28Q050.datum298.translatedRoot
  t1 := Elkies28.K28Q050.datum299.translatedRoot
  t2 := Elkies28.K28Q050.datum300.translatedRoot
  exponent := Elkies28.K28Q050.datum298.exponent
  root0 := Elkies28.K28Q050.datum298.root
  root1 := Elkies28.K28Q050.datum299.root
  root2 := Elkies28.K28Q050.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37715, by decide⟩ ⟨37716, by decide⟩ ⟨37717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139942) = [(37715, 2), (37716, 2), (37717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum298 (mem188 Elkies28.K28Q050.datum298 hm0) ⟨37715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum299 (mem188 Elkies28.K28Q050.datum299 hm1) ⟨37716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum300 (mem188 Elkies28.K28Q050.datum300 hm2) ⟨37717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139942

namespace Row139943
local instance : Fact (Nat.Prime 451093) := ⟨Elkies28.K28Q050.datum304.prime⟩
noncomputable def split : SplitData 451093 where
  t0 := Elkies28.K28Q050.datum304.translatedRoot
  t1 := Elkies28.K28Q050.datum305.translatedRoot
  t2 := Elkies28.K28Q050.datum306.translatedRoot
  exponent := Elkies28.K28Q050.datum304.exponent
  root0 := Elkies28.K28Q050.datum304.root
  root1 := Elkies28.K28Q050.datum305.root
  root2 := Elkies28.K28Q050.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37721, by decide⟩ ⟨37722, by decide⟩ ⟨37723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139943) = [(37721, 2), (37722, 2), (37723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum304 (mem188 Elkies28.K28Q050.datum304 hm0) ⟨37721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum305 (mem188 Elkies28.K28Q050.datum305 hm1) ⟨37722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum306 (mem188 Elkies28.K28Q050.datum306 hm2) ⟨37723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139943

namespace Row139944
local instance : Fact (Nat.Prime 451097) := ⟨Elkies28.K28Q050.datum307.prime⟩
noncomputable def split : SplitData 451097 where
  t0 := Elkies28.K28Q050.datum307.translatedRoot
  t1 := Elkies28.K28Q050.datum308.translatedRoot
  t2 := Elkies28.K28Q050.datum309.translatedRoot
  exponent := Elkies28.K28Q050.datum307.exponent
  root0 := Elkies28.K28Q050.datum307.root
  root1 := Elkies28.K28Q050.datum308.root
  root2 := Elkies28.K28Q050.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37724, by decide⟩ ⟨37725, by decide⟩ ⟨37726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139944) = [(37724, 2), (37725, 2), (37726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum307 (mem188 Elkies28.K28Q050.datum307 hm0) ⟨37724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum308 (mem188 Elkies28.K28Q050.datum308 hm1) ⟨37725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum309 (mem188 Elkies28.K28Q050.datum309 hm2) ⟨37726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139944

namespace Row139945
local instance : Fact (Nat.Prime 451177) := ⟨Elkies28.K28Q050.datum311.prime⟩
noncomputable def split : SplitData 451177 where
  t0 := Elkies28.K28Q050.datum311.translatedRoot
  t1 := Elkies28.K28Q050.datum312.translatedRoot
  t2 := Elkies28.K28Q050.datum313.translatedRoot
  exponent := Elkies28.K28Q050.datum311.exponent
  root0 := Elkies28.K28Q050.datum311.root
  root1 := Elkies28.K28Q050.datum312.root
  root2 := Elkies28.K28Q050.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37728, by decide⟩ ⟨37729, by decide⟩ ⟨37730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139945) = [(37728, 2), (37729, 2), (37730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum311 (mem188 Elkies28.K28Q050.datum311 hm0) ⟨37728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum312 (mem188 Elkies28.K28Q050.datum312 hm1) ⟨37729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum313 (mem188 Elkies28.K28Q050.datum313 hm2) ⟨37730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139945

namespace Row139946
local instance : Fact (Nat.Prime 451181) := ⟨Elkies28.K28Q050.datum314.prime⟩
noncomputable def split : SplitData 451181 where
  t0 := Elkies28.K28Q050.datum314.translatedRoot
  t1 := Elkies28.K28Q050.datum315.translatedRoot
  t2 := Elkies28.K28Q050.datum316.translatedRoot
  exponent := Elkies28.K28Q050.datum314.exponent
  root0 := Elkies28.K28Q050.datum314.root
  root1 := Elkies28.K28Q050.datum315.root
  root2 := Elkies28.K28Q050.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37731, by decide⟩ ⟨37732, by decide⟩ ⟨37733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139946) = [(37731, 2), (37732, 2), (37733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum314 (mem188 Elkies28.K28Q050.datum314 hm0) ⟨37731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum315 (mem188 Elkies28.K28Q050.datum315 hm1) ⟨37732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum316 (mem188 Elkies28.K28Q050.datum316 hm2) ⟨37733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139946

namespace Row139947
local instance : Fact (Nat.Prime 451709) := ⟨Elkies28.K28Q050.datum336.prime⟩
noncomputable def split : SplitData 451709 where
  t0 := Elkies28.K28Q050.datum336.translatedRoot
  t1 := Elkies28.K28Q050.datum337.translatedRoot
  t2 := Elkies28.K28Q050.datum338.translatedRoot
  exponent := Elkies28.K28Q050.datum336.exponent
  root0 := Elkies28.K28Q050.datum336.root
  root1 := Elkies28.K28Q050.datum337.root
  root2 := Elkies28.K28Q050.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37753, by decide⟩ ⟨37754, by decide⟩ ⟨37755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139947) = [(37753, 2), (37754, 2), (37755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ Elkies28.K28C188.rawData := by simp [Elkies28.K28C188.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q050.datum336 (mem188 Elkies28.K28Q050.datum336 hm0) ⟨37753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum337 (mem188 Elkies28.K28Q050.datum337 hm1) ⟨37754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q050.datum338 (mem188 Elkies28.K28Q050.datum338 hm2) ⟨37755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139947

def part000 : List (Fin 149155) := [rowFin 139848, rowFin 139849, rowFin 139850, rowFin 139851, rowFin 139852, rowFin 139853, rowFin 139854, rowFin 139855, rowFin 139856, rowFin 139857]

def part001 : List (Fin 149155) := [rowFin 139858, rowFin 139859, rowFin 139860, rowFin 139861, rowFin 139862, rowFin 139863, rowFin 139864, rowFin 139865, rowFin 139866, rowFin 139867]

def part002 : List (Fin 149155) := [rowFin 139868, rowFin 139869, rowFin 139870, rowFin 139871, rowFin 139872, rowFin 139873, rowFin 139874, rowFin 139875, rowFin 139876, rowFin 139877]

def part003 : List (Fin 149155) := [rowFin 139878, rowFin 139879, rowFin 139880, rowFin 139881, rowFin 139882, rowFin 139883, rowFin 139884, rowFin 139885, rowFin 139886, rowFin 139887]

def part004 : List (Fin 149155) := [rowFin 139888, rowFin 139889, rowFin 139890, rowFin 139891, rowFin 139892, rowFin 139893, rowFin 139894, rowFin 139895, rowFin 139896, rowFin 139897]

def part005 : List (Fin 149155) := [rowFin 139898, rowFin 139899, rowFin 139900, rowFin 139901, rowFin 139902, rowFin 139903, rowFin 139904, rowFin 139905, rowFin 139906, rowFin 139907]

def part006 : List (Fin 149155) := [rowFin 139908, rowFin 139909, rowFin 139910, rowFin 139911, rowFin 139912, rowFin 139913, rowFin 139914, rowFin 139915, rowFin 139916, rowFin 139917]

def part007 : List (Fin 149155) := [rowFin 139918, rowFin 139919, rowFin 139920, rowFin 139921, rowFin 139922, rowFin 139923, rowFin 139924, rowFin 139925, rowFin 139926, rowFin 139927]

def part008 : List (Fin 149155) := [rowFin 139928, rowFin 139929, rowFin 139930, rowFin 139931, rowFin 139932, rowFin 139933, rowFin 139934, rowFin 139935, rowFin 139936, rowFin 139937]

def part009 : List (Fin 149155) := [rowFin 139938, rowFin 139939, rowFin 139940, rowFin 139941, rowFin 139942, rowFin 139943, rowFin 139944, rowFin 139945, rowFin 139946, rowFin 139947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139848.done (And.intro Row139849.done (And.intro Row139850.done (And.intro Row139851.done (And.intro Row139852.done (And.intro Row139853.done (And.intro Row139854.done (And.intro Row139855.done (And.intro Row139856.done (Row139857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139858.done (And.intro Row139859.done (And.intro Row139860.done (And.intro Row139861.done (And.intro Row139862.done (And.intro Row139863.done (And.intro Row139864.done (And.intro Row139865.done (And.intro Row139866.done (Row139867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139868.done (And.intro Row139869.done (And.intro Row139870.done (And.intro Row139871.done (And.intro Row139872.done (And.intro Row139873.done (And.intro Row139874.done (And.intro Row139875.done (And.intro Row139876.done (Row139877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139878.done (And.intro Row139879.done (And.intro Row139880.done (And.intro Row139881.done (And.intro Row139882.done (And.intro Row139883.done (And.intro Row139884.done (And.intro Row139885.done (And.intro Row139886.done (Row139887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139888.done (And.intro Row139889.done (And.intro Row139890.done (And.intro Row139891.done (And.intro Row139892.done (And.intro Row139893.done (And.intro Row139894.done (And.intro Row139895.done (And.intro Row139896.done (Row139897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139898.done (And.intro Row139899.done (And.intro Row139900.done (And.intro Row139901.done (And.intro Row139902.done (And.intro Row139903.done (And.intro Row139904.done (And.intro Row139905.done (And.intro Row139906.done (Row139907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139908.done (And.intro Row139909.done (And.intro Row139910.done (And.intro Row139911.done (And.intro Row139912.done (And.intro Row139913.done (And.intro Row139914.done (And.intro Row139915.done (And.intro Row139916.done (Row139917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139918.done (And.intro Row139919.done (And.intro Row139920.done (And.intro Row139921.done (And.intro Row139922.done (And.intro Row139923.done (And.intro Row139924.done (And.intro Row139925.done (And.intro Row139926.done (Row139927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139928.done (And.intro Row139929.done (And.intro Row139930.done (And.intro Row139931.done (And.intro Row139932.done (And.intro Row139933.done (And.intro Row139934.done (And.intro Row139935.done (And.intro Row139936.done (Row139937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139938.done (And.intro Row139939.done (And.intro Row139940.done (And.intro Row139941.done (And.intro Row139942.done (And.intro Row139943.done (And.intro Row139944.done (And.intro Row139945.done (And.intro Row139946.done (Row139947.done)))))))))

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
end Elkies28.ScalarShards.G063
