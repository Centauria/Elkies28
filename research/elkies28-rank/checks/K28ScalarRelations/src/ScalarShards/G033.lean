import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q004
import roots.K28Q005

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G033
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem095 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C095.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))

private lemma mem096 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C096.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem097 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C097.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem098 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C098.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row136848
local instance : Fact (Nat.Prime 214351) := ⟨Elkies28.K28Q004.datum138.prime⟩
noncomputable def split : SplitData 214351 where
  t0 := Elkies28.K28Q004.datum138.translatedRoot
  t1 := Elkies28.K28Q004.datum139.translatedRoot
  t2 := Elkies28.K28Q004.datum140.translatedRoot
  exponent := Elkies28.K28Q004.datum138.exponent
  root0 := Elkies28.K28Q004.datum138.root
  root1 := Elkies28.K28Q004.datum139.root
  root2 := Elkies28.K28Q004.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19155, by decide⟩ ⟨19156, by decide⟩ ⟨19157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136848) = [(19155, 2), (19156, 2), (19157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum138 (mem095 Elkies28.K28Q004.datum138 hm0) ⟨19155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum139 (mem095 Elkies28.K28Q004.datum139 hm1) ⟨19156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum140 (mem095 Elkies28.K28Q004.datum140 hm2) ⟨19157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136848

namespace Row136849
local instance : Fact (Nat.Prime 214433) := ⟨Elkies28.K28Q004.datum143.prime⟩
noncomputable def split : SplitData 214433 where
  t0 := Elkies28.K28Q004.datum143.translatedRoot
  t1 := Elkies28.K28Q004.datum144.translatedRoot
  t2 := Elkies28.K28Q004.datum145.translatedRoot
  exponent := Elkies28.K28Q004.datum143.exponent
  root0 := Elkies28.K28Q004.datum143.root
  root1 := Elkies28.K28Q004.datum144.root
  root2 := Elkies28.K28Q004.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19160, by decide⟩ ⟨19161, by decide⟩ ⟨19162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136849) = [(19160, 2), (19161, 2), (19162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum143 (mem095 Elkies28.K28Q004.datum143 hm0) ⟨19160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum144 (mem095 Elkies28.K28Q004.datum144 hm1) ⟨19161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum145 (mem095 Elkies28.K28Q004.datum145 hm2) ⟨19162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136849

namespace Row136850
local instance : Fact (Nat.Prime 214451) := ⟨Elkies28.K28Q004.datum147.prime⟩
noncomputable def split : SplitData 214451 where
  t0 := Elkies28.K28Q004.datum147.translatedRoot
  t1 := Elkies28.K28Q004.datum148.translatedRoot
  t2 := Elkies28.K28Q004.datum149.translatedRoot
  exponent := Elkies28.K28Q004.datum147.exponent
  root0 := Elkies28.K28Q004.datum147.root
  root1 := Elkies28.K28Q004.datum148.root
  root2 := Elkies28.K28Q004.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19164, by decide⟩ ⟨19165, by decide⟩ ⟨19166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136850) = [(19164, 2), (19165, 2), (19166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum147 (mem095 Elkies28.K28Q004.datum147 hm0) ⟨19164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum148 (mem095 Elkies28.K28Q004.datum148 hm1) ⟨19165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum149 (mem095 Elkies28.K28Q004.datum149 hm2) ⟨19166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136850

namespace Row136851
local instance : Fact (Nat.Prime 214507) := ⟨Elkies28.K28Q004.datum154.prime⟩
noncomputable def split : SplitData 214507 where
  t0 := Elkies28.K28Q004.datum154.translatedRoot
  t1 := Elkies28.K28Q004.datum155.translatedRoot
  t2 := Elkies28.K28Q004.datum156.translatedRoot
  exponent := Elkies28.K28Q004.datum154.exponent
  root0 := Elkies28.K28Q004.datum154.root
  root1 := Elkies28.K28Q004.datum155.root
  root2 := Elkies28.K28Q004.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19171, by decide⟩ ⟨19172, by decide⟩ ⟨19173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136851) = [(19171, 2), (19172, 2), (19173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum154 (mem095 Elkies28.K28Q004.datum154 hm0) ⟨19171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum155 (mem095 Elkies28.K28Q004.datum155 hm1) ⟨19172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum156 (mem095 Elkies28.K28Q004.datum156 hm2) ⟨19173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136851

namespace Row136852
local instance : Fact (Nat.Prime 214589) := ⟨Elkies28.K28Q004.datum161.prime⟩
noncomputable def split : SplitData 214589 where
  t0 := Elkies28.K28Q004.datum161.translatedRoot
  t1 := Elkies28.K28Q004.datum162.translatedRoot
  t2 := Elkies28.K28Q004.datum163.translatedRoot
  exponent := Elkies28.K28Q004.datum161.exponent
  root0 := Elkies28.K28Q004.datum161.root
  root1 := Elkies28.K28Q004.datum162.root
  root2 := Elkies28.K28Q004.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19178, by decide⟩ ⟨19179, by decide⟩ ⟨19180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136852) = [(19178, 2), (19179, 2), (19180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum161 (mem095 Elkies28.K28Q004.datum161 hm0) ⟨19178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum162 (mem095 Elkies28.K28Q004.datum162 hm1) ⟨19179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum163 (mem095 Elkies28.K28Q004.datum163 hm2) ⟨19180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136852

namespace Row136853
local instance : Fact (Nat.Prime 214667) := ⟨Elkies28.K28Q004.datum166.prime⟩
noncomputable def split : SplitData 214667 where
  t0 := Elkies28.K28Q004.datum166.translatedRoot
  t1 := Elkies28.K28Q004.datum167.translatedRoot
  t2 := Elkies28.K28Q004.datum168.translatedRoot
  exponent := Elkies28.K28Q004.datum166.exponent
  root0 := Elkies28.K28Q004.datum166.root
  root1 := Elkies28.K28Q004.datum167.root
  root2 := Elkies28.K28Q004.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19183, by decide⟩ ⟨19184, by decide⟩ ⟨19185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136853) = [(19183, 2), (19184, 2), (19185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum166 (mem095 Elkies28.K28Q004.datum166 hm0) ⟨19183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum167 (mem095 Elkies28.K28Q004.datum167 hm1) ⟨19184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum168 (mem095 Elkies28.K28Q004.datum168 hm2) ⟨19185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136853

namespace Row136854
local instance : Fact (Nat.Prime 214729) := ⟨Elkies28.K28Q004.datum170.prime⟩
noncomputable def split : SplitData 214729 where
  t0 := Elkies28.K28Q004.datum170.translatedRoot
  t1 := Elkies28.K28Q004.datum171.translatedRoot
  t2 := Elkies28.K28Q004.datum172.translatedRoot
  exponent := Elkies28.K28Q004.datum170.exponent
  root0 := Elkies28.K28Q004.datum170.root
  root1 := Elkies28.K28Q004.datum171.root
  root2 := Elkies28.K28Q004.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19187, by decide⟩ ⟨19188, by decide⟩ ⟨19189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136854) = [(19187, 2), (19188, 2), (19189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum170 (mem095 Elkies28.K28Q004.datum170 hm0) ⟨19187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum171 (mem095 Elkies28.K28Q004.datum171 hm1) ⟨19188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum172 (mem095 Elkies28.K28Q004.datum172 hm2) ⟨19189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136854

namespace Row136855
local instance : Fact (Nat.Prime 214849) := ⟨Elkies28.K28Q004.datum182.prime⟩
noncomputable def split : SplitData 214849 where
  t0 := Elkies28.K28Q004.datum182.translatedRoot
  t1 := Elkies28.K28Q004.datum183.translatedRoot
  t2 := Elkies28.K28Q004.datum184.translatedRoot
  exponent := Elkies28.K28Q004.datum182.exponent
  root0 := Elkies28.K28Q004.datum182.root
  root1 := Elkies28.K28Q004.datum183.root
  root2 := Elkies28.K28Q004.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19199, by decide⟩ ⟨19200, by decide⟩ ⟨19201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136855) = [(19199, 2), (19200, 2), (19201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ Elkies28.K28C095.rawData := by simp [Elkies28.K28C095.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum182 (mem095 Elkies28.K28Q004.datum182 hm0) ⟨19199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum183 (mem096 Elkies28.K28Q004.datum183 hm1) ⟨19200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum184 (mem096 Elkies28.K28Q004.datum184 hm2) ⟨19201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136855

namespace Row136856
local instance : Fact (Nat.Prime 215077) := ⟨Elkies28.K28Q004.datum190.prime⟩
noncomputable def split : SplitData 215077 where
  t0 := Elkies28.K28Q004.datum190.translatedRoot
  t1 := Elkies28.K28Q004.datum191.translatedRoot
  t2 := Elkies28.K28Q004.datum192.translatedRoot
  exponent := Elkies28.K28Q004.datum190.exponent
  root0 := Elkies28.K28Q004.datum190.root
  root1 := Elkies28.K28Q004.datum191.root
  root2 := Elkies28.K28Q004.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19207, by decide⟩ ⟨19208, by decide⟩ ⟨19209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136856) = [(19207, 2), (19208, 2), (19209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum190 (mem096 Elkies28.K28Q004.datum190 hm0) ⟨19207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum191 (mem096 Elkies28.K28Q004.datum191 hm1) ⟨19208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum192 (mem096 Elkies28.K28Q004.datum192 hm2) ⟨19209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136856

namespace Row136857
local instance : Fact (Nat.Prime 215141) := ⟨Elkies28.K28Q004.datum195.prime⟩
noncomputable def split : SplitData 215141 where
  t0 := Elkies28.K28Q004.datum195.translatedRoot
  t1 := Elkies28.K28Q004.datum196.translatedRoot
  t2 := Elkies28.K28Q004.datum197.translatedRoot
  exponent := Elkies28.K28Q004.datum195.exponent
  root0 := Elkies28.K28Q004.datum195.root
  root1 := Elkies28.K28Q004.datum196.root
  root2 := Elkies28.K28Q004.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19212, by decide⟩ ⟨19213, by decide⟩ ⟨19214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136857) = [(19212, 2), (19213, 2), (19214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum195 (mem096 Elkies28.K28Q004.datum195 hm0) ⟨19212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum196 (mem096 Elkies28.K28Q004.datum196 hm1) ⟨19213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum197 (mem096 Elkies28.K28Q004.datum197 hm2) ⟨19214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136857

namespace Row136858
local instance : Fact (Nat.Prime 215279) := ⟨Elkies28.K28Q004.datum203.prime⟩
noncomputable def split : SplitData 215279 where
  t0 := Elkies28.K28Q004.datum203.translatedRoot
  t1 := Elkies28.K28Q004.datum204.translatedRoot
  t2 := Elkies28.K28Q004.datum205.translatedRoot
  exponent := Elkies28.K28Q004.datum203.exponent
  root0 := Elkies28.K28Q004.datum203.root
  root1 := Elkies28.K28Q004.datum204.root
  root2 := Elkies28.K28Q004.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19220, by decide⟩ ⟨19221, by decide⟩ ⟨19222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136858) = [(19220, 2), (19221, 2), (19222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum203 (mem096 Elkies28.K28Q004.datum203 hm0) ⟨19220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum204 (mem096 Elkies28.K28Q004.datum204 hm1) ⟨19221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum205 (mem096 Elkies28.K28Q004.datum205 hm2) ⟨19222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136858

namespace Row136859
local instance : Fact (Nat.Prime 215297) := ⟨Elkies28.K28Q004.datum206.prime⟩
noncomputable def split : SplitData 215297 where
  t0 := Elkies28.K28Q004.datum206.translatedRoot
  t1 := Elkies28.K28Q004.datum207.translatedRoot
  t2 := Elkies28.K28Q004.datum208.translatedRoot
  exponent := Elkies28.K28Q004.datum206.exponent
  root0 := Elkies28.K28Q004.datum206.root
  root1 := Elkies28.K28Q004.datum207.root
  root2 := Elkies28.K28Q004.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19223, by decide⟩ ⟨19224, by decide⟩ ⟨19225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136859) = [(19223, 2), (19224, 2), (19225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum206 (mem096 Elkies28.K28Q004.datum206 hm0) ⟨19223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum207 (mem096 Elkies28.K28Q004.datum207 hm1) ⟨19224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum208 (mem096 Elkies28.K28Q004.datum208 hm2) ⟨19225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136859

namespace Row136860
local instance : Fact (Nat.Prime 215317) := ⟨Elkies28.K28Q004.datum210.prime⟩
noncomputable def split : SplitData 215317 where
  t0 := Elkies28.K28Q004.datum210.translatedRoot
  t1 := Elkies28.K28Q004.datum211.translatedRoot
  t2 := Elkies28.K28Q004.datum212.translatedRoot
  exponent := Elkies28.K28Q004.datum210.exponent
  root0 := Elkies28.K28Q004.datum210.root
  root1 := Elkies28.K28Q004.datum211.root
  root2 := Elkies28.K28Q004.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19227, by decide⟩ ⟨19228, by decide⟩ ⟨19229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136860) = [(19227, 2), (19228, 2), (19229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum210 (mem096 Elkies28.K28Q004.datum210 hm0) ⟨19227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum211 (mem096 Elkies28.K28Q004.datum211 hm1) ⟨19228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum212 (mem096 Elkies28.K28Q004.datum212 hm2) ⟨19229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136860

namespace Row136861
local instance : Fact (Nat.Prime 215351) := ⟨Elkies28.K28Q004.datum214.prime⟩
noncomputable def split : SplitData 215351 where
  t0 := Elkies28.K28Q004.datum214.translatedRoot
  t1 := Elkies28.K28Q004.datum215.translatedRoot
  t2 := Elkies28.K28Q004.datum216.translatedRoot
  exponent := Elkies28.K28Q004.datum214.exponent
  root0 := Elkies28.K28Q004.datum214.root
  root1 := Elkies28.K28Q004.datum215.root
  root2 := Elkies28.K28Q004.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19231, by decide⟩ ⟨19232, by decide⟩ ⟨19233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136861) = [(19231, 2), (19232, 2), (19233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum214 (mem096 Elkies28.K28Q004.datum214 hm0) ⟨19231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum215 (mem096 Elkies28.K28Q004.datum215 hm1) ⟨19232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum216 (mem096 Elkies28.K28Q004.datum216 hm2) ⟨19233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136861

namespace Row136862
local instance : Fact (Nat.Prime 215417) := ⟨Elkies28.K28Q004.datum220.prime⟩
noncomputable def split : SplitData 215417 where
  t0 := Elkies28.K28Q004.datum220.translatedRoot
  t1 := Elkies28.K28Q004.datum221.translatedRoot
  t2 := Elkies28.K28Q004.datum222.translatedRoot
  exponent := Elkies28.K28Q004.datum220.exponent
  root0 := Elkies28.K28Q004.datum220.root
  root1 := Elkies28.K28Q004.datum221.root
  root2 := Elkies28.K28Q004.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19237, by decide⟩ ⟨19238, by decide⟩ ⟨19239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136862) = [(19237, 2), (19238, 2), (19239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum220 (mem096 Elkies28.K28Q004.datum220 hm0) ⟨19237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum221 (mem096 Elkies28.K28Q004.datum221 hm1) ⟨19238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum222 (mem096 Elkies28.K28Q004.datum222 hm2) ⟨19239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136862

namespace Row136863
local instance : Fact (Nat.Prime 215483) := ⟨Elkies28.K28Q004.datum227.prime⟩
noncomputable def split : SplitData 215483 where
  t0 := Elkies28.K28Q004.datum227.translatedRoot
  t1 := Elkies28.K28Q004.datum228.translatedRoot
  t2 := Elkies28.K28Q004.datum229.translatedRoot
  exponent := Elkies28.K28Q004.datum227.exponent
  root0 := Elkies28.K28Q004.datum227.root
  root1 := Elkies28.K28Q004.datum228.root
  root2 := Elkies28.K28Q004.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19244, by decide⟩ ⟨19245, by decide⟩ ⟨19246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136863) = [(19244, 2), (19245, 2), (19246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum227 (mem096 Elkies28.K28Q004.datum227 hm0) ⟨19244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum228 (mem096 Elkies28.K28Q004.datum228 hm1) ⟨19245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum229 (mem096 Elkies28.K28Q004.datum229 hm2) ⟨19246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136863

namespace Row136864
local instance : Fact (Nat.Prime 215507) := ⟨Elkies28.K28Q004.datum231.prime⟩
noncomputable def split : SplitData 215507 where
  t0 := Elkies28.K28Q004.datum231.translatedRoot
  t1 := Elkies28.K28Q004.datum232.translatedRoot
  t2 := Elkies28.K28Q004.datum233.translatedRoot
  exponent := Elkies28.K28Q004.datum231.exponent
  root0 := Elkies28.K28Q004.datum231.root
  root1 := Elkies28.K28Q004.datum232.root
  root2 := Elkies28.K28Q004.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19248, by decide⟩ ⟨19249, by decide⟩ ⟨19250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136864) = [(19248, 2), (19249, 2), (19250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum231 (mem096 Elkies28.K28Q004.datum231 hm0) ⟨19248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum232 (mem096 Elkies28.K28Q004.datum232 hm1) ⟨19249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum233 (mem096 Elkies28.K28Q004.datum233 hm2) ⟨19250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136864

namespace Row136865
local instance : Fact (Nat.Prime 215521) := ⟨Elkies28.K28Q004.datum234.prime⟩
noncomputable def split : SplitData 215521 where
  t0 := Elkies28.K28Q004.datum234.translatedRoot
  t1 := Elkies28.K28Q004.datum235.translatedRoot
  t2 := Elkies28.K28Q004.datum236.translatedRoot
  exponent := Elkies28.K28Q004.datum234.exponent
  root0 := Elkies28.K28Q004.datum234.root
  root1 := Elkies28.K28Q004.datum235.root
  root2 := Elkies28.K28Q004.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19251, by decide⟩ ⟨19252, by decide⟩ ⟨19253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136865) = [(19251, 2), (19252, 2), (19253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum234 (mem096 Elkies28.K28Q004.datum234 hm0) ⟨19251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum235 (mem096 Elkies28.K28Q004.datum235 hm1) ⟨19252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum236 (mem096 Elkies28.K28Q004.datum236 hm2) ⟨19253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136865

namespace Row136866
local instance : Fact (Nat.Prime 215687) := ⟨Elkies28.K28Q004.datum244.prime⟩
noncomputable def split : SplitData 215687 where
  t0 := Elkies28.K28Q004.datum244.translatedRoot
  t1 := Elkies28.K28Q004.datum245.translatedRoot
  t2 := Elkies28.K28Q004.datum246.translatedRoot
  exponent := Elkies28.K28Q004.datum244.exponent
  root0 := Elkies28.K28Q004.datum244.root
  root1 := Elkies28.K28Q004.datum245.root
  root2 := Elkies28.K28Q004.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19261, by decide⟩ ⟨19262, by decide⟩ ⟨19263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136866) = [(19261, 2), (19262, 2), (19263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum244 (mem096 Elkies28.K28Q004.datum244 hm0) ⟨19261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum245 (mem096 Elkies28.K28Q004.datum245 hm1) ⟨19262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum246 (mem096 Elkies28.K28Q004.datum246 hm2) ⟨19263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136866

namespace Row136867
local instance : Fact (Nat.Prime 215737) := ⟨Elkies28.K28Q004.datum249.prime⟩
noncomputable def split : SplitData 215737 where
  t0 := Elkies28.K28Q004.datum249.translatedRoot
  t1 := Elkies28.K28Q004.datum250.translatedRoot
  t2 := Elkies28.K28Q004.datum251.translatedRoot
  exponent := Elkies28.K28Q004.datum249.exponent
  root0 := Elkies28.K28Q004.datum249.root
  root1 := Elkies28.K28Q004.datum250.root
  root2 := Elkies28.K28Q004.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19266, by decide⟩ ⟨19267, by decide⟩ ⟨19268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136867) = [(19266, 2), (19267, 2), (19268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum249 (mem096 Elkies28.K28Q004.datum249 hm0) ⟨19266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum250 (mem096 Elkies28.K28Q004.datum250 hm1) ⟨19267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum251 (mem096 Elkies28.K28Q004.datum251 hm2) ⟨19268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136867

namespace Row136868
local instance : Fact (Nat.Prime 215797) := ⟨Elkies28.K28Q004.datum253.prime⟩
noncomputable def split : SplitData 215797 where
  t0 := Elkies28.K28Q004.datum253.translatedRoot
  t1 := Elkies28.K28Q004.datum254.translatedRoot
  t2 := Elkies28.K28Q004.datum255.translatedRoot
  exponent := Elkies28.K28Q004.datum253.exponent
  root0 := Elkies28.K28Q004.datum253.root
  root1 := Elkies28.K28Q004.datum254.root
  root2 := Elkies28.K28Q004.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19270, by decide⟩ ⟨19271, by decide⟩ ⟨19272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136868) = [(19270, 2), (19271, 2), (19272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum253 (mem096 Elkies28.K28Q004.datum253 hm0) ⟨19270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum254 (mem096 Elkies28.K28Q004.datum254 hm1) ⟨19271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum255 (mem096 Elkies28.K28Q004.datum255 hm2) ⟨19272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136868

namespace Row136869
local instance : Fact (Nat.Prime 215857) := ⟨Elkies28.K28Q004.datum260.prime⟩
noncomputable def split : SplitData 215857 where
  t0 := Elkies28.K28Q004.datum260.translatedRoot
  t1 := Elkies28.K28Q004.datum261.translatedRoot
  t2 := Elkies28.K28Q004.datum262.translatedRoot
  exponent := Elkies28.K28Q004.datum260.exponent
  root0 := Elkies28.K28Q004.datum260.root
  root1 := Elkies28.K28Q004.datum261.root
  root2 := Elkies28.K28Q004.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19277, by decide⟩ ⟨19278, by decide⟩ ⟨19279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136869) = [(19277, 2), (19278, 2), (19279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum260 (mem096 Elkies28.K28Q004.datum260 hm0) ⟨19277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum261 (mem096 Elkies28.K28Q004.datum261 hm1) ⟨19278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum262 (mem096 Elkies28.K28Q004.datum262 hm2) ⟨19279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136869

namespace Row136870
local instance : Fact (Nat.Prime 215863) := ⟨Elkies28.K28Q004.datum263.prime⟩
noncomputable def split : SplitData 215863 where
  t0 := Elkies28.K28Q004.datum263.translatedRoot
  t1 := Elkies28.K28Q004.datum264.translatedRoot
  t2 := Elkies28.K28Q004.datum265.translatedRoot
  exponent := Elkies28.K28Q004.datum263.exponent
  root0 := Elkies28.K28Q004.datum263.root
  root1 := Elkies28.K28Q004.datum264.root
  root2 := Elkies28.K28Q004.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19280, by decide⟩ ⟨19281, by decide⟩ ⟨19282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136870) = [(19280, 2), (19281, 2), (19282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum263 (mem096 Elkies28.K28Q004.datum263 hm0) ⟨19280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum264 (mem096 Elkies28.K28Q004.datum264 hm1) ⟨19281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum265 (mem096 Elkies28.K28Q004.datum265 hm2) ⟨19282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136870

namespace Row136871
local instance : Fact (Nat.Prime 215899) := ⟨Elkies28.K28Q004.datum266.prime⟩
noncomputable def split : SplitData 215899 where
  t0 := Elkies28.K28Q004.datum266.translatedRoot
  t1 := Elkies28.K28Q004.datum267.translatedRoot
  t2 := Elkies28.K28Q004.datum268.translatedRoot
  exponent := Elkies28.K28Q004.datum266.exponent
  root0 := Elkies28.K28Q004.datum266.root
  root1 := Elkies28.K28Q004.datum267.root
  root2 := Elkies28.K28Q004.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19283, by decide⟩ ⟨19284, by decide⟩ ⟨19285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136871) = [(19283, 2), (19284, 2), (19285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum266 (mem096 Elkies28.K28Q004.datum266 hm0) ⟨19283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum267 (mem096 Elkies28.K28Q004.datum267 hm1) ⟨19284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum268 (mem096 Elkies28.K28Q004.datum268 hm2) ⟨19285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136871

namespace Row136872
local instance : Fact (Nat.Prime 215939) := ⟨Elkies28.K28Q004.datum270.prime⟩
noncomputable def split : SplitData 215939 where
  t0 := Elkies28.K28Q004.datum270.translatedRoot
  t1 := Elkies28.K28Q004.datum271.translatedRoot
  t2 := Elkies28.K28Q004.datum272.translatedRoot
  exponent := Elkies28.K28Q004.datum270.exponent
  root0 := Elkies28.K28Q004.datum270.root
  root1 := Elkies28.K28Q004.datum271.root
  root2 := Elkies28.K28Q004.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19287, by decide⟩ ⟨19288, by decide⟩ ⟨19289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136872) = [(19287, 2), (19288, 2), (19289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum270 (mem096 Elkies28.K28Q004.datum270 hm0) ⟨19287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum271 (mem096 Elkies28.K28Q004.datum271 hm1) ⟨19288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum272 (mem096 Elkies28.K28Q004.datum272 hm2) ⟨19289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136872

namespace Row136873
local instance : Fact (Nat.Prime 215981) := ⟨Elkies28.K28Q004.datum274.prime⟩
noncomputable def split : SplitData 215981 where
  t0 := Elkies28.K28Q004.datum274.translatedRoot
  t1 := Elkies28.K28Q004.datum275.translatedRoot
  t2 := Elkies28.K28Q004.datum276.translatedRoot
  exponent := Elkies28.K28Q004.datum274.exponent
  root0 := Elkies28.K28Q004.datum274.root
  root1 := Elkies28.K28Q004.datum275.root
  root2 := Elkies28.K28Q004.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19291, by decide⟩ ⟨19292, by decide⟩ ⟨19293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136873) = [(19291, 2), (19292, 2), (19293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum274 (mem096 Elkies28.K28Q004.datum274 hm0) ⟨19291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum275 (mem096 Elkies28.K28Q004.datum275 hm1) ⟨19292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum276 (mem096 Elkies28.K28Q004.datum276 hm2) ⟨19293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136873

namespace Row136874
local instance : Fact (Nat.Prime 216173) := ⟨Elkies28.K28Q004.datum286.prime⟩
noncomputable def split : SplitData 216173 where
  t0 := Elkies28.K28Q004.datum286.translatedRoot
  t1 := Elkies28.K28Q004.datum287.translatedRoot
  t2 := Elkies28.K28Q004.datum288.translatedRoot
  exponent := Elkies28.K28Q004.datum286.exponent
  root0 := Elkies28.K28Q004.datum286.root
  root1 := Elkies28.K28Q004.datum287.root
  root2 := Elkies28.K28Q004.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19303, by decide⟩ ⟨19304, by decide⟩ ⟨19305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136874) = [(19303, 2), (19304, 2), (19305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum286 (mem096 Elkies28.K28Q004.datum286 hm0) ⟨19303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum287 (mem096 Elkies28.K28Q004.datum287 hm1) ⟨19304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum288 (mem096 Elkies28.K28Q004.datum288 hm2) ⟨19305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136874

namespace Row136875
local instance : Fact (Nat.Prime 216179) := ⟨Elkies28.K28Q004.datum289.prime⟩
noncomputable def split : SplitData 216179 where
  t0 := Elkies28.K28Q004.datum289.translatedRoot
  t1 := Elkies28.K28Q004.datum290.translatedRoot
  t2 := Elkies28.K28Q004.datum291.translatedRoot
  exponent := Elkies28.K28Q004.datum289.exponent
  root0 := Elkies28.K28Q004.datum289.root
  root1 := Elkies28.K28Q004.datum290.root
  root2 := Elkies28.K28Q004.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19306, by decide⟩ ⟨19307, by decide⟩ ⟨19308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136875) = [(19306, 2), (19307, 2), (19308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum289 (mem096 Elkies28.K28Q004.datum289 hm0) ⟨19306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum290 (mem096 Elkies28.K28Q004.datum290 hm1) ⟨19307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum291 (mem096 Elkies28.K28Q004.datum291 hm2) ⟨19308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136875

namespace Row136876
local instance : Fact (Nat.Prime 216211) := ⟨Elkies28.K28Q004.datum292.prime⟩
noncomputable def split : SplitData 216211 where
  t0 := Elkies28.K28Q004.datum292.translatedRoot
  t1 := Elkies28.K28Q004.datum293.translatedRoot
  t2 := Elkies28.K28Q004.datum294.translatedRoot
  exponent := Elkies28.K28Q004.datum292.exponent
  root0 := Elkies28.K28Q004.datum292.root
  root1 := Elkies28.K28Q004.datum293.root
  root2 := Elkies28.K28Q004.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19309, by decide⟩ ⟨19310, by decide⟩ ⟨19311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136876) = [(19309, 2), (19310, 2), (19311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum292 (mem096 Elkies28.K28Q004.datum292 hm0) ⟨19309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum293 (mem096 Elkies28.K28Q004.datum293 hm1) ⟨19310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum294 (mem096 Elkies28.K28Q004.datum294 hm2) ⟨19311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136876

namespace Row136877
local instance : Fact (Nat.Prime 216263) := ⟨Elkies28.K28Q004.datum298.prime⟩
noncomputable def split : SplitData 216263 where
  t0 := Elkies28.K28Q004.datum298.translatedRoot
  t1 := Elkies28.K28Q004.datum299.translatedRoot
  t2 := Elkies28.K28Q004.datum300.translatedRoot
  exponent := Elkies28.K28Q004.datum298.exponent
  root0 := Elkies28.K28Q004.datum298.root
  root1 := Elkies28.K28Q004.datum299.root
  root2 := Elkies28.K28Q004.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19315, by decide⟩ ⟨19316, by decide⟩ ⟨19317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136877) = [(19315, 2), (19316, 2), (19317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum298 (mem096 Elkies28.K28Q004.datum298 hm0) ⟨19315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum299 (mem096 Elkies28.K28Q004.datum299 hm1) ⟨19316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum300 (mem096 Elkies28.K28Q004.datum300 hm2) ⟨19317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136877

namespace Row136878
local instance : Fact (Nat.Prime 216431) := ⟨Elkies28.K28Q004.datum307.prime⟩
noncomputable def split : SplitData 216431 where
  t0 := Elkies28.K28Q004.datum307.translatedRoot
  t1 := Elkies28.K28Q004.datum308.translatedRoot
  t2 := Elkies28.K28Q004.datum309.translatedRoot
  exponent := Elkies28.K28Q004.datum307.exponent
  root0 := Elkies28.K28Q004.datum307.root
  root1 := Elkies28.K28Q004.datum308.root
  root2 := Elkies28.K28Q004.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19324, by decide⟩ ⟨19325, by decide⟩ ⟨19326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136878) = [(19324, 2), (19325, 2), (19326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum307 (mem096 Elkies28.K28Q004.datum307 hm0) ⟨19324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum308 (mem096 Elkies28.K28Q004.datum308 hm1) ⟨19325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum309 (mem096 Elkies28.K28Q004.datum309 hm2) ⟨19326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136878

namespace Row136879
local instance : Fact (Nat.Prime 216661) := ⟨Elkies28.K28Q004.datum321.prime⟩
noncomputable def split : SplitData 216661 where
  t0 := Elkies28.K28Q004.datum321.translatedRoot
  t1 := Elkies28.K28Q004.datum322.translatedRoot
  t2 := Elkies28.K28Q004.datum323.translatedRoot
  exponent := Elkies28.K28Q004.datum321.exponent
  root0 := Elkies28.K28Q004.datum321.root
  root1 := Elkies28.K28Q004.datum322.root
  root2 := Elkies28.K28Q004.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19338, by decide⟩ ⟨19339, by decide⟩ ⟨19340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136879) = [(19338, 2), (19339, 2), (19340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum321 (mem096 Elkies28.K28Q004.datum321 hm0) ⟨19338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum322 (mem096 Elkies28.K28Q004.datum322 hm1) ⟨19339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum323 (mem096 Elkies28.K28Q004.datum323 hm2) ⟨19340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136879

namespace Row136880
local instance : Fact (Nat.Prime 216731) := ⟨Elkies28.K28Q004.datum327.prime⟩
noncomputable def split : SplitData 216731 where
  t0 := Elkies28.K28Q004.datum327.translatedRoot
  t1 := Elkies28.K28Q004.datum328.translatedRoot
  t2 := Elkies28.K28Q004.datum329.translatedRoot
  exponent := Elkies28.K28Q004.datum327.exponent
  root0 := Elkies28.K28Q004.datum327.root
  root1 := Elkies28.K28Q004.datum328.root
  root2 := Elkies28.K28Q004.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19344, by decide⟩ ⟨19345, by decide⟩ ⟨19346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136880) = [(19344, 2), (19345, 2), (19346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum327 (mem096 Elkies28.K28Q004.datum327 hm0) ⟨19344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum328 (mem096 Elkies28.K28Q004.datum328 hm1) ⟨19345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum329 (mem096 Elkies28.K28Q004.datum329 hm2) ⟨19346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136880

namespace Row136881
local instance : Fact (Nat.Prime 216751) := ⟨Elkies28.K28Q004.datum330.prime⟩
noncomputable def split : SplitData 216751 where
  t0 := Elkies28.K28Q004.datum330.translatedRoot
  t1 := Elkies28.K28Q004.datum331.translatedRoot
  t2 := Elkies28.K28Q004.datum332.translatedRoot
  exponent := Elkies28.K28Q004.datum330.exponent
  root0 := Elkies28.K28Q004.datum330.root
  root1 := Elkies28.K28Q004.datum331.root
  root2 := Elkies28.K28Q004.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19347, by decide⟩ ⟨19348, by decide⟩ ⟨19349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136881) = [(19347, 2), (19348, 2), (19349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum330 (mem096 Elkies28.K28Q004.datum330 hm0) ⟨19347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum331 (mem096 Elkies28.K28Q004.datum331 hm1) ⟨19348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum332 (mem096 Elkies28.K28Q004.datum332 hm2) ⟨19349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136881

namespace Row136882
local instance : Fact (Nat.Prime 217081) := ⟨Elkies28.K28Q004.datum354.prime⟩
noncomputable def split : SplitData 217081 where
  t0 := Elkies28.K28Q004.datum354.translatedRoot
  t1 := Elkies28.K28Q004.datum355.translatedRoot
  t2 := Elkies28.K28Q004.datum356.translatedRoot
  exponent := Elkies28.K28Q004.datum354.exponent
  root0 := Elkies28.K28Q004.datum354.root
  root1 := Elkies28.K28Q004.datum355.root
  root2 := Elkies28.K28Q004.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19371, by decide⟩ ⟨19372, by decide⟩ ⟨19373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136882) = [(19371, 2), (19372, 2), (19373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum354 (mem096 Elkies28.K28Q004.datum354 hm0) ⟨19371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum355 (mem096 Elkies28.K28Q004.datum355 hm1) ⟨19372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum356 (mem096 Elkies28.K28Q004.datum356 hm2) ⟨19373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136882

namespace Row136883
local instance : Fact (Nat.Prime 217207) := ⟨Elkies28.K28Q004.datum360.prime⟩
noncomputable def split : SplitData 217207 where
  t0 := Elkies28.K28Q004.datum360.translatedRoot
  t1 := Elkies28.K28Q004.datum361.translatedRoot
  t2 := Elkies28.K28Q004.datum362.translatedRoot
  exponent := Elkies28.K28Q004.datum360.exponent
  root0 := Elkies28.K28Q004.datum360.root
  root1 := Elkies28.K28Q004.datum361.root
  root2 := Elkies28.K28Q004.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19377, by decide⟩ ⟨19378, by decide⟩ ⟨19379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136883) = [(19377, 2), (19378, 2), (19379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum360 (mem096 Elkies28.K28Q004.datum360 hm0) ⟨19377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum361 (mem096 Elkies28.K28Q004.datum361 hm1) ⟨19378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum362 (mem096 Elkies28.K28Q004.datum362 hm2) ⟨19379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136883

namespace Row136884
local instance : Fact (Nat.Prime 217241) := ⟨Elkies28.K28Q004.datum366.prime⟩
noncomputable def split : SplitData 217241 where
  t0 := Elkies28.K28Q004.datum366.translatedRoot
  t1 := Elkies28.K28Q004.datum367.translatedRoot
  t2 := Elkies28.K28Q004.datum368.translatedRoot
  exponent := Elkies28.K28Q004.datum366.exponent
  root0 := Elkies28.K28Q004.datum366.root
  root1 := Elkies28.K28Q004.datum367.root
  root2 := Elkies28.K28Q004.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19383, by decide⟩ ⟨19384, by decide⟩ ⟨19385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136884) = [(19383, 2), (19384, 2), (19385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum366 (mem096 Elkies28.K28Q004.datum366 hm0) ⟨19383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum367 (mem096 Elkies28.K28Q004.datum367 hm1) ⟨19384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum368 (mem096 Elkies28.K28Q004.datum368 hm2) ⟨19385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136884

namespace Row136885
local instance : Fact (Nat.Prime 217339) := ⟨Elkies28.K28Q004.datum374.prime⟩
noncomputable def split : SplitData 217339 where
  t0 := Elkies28.K28Q004.datum374.translatedRoot
  t1 := Elkies28.K28Q004.datum375.translatedRoot
  t2 := Elkies28.K28Q004.datum376.translatedRoot
  exponent := Elkies28.K28Q004.datum374.exponent
  root0 := Elkies28.K28Q004.datum374.root
  root1 := Elkies28.K28Q004.datum375.root
  root2 := Elkies28.K28Q004.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19391, by decide⟩ ⟨19392, by decide⟩ ⟨19393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136885) = [(19391, 2), (19392, 2), (19393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum374 (mem096 Elkies28.K28Q004.datum374 hm0) ⟨19391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum375 (mem096 Elkies28.K28Q004.datum375 hm1) ⟨19392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum376 (mem096 Elkies28.K28Q004.datum376 hm2) ⟨19393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136885

namespace Row136886
local instance : Fact (Nat.Prime 217369) := ⟨Elkies28.K28Q004.datum380.prime⟩
noncomputable def split : SplitData 217369 where
  t0 := Elkies28.K28Q004.datum380.translatedRoot
  t1 := Elkies28.K28Q004.datum381.translatedRoot
  t2 := Elkies28.K28Q004.datum382.translatedRoot
  exponent := Elkies28.K28Q004.datum380.exponent
  root0 := Elkies28.K28Q004.datum380.root
  root1 := Elkies28.K28Q004.datum381.root
  root2 := Elkies28.K28Q004.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19397, by decide⟩ ⟨19398, by decide⟩ ⟨19399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136886) = [(19397, 2), (19398, 2), (19399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ Elkies28.K28C096.rawData := by simp [Elkies28.K28C096.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum380 (mem096 Elkies28.K28Q004.datum380 hm0) ⟨19397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum381 (mem096 Elkies28.K28Q004.datum381 hm1) ⟨19398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum382 (mem096 Elkies28.K28Q004.datum382 hm2) ⟨19399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136886

namespace Row136887
local instance : Fact (Nat.Prime 217397) := ⟨Elkies28.K28Q004.datum383.prime⟩
noncomputable def split : SplitData 217397 where
  t0 := Elkies28.K28Q004.datum383.translatedRoot
  t1 := Elkies28.K28Q004.datum384.translatedRoot
  t2 := Elkies28.K28Q004.datum385.translatedRoot
  exponent := Elkies28.K28Q004.datum383.exponent
  root0 := Elkies28.K28Q004.datum383.root
  root1 := Elkies28.K28Q004.datum384.root
  root2 := Elkies28.K28Q004.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19400, by decide⟩ ⟨19401, by decide⟩ ⟨19402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136887) = [(19400, 2), (19401, 2), (19402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum383 (mem097 Elkies28.K28Q004.datum383 hm0) ⟨19400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum384 (mem097 Elkies28.K28Q004.datum384 hm1) ⟨19401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum385 (mem097 Elkies28.K28Q004.datum385 hm2) ⟨19402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136887

namespace Row136888
local instance : Fact (Nat.Prime 217439) := ⟨Elkies28.K28Q004.datum390.prime⟩
noncomputable def split : SplitData 217439 where
  t0 := Elkies28.K28Q004.datum390.translatedRoot
  t1 := Elkies28.K28Q004.datum391.translatedRoot
  t2 := Elkies28.K28Q004.datum392.translatedRoot
  exponent := Elkies28.K28Q004.datum390.exponent
  root0 := Elkies28.K28Q004.datum390.root
  root1 := Elkies28.K28Q004.datum391.root
  root2 := Elkies28.K28Q004.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19407, by decide⟩ ⟨19408, by decide⟩ ⟨19409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136888) = [(19407, 2), (19408, 2), (19409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum390 (mem097 Elkies28.K28Q004.datum390 hm0) ⟨19407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum391 (mem097 Elkies28.K28Q004.datum391 hm1) ⟨19408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum392 (mem097 Elkies28.K28Q004.datum392 hm2) ⟨19409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136888

namespace Row136889
local instance : Fact (Nat.Prime 217457) := ⟨Elkies28.K28Q004.datum393.prime⟩
noncomputable def split : SplitData 217457 where
  t0 := Elkies28.K28Q004.datum393.translatedRoot
  t1 := Elkies28.K28Q004.datum394.translatedRoot
  t2 := Elkies28.K28Q004.datum395.translatedRoot
  exponent := Elkies28.K28Q004.datum393.exponent
  root0 := Elkies28.K28Q004.datum393.root
  root1 := Elkies28.K28Q004.datum394.root
  root2 := Elkies28.K28Q004.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19410, by decide⟩ ⟨19411, by decide⟩ ⟨19412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136889) = [(19410, 2), (19411, 2), (19412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum393 (mem097 Elkies28.K28Q004.datum393 hm0) ⟨19410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum394 (mem097 Elkies28.K28Q004.datum394 hm1) ⟨19411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum395 (mem097 Elkies28.K28Q004.datum395 hm2) ⟨19412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136889

namespace Row136890
local instance : Fact (Nat.Prime 217463) := ⟨Elkies28.K28Q004.datum396.prime⟩
noncomputable def split : SplitData 217463 where
  t0 := Elkies28.K28Q004.datum396.translatedRoot
  t1 := Elkies28.K28Q004.datum397.translatedRoot
  t2 := Elkies28.K28Q004.datum398.translatedRoot
  exponent := Elkies28.K28Q004.datum396.exponent
  root0 := Elkies28.K28Q004.datum396.root
  root1 := Elkies28.K28Q004.datum397.root
  root2 := Elkies28.K28Q004.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19413, by decide⟩ ⟨19414, by decide⟩ ⟨19415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136890) = [(19413, 2), (19414, 2), (19415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q004.datum396 (mem097 Elkies28.K28Q004.datum396 hm0) ⟨19413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum397 (mem097 Elkies28.K28Q004.datum397 hm1) ⟨19414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q004.datum398 (mem097 Elkies28.K28Q004.datum398 hm2) ⟨19415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136890

namespace Row136891
local instance : Fact (Nat.Prime 217579) := ⟨Elkies28.K28Q005.datum003.prime⟩
noncomputable def split : SplitData 217579 where
  t0 := Elkies28.K28Q005.datum003.translatedRoot
  t1 := Elkies28.K28Q005.datum004.translatedRoot
  t2 := Elkies28.K28Q005.datum005.translatedRoot
  exponent := Elkies28.K28Q005.datum003.exponent
  root0 := Elkies28.K28Q005.datum003.root
  root1 := Elkies28.K28Q005.datum004.root
  root2 := Elkies28.K28Q005.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19420, by decide⟩ ⟨19421, by decide⟩ ⟨19422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136891) = [(19420, 2), (19421, 2), (19422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum003 (mem097 Elkies28.K28Q005.datum003 hm0) ⟨19420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum004 (mem097 Elkies28.K28Q005.datum004 hm1) ⟨19421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum005 (mem097 Elkies28.K28Q005.datum005 hm2) ⟨19422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136891

namespace Row136892
local instance : Fact (Nat.Prime 217717) := ⟨Elkies28.K28Q005.datum008.prime⟩
noncomputable def split : SplitData 217717 where
  t0 := Elkies28.K28Q005.datum008.translatedRoot
  t1 := Elkies28.K28Q005.datum009.translatedRoot
  t2 := Elkies28.K28Q005.datum010.translatedRoot
  exponent := Elkies28.K28Q005.datum008.exponent
  root0 := Elkies28.K28Q005.datum008.root
  root1 := Elkies28.K28Q005.datum009.root
  root2 := Elkies28.K28Q005.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19425, by decide⟩ ⟨19426, by decide⟩ ⟨19427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136892) = [(19425, 2), (19426, 2), (19427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum008 (mem097 Elkies28.K28Q005.datum008 hm0) ⟨19425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum009 (mem097 Elkies28.K28Q005.datum009 hm1) ⟨19426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum010 (mem097 Elkies28.K28Q005.datum010 hm2) ⟨19427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136892

namespace Row136893
local instance : Fact (Nat.Prime 217727) := ⟨Elkies28.K28Q005.datum011.prime⟩
noncomputable def split : SplitData 217727 where
  t0 := Elkies28.K28Q005.datum011.translatedRoot
  t1 := Elkies28.K28Q005.datum012.translatedRoot
  t2 := Elkies28.K28Q005.datum013.translatedRoot
  exponent := Elkies28.K28Q005.datum011.exponent
  root0 := Elkies28.K28Q005.datum011.root
  root1 := Elkies28.K28Q005.datum012.root
  root2 := Elkies28.K28Q005.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19428, by decide⟩ ⟨19429, by decide⟩ ⟨19430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136893) = [(19428, 2), (19429, 2), (19430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum011 (mem097 Elkies28.K28Q005.datum011 hm0) ⟨19428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum012 (mem097 Elkies28.K28Q005.datum012 hm1) ⟨19429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum013 (mem097 Elkies28.K28Q005.datum013 hm2) ⟨19430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136893

namespace Row136894
local instance : Fact (Nat.Prime 217781) := ⟨Elkies28.K28Q005.datum017.prime⟩
noncomputable def split : SplitData 217781 where
  t0 := Elkies28.K28Q005.datum017.translatedRoot
  t1 := Elkies28.K28Q005.datum018.translatedRoot
  t2 := Elkies28.K28Q005.datum019.translatedRoot
  exponent := Elkies28.K28Q005.datum017.exponent
  root0 := Elkies28.K28Q005.datum017.root
  root1 := Elkies28.K28Q005.datum018.root
  root2 := Elkies28.K28Q005.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19434, by decide⟩ ⟨19435, by decide⟩ ⟨19436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136894) = [(19434, 2), (19435, 2), (19436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum017 (mem097 Elkies28.K28Q005.datum017 hm0) ⟨19434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum018 (mem097 Elkies28.K28Q005.datum018 hm1) ⟨19435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum019 (mem097 Elkies28.K28Q005.datum019 hm2) ⟨19436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136894

namespace Row136895
local instance : Fact (Nat.Prime 217859) := ⟨Elkies28.K28Q005.datum024.prime⟩
noncomputable def split : SplitData 217859 where
  t0 := Elkies28.K28Q005.datum024.translatedRoot
  t1 := Elkies28.K28Q005.datum025.translatedRoot
  t2 := Elkies28.K28Q005.datum026.translatedRoot
  exponent := Elkies28.K28Q005.datum024.exponent
  root0 := Elkies28.K28Q005.datum024.root
  root1 := Elkies28.K28Q005.datum025.root
  root2 := Elkies28.K28Q005.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19441, by decide⟩ ⟨19442, by decide⟩ ⟨19443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136895) = [(19441, 2), (19442, 2), (19443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum024 (mem097 Elkies28.K28Q005.datum024 hm0) ⟨19441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum025 (mem097 Elkies28.K28Q005.datum025 hm1) ⟨19442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum026 (mem097 Elkies28.K28Q005.datum026 hm2) ⟨19443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136895

namespace Row136896
local instance : Fact (Nat.Prime 217933) := ⟨Elkies28.K28Q005.datum029.prime⟩
noncomputable def split : SplitData 217933 where
  t0 := Elkies28.K28Q005.datum029.translatedRoot
  t1 := Elkies28.K28Q005.datum030.translatedRoot
  t2 := Elkies28.K28Q005.datum031.translatedRoot
  exponent := Elkies28.K28Q005.datum029.exponent
  root0 := Elkies28.K28Q005.datum029.root
  root1 := Elkies28.K28Q005.datum030.root
  root2 := Elkies28.K28Q005.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19446, by decide⟩ ⟨19447, by decide⟩ ⟨19448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136896) = [(19446, 2), (19447, 2), (19448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum029 (mem097 Elkies28.K28Q005.datum029 hm0) ⟨19446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum030 (mem097 Elkies28.K28Q005.datum030 hm1) ⟨19447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum031 (mem097 Elkies28.K28Q005.datum031 hm2) ⟨19448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136896

namespace Row136897
local instance : Fact (Nat.Prime 217969) := ⟨Elkies28.K28Q005.datum032.prime⟩
noncomputable def split : SplitData 217969 where
  t0 := Elkies28.K28Q005.datum032.translatedRoot
  t1 := Elkies28.K28Q005.datum033.translatedRoot
  t2 := Elkies28.K28Q005.datum034.translatedRoot
  exponent := Elkies28.K28Q005.datum032.exponent
  root0 := Elkies28.K28Q005.datum032.root
  root1 := Elkies28.K28Q005.datum033.root
  root2 := Elkies28.K28Q005.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19449, by decide⟩ ⟨19450, by decide⟩ ⟨19451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136897) = [(19449, 2), (19450, 2), (19451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum032 (mem097 Elkies28.K28Q005.datum032 hm0) ⟨19449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum033 (mem097 Elkies28.K28Q005.datum033 hm1) ⟨19450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum034 (mem097 Elkies28.K28Q005.datum034 hm2) ⟨19451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136897

namespace Row136898
local instance : Fact (Nat.Prime 217979) := ⟨Elkies28.K28Q005.datum035.prime⟩
noncomputable def split : SplitData 217979 where
  t0 := Elkies28.K28Q005.datum035.translatedRoot
  t1 := Elkies28.K28Q005.datum036.translatedRoot
  t2 := Elkies28.K28Q005.datum037.translatedRoot
  exponent := Elkies28.K28Q005.datum035.exponent
  root0 := Elkies28.K28Q005.datum035.root
  root1 := Elkies28.K28Q005.datum036.root
  root2 := Elkies28.K28Q005.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19452, by decide⟩ ⟨19453, by decide⟩ ⟨19454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136898) = [(19452, 2), (19453, 2), (19454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum035 (mem097 Elkies28.K28Q005.datum035 hm0) ⟨19452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum036 (mem097 Elkies28.K28Q005.datum036 hm1) ⟨19453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum037 (mem097 Elkies28.K28Q005.datum037 hm2) ⟨19454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136898

namespace Row136899
local instance : Fact (Nat.Prime 218003) := ⟨Elkies28.K28Q005.datum038.prime⟩
noncomputable def split : SplitData 218003 where
  t0 := Elkies28.K28Q005.datum038.translatedRoot
  t1 := Elkies28.K28Q005.datum039.translatedRoot
  t2 := Elkies28.K28Q005.datum040.translatedRoot
  exponent := Elkies28.K28Q005.datum038.exponent
  root0 := Elkies28.K28Q005.datum038.root
  root1 := Elkies28.K28Q005.datum039.root
  root2 := Elkies28.K28Q005.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19455, by decide⟩ ⟨19456, by decide⟩ ⟨19457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136899) = [(19455, 2), (19456, 2), (19457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum038 (mem097 Elkies28.K28Q005.datum038 hm0) ⟨19455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum039 (mem097 Elkies28.K28Q005.datum039 hm1) ⟨19456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum040 (mem097 Elkies28.K28Q005.datum040 hm2) ⟨19457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136899

namespace Row136900
local instance : Fact (Nat.Prime 218077) := ⟨Elkies28.K28Q005.datum043.prime⟩
noncomputable def split : SplitData 218077 where
  t0 := Elkies28.K28Q005.datum043.translatedRoot
  t1 := Elkies28.K28Q005.datum044.translatedRoot
  t2 := Elkies28.K28Q005.datum045.translatedRoot
  exponent := Elkies28.K28Q005.datum043.exponent
  root0 := Elkies28.K28Q005.datum043.root
  root1 := Elkies28.K28Q005.datum044.root
  root2 := Elkies28.K28Q005.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19460, by decide⟩ ⟨19461, by decide⟩ ⟨19462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136900) = [(19460, 2), (19461, 2), (19462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum043 (mem097 Elkies28.K28Q005.datum043 hm0) ⟨19460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum044 (mem097 Elkies28.K28Q005.datum044 hm1) ⟨19461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum045 (mem097 Elkies28.K28Q005.datum045 hm2) ⟨19462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136900

namespace Row136901
local instance : Fact (Nat.Prime 218131) := ⟨Elkies28.K28Q005.datum049.prime⟩
noncomputable def split : SplitData 218131 where
  t0 := Elkies28.K28Q005.datum049.translatedRoot
  t1 := Elkies28.K28Q005.datum050.translatedRoot
  t2 := Elkies28.K28Q005.datum051.translatedRoot
  exponent := Elkies28.K28Q005.datum049.exponent
  root0 := Elkies28.K28Q005.datum049.root
  root1 := Elkies28.K28Q005.datum050.root
  root2 := Elkies28.K28Q005.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19466, by decide⟩ ⟨19467, by decide⟩ ⟨19468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136901) = [(19466, 2), (19467, 2), (19468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum049 (mem097 Elkies28.K28Q005.datum049 hm0) ⟨19466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum050 (mem097 Elkies28.K28Q005.datum050 hm1) ⟨19467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum051 (mem097 Elkies28.K28Q005.datum051 hm2) ⟨19468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136901

namespace Row136902
local instance : Fact (Nat.Prime 218149) := ⟨Elkies28.K28Q005.datum054.prime⟩
noncomputable def split : SplitData 218149 where
  t0 := Elkies28.K28Q005.datum054.translatedRoot
  t1 := Elkies28.K28Q005.datum055.translatedRoot
  t2 := Elkies28.K28Q005.datum056.translatedRoot
  exponent := Elkies28.K28Q005.datum054.exponent
  root0 := Elkies28.K28Q005.datum054.root
  root1 := Elkies28.K28Q005.datum055.root
  root2 := Elkies28.K28Q005.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19471, by decide⟩ ⟨19472, by decide⟩ ⟨19473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136902) = [(19471, 2), (19472, 2), (19473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum054 (mem097 Elkies28.K28Q005.datum054 hm0) ⟨19471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum055 (mem097 Elkies28.K28Q005.datum055 hm1) ⟨19472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum056 (mem097 Elkies28.K28Q005.datum056 hm2) ⟨19473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136902

namespace Row136903
local instance : Fact (Nat.Prime 218371) := ⟨Elkies28.K28Q005.datum061.prime⟩
noncomputable def split : SplitData 218371 where
  t0 := Elkies28.K28Q005.datum061.translatedRoot
  t1 := Elkies28.K28Q005.datum062.translatedRoot
  t2 := Elkies28.K28Q005.datum063.translatedRoot
  exponent := Elkies28.K28Q005.datum061.exponent
  root0 := Elkies28.K28Q005.datum061.root
  root1 := Elkies28.K28Q005.datum062.root
  root2 := Elkies28.K28Q005.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19478, by decide⟩ ⟨19479, by decide⟩ ⟨19480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136903) = [(19478, 2), (19479, 2), (19480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum061 (mem097 Elkies28.K28Q005.datum061 hm0) ⟨19478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum062 (mem097 Elkies28.K28Q005.datum062 hm1) ⟨19479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum063 (mem097 Elkies28.K28Q005.datum063 hm2) ⟨19480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136903

namespace Row136904
local instance : Fact (Nat.Prime 218401) := ⟨Elkies28.K28Q005.datum064.prime⟩
noncomputable def split : SplitData 218401 where
  t0 := Elkies28.K28Q005.datum064.translatedRoot
  t1 := Elkies28.K28Q005.datum065.translatedRoot
  t2 := Elkies28.K28Q005.datum066.translatedRoot
  exponent := Elkies28.K28Q005.datum064.exponent
  root0 := Elkies28.K28Q005.datum064.root
  root1 := Elkies28.K28Q005.datum065.root
  root2 := Elkies28.K28Q005.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19481, by decide⟩ ⟨19482, by decide⟩ ⟨19483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136904) = [(19481, 2), (19482, 2), (19483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum064 (mem097 Elkies28.K28Q005.datum064 hm0) ⟨19481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum065 (mem097 Elkies28.K28Q005.datum065 hm1) ⟨19482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum066 (mem097 Elkies28.K28Q005.datum066 hm2) ⟨19483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136904

namespace Row136905
local instance : Fact (Nat.Prime 218417) := ⟨Elkies28.K28Q005.datum067.prime⟩
noncomputable def split : SplitData 218417 where
  t0 := Elkies28.K28Q005.datum067.translatedRoot
  t1 := Elkies28.K28Q005.datum068.translatedRoot
  t2 := Elkies28.K28Q005.datum069.translatedRoot
  exponent := Elkies28.K28Q005.datum067.exponent
  root0 := Elkies28.K28Q005.datum067.root
  root1 := Elkies28.K28Q005.datum068.root
  root2 := Elkies28.K28Q005.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19484, by decide⟩ ⟨19485, by decide⟩ ⟨19486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136905) = [(19484, 2), (19485, 2), (19486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum067 (mem097 Elkies28.K28Q005.datum067 hm0) ⟨19484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum068 (mem097 Elkies28.K28Q005.datum068 hm1) ⟨19485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum069 (mem097 Elkies28.K28Q005.datum069 hm2) ⟨19486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136905

namespace Row136906
local instance : Fact (Nat.Prime 218437) := ⟨Elkies28.K28Q005.datum070.prime⟩
noncomputable def split : SplitData 218437 where
  t0 := Elkies28.K28Q005.datum070.translatedRoot
  t1 := Elkies28.K28Q005.datum071.translatedRoot
  t2 := Elkies28.K28Q005.datum072.translatedRoot
  exponent := Elkies28.K28Q005.datum070.exponent
  root0 := Elkies28.K28Q005.datum070.root
  root1 := Elkies28.K28Q005.datum071.root
  root2 := Elkies28.K28Q005.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19487, by decide⟩ ⟨19488, by decide⟩ ⟨19489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136906) = [(19487, 2), (19488, 2), (19489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum070 (mem097 Elkies28.K28Q005.datum070 hm0) ⟨19487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum071 (mem097 Elkies28.K28Q005.datum071 hm1) ⟨19488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum072 (mem097 Elkies28.K28Q005.datum072 hm2) ⟨19489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136906

namespace Row136907
local instance : Fact (Nat.Prime 218513) := ⟨Elkies28.K28Q005.datum077.prime⟩
noncomputable def split : SplitData 218513 where
  t0 := Elkies28.K28Q005.datum077.translatedRoot
  t1 := Elkies28.K28Q005.datum078.translatedRoot
  t2 := Elkies28.K28Q005.datum079.translatedRoot
  exponent := Elkies28.K28Q005.datum077.exponent
  root0 := Elkies28.K28Q005.datum077.root
  root1 := Elkies28.K28Q005.datum078.root
  root2 := Elkies28.K28Q005.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19494, by decide⟩ ⟨19495, by decide⟩ ⟨19496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136907) = [(19494, 2), (19495, 2), (19496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum077 (mem097 Elkies28.K28Q005.datum077 hm0) ⟨19494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum078 (mem097 Elkies28.K28Q005.datum078 hm1) ⟨19495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum079 (mem097 Elkies28.K28Q005.datum079 hm2) ⟨19496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136907

namespace Row136908
local instance : Fact (Nat.Prime 218527) := ⟨Elkies28.K28Q005.datum081.prime⟩
noncomputable def split : SplitData 218527 where
  t0 := Elkies28.K28Q005.datum081.translatedRoot
  t1 := Elkies28.K28Q005.datum082.translatedRoot
  t2 := Elkies28.K28Q005.datum083.translatedRoot
  exponent := Elkies28.K28Q005.datum081.exponent
  root0 := Elkies28.K28Q005.datum081.root
  root1 := Elkies28.K28Q005.datum082.root
  root2 := Elkies28.K28Q005.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19498, by decide⟩ ⟨19499, by decide⟩ ⟨19500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136908) = [(19498, 2), (19499, 2), (19500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum081 (mem097 Elkies28.K28Q005.datum081 hm0) ⟨19498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum082 (mem097 Elkies28.K28Q005.datum082 hm1) ⟨19499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum083 (mem097 Elkies28.K28Q005.datum083 hm2) ⟨19500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136908

namespace Row136909
local instance : Fact (Nat.Prime 218591) := ⟨Elkies28.K28Q005.datum088.prime⟩
noncomputable def split : SplitData 218591 where
  t0 := Elkies28.K28Q005.datum088.translatedRoot
  t1 := Elkies28.K28Q005.datum089.translatedRoot
  t2 := Elkies28.K28Q005.datum090.translatedRoot
  exponent := Elkies28.K28Q005.datum088.exponent
  root0 := Elkies28.K28Q005.datum088.root
  root1 := Elkies28.K28Q005.datum089.root
  root2 := Elkies28.K28Q005.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19505, by decide⟩ ⟨19506, by decide⟩ ⟨19507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136909) = [(19505, 2), (19506, 2), (19507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum088 (mem097 Elkies28.K28Q005.datum088 hm0) ⟨19505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum089 (mem097 Elkies28.K28Q005.datum089 hm1) ⟨19506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum090 (mem097 Elkies28.K28Q005.datum090 hm2) ⟨19507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136909

namespace Row136910
local instance : Fact (Nat.Prime 218651) := ⟨Elkies28.K28Q005.datum096.prime⟩
noncomputable def split : SplitData 218651 where
  t0 := Elkies28.K28Q005.datum096.translatedRoot
  t1 := Elkies28.K28Q005.datum097.translatedRoot
  t2 := Elkies28.K28Q005.datum098.translatedRoot
  exponent := Elkies28.K28Q005.datum096.exponent
  root0 := Elkies28.K28Q005.datum096.root
  root1 := Elkies28.K28Q005.datum097.root
  root2 := Elkies28.K28Q005.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19513, by decide⟩ ⟨19514, by decide⟩ ⟨19515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136910) = [(19513, 2), (19514, 2), (19515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum096 (mem097 Elkies28.K28Q005.datum096 hm0) ⟨19513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum097 (mem097 Elkies28.K28Q005.datum097 hm1) ⟨19514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum098 (mem097 Elkies28.K28Q005.datum098 hm2) ⟨19515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136910

namespace Row136911
local instance : Fact (Nat.Prime 218749) := ⟨Elkies28.K28Q005.datum104.prime⟩
noncomputable def split : SplitData 218749 where
  t0 := Elkies28.K28Q005.datum104.translatedRoot
  t1 := Elkies28.K28Q005.datum105.translatedRoot
  t2 := Elkies28.K28Q005.datum106.translatedRoot
  exponent := Elkies28.K28Q005.datum104.exponent
  root0 := Elkies28.K28Q005.datum104.root
  root1 := Elkies28.K28Q005.datum105.root
  root2 := Elkies28.K28Q005.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19521, by decide⟩ ⟨19522, by decide⟩ ⟨19523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136911) = [(19521, 2), (19522, 2), (19523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum104 (mem097 Elkies28.K28Q005.datum104 hm0) ⟨19521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum105 (mem097 Elkies28.K28Q005.datum105 hm1) ⟨19522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum106 (mem097 Elkies28.K28Q005.datum106 hm2) ⟨19523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136911

namespace Row136912
local instance : Fact (Nat.Prime 218761) := ⟨Elkies28.K28Q005.datum107.prime⟩
noncomputable def split : SplitData 218761 where
  t0 := Elkies28.K28Q005.datum107.translatedRoot
  t1 := Elkies28.K28Q005.datum108.translatedRoot
  t2 := Elkies28.K28Q005.datum109.translatedRoot
  exponent := Elkies28.K28Q005.datum107.exponent
  root0 := Elkies28.K28Q005.datum107.root
  root1 := Elkies28.K28Q005.datum108.root
  root2 := Elkies28.K28Q005.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19524, by decide⟩ ⟨19525, by decide⟩ ⟨19526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136912) = [(19524, 2), (19525, 2), (19526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum107 (mem097 Elkies28.K28Q005.datum107 hm0) ⟨19524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum108 (mem097 Elkies28.K28Q005.datum108 hm1) ⟨19525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum109 (mem097 Elkies28.K28Q005.datum109 hm2) ⟨19526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136912

namespace Row136913
local instance : Fact (Nat.Prime 218969) := ⟨Elkies28.K28Q005.datum116.prime⟩
noncomputable def split : SplitData 218969 where
  t0 := Elkies28.K28Q005.datum116.translatedRoot
  t1 := Elkies28.K28Q005.datum117.translatedRoot
  t2 := Elkies28.K28Q005.datum118.translatedRoot
  exponent := Elkies28.K28Q005.datum116.exponent
  root0 := Elkies28.K28Q005.datum116.root
  root1 := Elkies28.K28Q005.datum117.root
  root2 := Elkies28.K28Q005.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19533, by decide⟩ ⟨19534, by decide⟩ ⟨19535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136913) = [(19533, 2), (19534, 2), (19535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum116 (mem097 Elkies28.K28Q005.datum116 hm0) ⟨19533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum117 (mem097 Elkies28.K28Q005.datum117 hm1) ⟨19534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum118 (mem097 Elkies28.K28Q005.datum118 hm2) ⟨19535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136913

namespace Row136914
local instance : Fact (Nat.Prime 218987) := ⟨Elkies28.K28Q005.datum119.prime⟩
noncomputable def split : SplitData 218987 where
  t0 := Elkies28.K28Q005.datum119.translatedRoot
  t1 := Elkies28.K28Q005.datum120.translatedRoot
  t2 := Elkies28.K28Q005.datum121.translatedRoot
  exponent := Elkies28.K28Q005.datum119.exponent
  root0 := Elkies28.K28Q005.datum119.root
  root1 := Elkies28.K28Q005.datum120.root
  root2 := Elkies28.K28Q005.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19536, by decide⟩ ⟨19537, by decide⟩ ⟨19538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136914) = [(19536, 2), (19537, 2), (19538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum119 (mem097 Elkies28.K28Q005.datum119 hm0) ⟨19536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum120 (mem097 Elkies28.K28Q005.datum120 hm1) ⟨19537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum121 (mem097 Elkies28.K28Q005.datum121 hm2) ⟨19538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136914

namespace Row136915
local instance : Fact (Nat.Prime 218993) := ⟨Elkies28.K28Q005.datum123.prime⟩
noncomputable def split : SplitData 218993 where
  t0 := Elkies28.K28Q005.datum123.translatedRoot
  t1 := Elkies28.K28Q005.datum124.translatedRoot
  t2 := Elkies28.K28Q005.datum125.translatedRoot
  exponent := Elkies28.K28Q005.datum123.exponent
  root0 := Elkies28.K28Q005.datum123.root
  root1 := Elkies28.K28Q005.datum124.root
  root2 := Elkies28.K28Q005.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19540, by decide⟩ ⟨19541, by decide⟩ ⟨19542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136915) = [(19540, 2), (19541, 2), (19542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum123 (mem097 Elkies28.K28Q005.datum123 hm0) ⟨19540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum124 (mem097 Elkies28.K28Q005.datum124 hm1) ⟨19541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum125 (mem097 Elkies28.K28Q005.datum125 hm2) ⟨19542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136915

namespace Row136916
local instance : Fact (Nat.Prime 219083) := ⟨Elkies28.K28Q005.datum130.prime⟩
noncomputable def split : SplitData 219083 where
  t0 := Elkies28.K28Q005.datum130.translatedRoot
  t1 := Elkies28.K28Q005.datum131.translatedRoot
  t2 := Elkies28.K28Q005.datum132.translatedRoot
  exponent := Elkies28.K28Q005.datum130.exponent
  root0 := Elkies28.K28Q005.datum130.root
  root1 := Elkies28.K28Q005.datum131.root
  root2 := Elkies28.K28Q005.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19547, by decide⟩ ⟨19548, by decide⟩ ⟨19549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136916) = [(19547, 2), (19548, 2), (19549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum130 (mem097 Elkies28.K28Q005.datum130 hm0) ⟨19547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum131 (mem097 Elkies28.K28Q005.datum131 hm1) ⟨19548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum132 (mem097 Elkies28.K28Q005.datum132 hm2) ⟨19549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136916

namespace Row136917
local instance : Fact (Nat.Prime 219277) := ⟨Elkies28.K28Q005.datum136.prime⟩
noncomputable def split : SplitData 219277 where
  t0 := Elkies28.K28Q005.datum136.translatedRoot
  t1 := Elkies28.K28Q005.datum137.translatedRoot
  t2 := Elkies28.K28Q005.datum138.translatedRoot
  exponent := Elkies28.K28Q005.datum136.exponent
  root0 := Elkies28.K28Q005.datum136.root
  root1 := Elkies28.K28Q005.datum137.root
  root2 := Elkies28.K28Q005.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19553, by decide⟩ ⟨19554, by decide⟩ ⟨19555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136917) = [(19553, 2), (19554, 2), (19555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum136 (mem097 Elkies28.K28Q005.datum136 hm0) ⟨19553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum137 (mem097 Elkies28.K28Q005.datum137 hm1) ⟨19554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum138 (mem097 Elkies28.K28Q005.datum138 hm2) ⟨19555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136917

namespace Row136918
local instance : Fact (Nat.Prime 219293) := ⟨Elkies28.K28Q005.datum140.prime⟩
noncomputable def split : SplitData 219293 where
  t0 := Elkies28.K28Q005.datum140.translatedRoot
  t1 := Elkies28.K28Q005.datum141.translatedRoot
  t2 := Elkies28.K28Q005.datum142.translatedRoot
  exponent := Elkies28.K28Q005.datum140.exponent
  root0 := Elkies28.K28Q005.datum140.root
  root1 := Elkies28.K28Q005.datum141.root
  root2 := Elkies28.K28Q005.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19557, by decide⟩ ⟨19558, by decide⟩ ⟨19559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136918) = [(19557, 2), (19558, 2), (19559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum140 (mem097 Elkies28.K28Q005.datum140 hm0) ⟨19557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum141 (mem097 Elkies28.K28Q005.datum141 hm1) ⟨19558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum142 (mem097 Elkies28.K28Q005.datum142 hm2) ⟨19559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136918

namespace Row136919
local instance : Fact (Nat.Prime 219371) := ⟨Elkies28.K28Q005.datum146.prime⟩
noncomputable def split : SplitData 219371 where
  t0 := Elkies28.K28Q005.datum146.translatedRoot
  t1 := Elkies28.K28Q005.datum147.translatedRoot
  t2 := Elkies28.K28Q005.datum148.translatedRoot
  exponent := Elkies28.K28Q005.datum146.exponent
  root0 := Elkies28.K28Q005.datum146.root
  root1 := Elkies28.K28Q005.datum147.root
  root2 := Elkies28.K28Q005.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19563, by decide⟩ ⟨19564, by decide⟩ ⟨19565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136919) = [(19563, 2), (19564, 2), (19565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum146 (mem097 Elkies28.K28Q005.datum146 hm0) ⟨19563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum147 (mem097 Elkies28.K28Q005.datum147 hm1) ⟨19564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum148 (mem097 Elkies28.K28Q005.datum148 hm2) ⟨19565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136919

namespace Row136920
local instance : Fact (Nat.Prime 219503) := ⟨Elkies28.K28Q005.datum156.prime⟩
noncomputable def split : SplitData 219503 where
  t0 := Elkies28.K28Q005.datum156.translatedRoot
  t1 := Elkies28.K28Q005.datum157.translatedRoot
  t2 := Elkies28.K28Q005.datum158.translatedRoot
  exponent := Elkies28.K28Q005.datum156.exponent
  root0 := Elkies28.K28Q005.datum156.root
  root1 := Elkies28.K28Q005.datum157.root
  root2 := Elkies28.K28Q005.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19573, by decide⟩ ⟨19574, by decide⟩ ⟨19575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136920) = [(19573, 2), (19574, 2), (19575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum156 (mem097 Elkies28.K28Q005.datum156 hm0) ⟨19573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum157 (mem097 Elkies28.K28Q005.datum157 hm1) ⟨19574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum158 (mem097 Elkies28.K28Q005.datum158 hm2) ⟨19575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136920

namespace Row136921
local instance : Fact (Nat.Prime 219517) := ⟨Elkies28.K28Q005.datum159.prime⟩
noncomputable def split : SplitData 219517 where
  t0 := Elkies28.K28Q005.datum159.translatedRoot
  t1 := Elkies28.K28Q005.datum160.translatedRoot
  t2 := Elkies28.K28Q005.datum161.translatedRoot
  exponent := Elkies28.K28Q005.datum159.exponent
  root0 := Elkies28.K28Q005.datum159.root
  root1 := Elkies28.K28Q005.datum160.root
  root2 := Elkies28.K28Q005.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19576, by decide⟩ ⟨19577, by decide⟩ ⟨19578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136921) = [(19576, 2), (19577, 2), (19578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum159 (mem097 Elkies28.K28Q005.datum159 hm0) ⟨19576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum160 (mem097 Elkies28.K28Q005.datum160 hm1) ⟨19577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum161 (mem097 Elkies28.K28Q005.datum161 hm2) ⟨19578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136921

namespace Row136922
local instance : Fact (Nat.Prime 219577) := ⟨Elkies28.K28Q005.datum164.prime⟩
noncomputable def split : SplitData 219577 where
  t0 := Elkies28.K28Q005.datum164.translatedRoot
  t1 := Elkies28.K28Q005.datum165.translatedRoot
  t2 := Elkies28.K28Q005.datum166.translatedRoot
  exponent := Elkies28.K28Q005.datum164.exponent
  root0 := Elkies28.K28Q005.datum164.root
  root1 := Elkies28.K28Q005.datum165.root
  root2 := Elkies28.K28Q005.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19581, by decide⟩ ⟨19582, by decide⟩ ⟨19583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136922) = [(19581, 2), (19582, 2), (19583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum164 (mem097 Elkies28.K28Q005.datum164 hm0) ⟨19581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum165 (mem097 Elkies28.K28Q005.datum165 hm1) ⟨19582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum166 (mem097 Elkies28.K28Q005.datum166 hm2) ⟨19583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136922

namespace Row136923
local instance : Fact (Nat.Prime 219683) := ⟨Elkies28.K28Q005.datum173.prime⟩
noncomputable def split : SplitData 219683 where
  t0 := Elkies28.K28Q005.datum173.translatedRoot
  t1 := Elkies28.K28Q005.datum174.translatedRoot
  t2 := Elkies28.K28Q005.datum175.translatedRoot
  exponent := Elkies28.K28Q005.datum173.exponent
  root0 := Elkies28.K28Q005.datum173.root
  root1 := Elkies28.K28Q005.datum174.root
  root2 := Elkies28.K28Q005.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19590, by decide⟩ ⟨19591, by decide⟩ ⟨19592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136923) = [(19590, 2), (19591, 2), (19592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum173 (mem097 Elkies28.K28Q005.datum173 hm0) ⟨19590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum174 (mem097 Elkies28.K28Q005.datum174 hm1) ⟨19591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum175 (mem097 Elkies28.K28Q005.datum175 hm2) ⟨19592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136923

namespace Row136924
local instance : Fact (Nat.Prime 219757) := ⟨Elkies28.K28Q005.datum181.prime⟩
noncomputable def split : SplitData 219757 where
  t0 := Elkies28.K28Q005.datum181.translatedRoot
  t1 := Elkies28.K28Q005.datum182.translatedRoot
  t2 := Elkies28.K28Q005.datum183.translatedRoot
  exponent := Elkies28.K28Q005.datum181.exponent
  root0 := Elkies28.K28Q005.datum181.root
  root1 := Elkies28.K28Q005.datum182.root
  root2 := Elkies28.K28Q005.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19598, by decide⟩ ⟨19599, by decide⟩ ⟨19600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136924) = [(19598, 2), (19599, 2), (19600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ Elkies28.K28C097.rawData := by simp [Elkies28.K28C097.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum181 (mem097 Elkies28.K28Q005.datum181 hm0) ⟨19598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum182 (mem097 Elkies28.K28Q005.datum182 hm1) ⟨19599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum183 (mem098 Elkies28.K28Q005.datum183 hm2) ⟨19600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136924

namespace Row136925
local instance : Fact (Nat.Prime 219767) := ⟨Elkies28.K28Q005.datum186.prime⟩
noncomputable def split : SplitData 219767 where
  t0 := Elkies28.K28Q005.datum186.translatedRoot
  t1 := Elkies28.K28Q005.datum187.translatedRoot
  t2 := Elkies28.K28Q005.datum188.translatedRoot
  exponent := Elkies28.K28Q005.datum186.exponent
  root0 := Elkies28.K28Q005.datum186.root
  root1 := Elkies28.K28Q005.datum187.root
  root2 := Elkies28.K28Q005.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19603, by decide⟩ ⟨19604, by decide⟩ ⟨19605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136925) = [(19603, 2), (19604, 2), (19605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum186 (mem098 Elkies28.K28Q005.datum186 hm0) ⟨19603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum187 (mem098 Elkies28.K28Q005.datum187 hm1) ⟨19604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum188 (mem098 Elkies28.K28Q005.datum188 hm2) ⟨19605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136925

namespace Row136926
local instance : Fact (Nat.Prime 219809) := ⟨Elkies28.K28Q005.datum191.prime⟩
noncomputable def split : SplitData 219809 where
  t0 := Elkies28.K28Q005.datum191.translatedRoot
  t1 := Elkies28.K28Q005.datum192.translatedRoot
  t2 := Elkies28.K28Q005.datum193.translatedRoot
  exponent := Elkies28.K28Q005.datum191.exponent
  root0 := Elkies28.K28Q005.datum191.root
  root1 := Elkies28.K28Q005.datum192.root
  root2 := Elkies28.K28Q005.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19608, by decide⟩ ⟨19609, by decide⟩ ⟨19610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136926) = [(19608, 2), (19609, 2), (19610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum191 (mem098 Elkies28.K28Q005.datum191 hm0) ⟨19608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum192 (mem098 Elkies28.K28Q005.datum192 hm1) ⟨19609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum193 (mem098 Elkies28.K28Q005.datum193 hm2) ⟨19610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136926

namespace Row136927
local instance : Fact (Nat.Prime 219881) := ⟨Elkies28.K28Q005.datum197.prime⟩
noncomputable def split : SplitData 219881 where
  t0 := Elkies28.K28Q005.datum197.translatedRoot
  t1 := Elkies28.K28Q005.datum198.translatedRoot
  t2 := Elkies28.K28Q005.datum199.translatedRoot
  exponent := Elkies28.K28Q005.datum197.exponent
  root0 := Elkies28.K28Q005.datum197.root
  root1 := Elkies28.K28Q005.datum198.root
  root2 := Elkies28.K28Q005.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19614, by decide⟩ ⟨19615, by decide⟩ ⟨19616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136927) = [(19614, 2), (19615, 2), (19616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum197 (mem098 Elkies28.K28Q005.datum197 hm0) ⟨19614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum198 (mem098 Elkies28.K28Q005.datum198 hm1) ⟨19615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum199 (mem098 Elkies28.K28Q005.datum199 hm2) ⟨19616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136927

namespace Row136928
local instance : Fact (Nat.Prime 219971) := ⟨Elkies28.K28Q005.datum209.prime⟩
noncomputable def split : SplitData 219971 where
  t0 := Elkies28.K28Q005.datum209.translatedRoot
  t1 := Elkies28.K28Q005.datum210.translatedRoot
  t2 := Elkies28.K28Q005.datum211.translatedRoot
  exponent := Elkies28.K28Q005.datum209.exponent
  root0 := Elkies28.K28Q005.datum209.root
  root1 := Elkies28.K28Q005.datum210.root
  root2 := Elkies28.K28Q005.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19626, by decide⟩ ⟨19627, by decide⟩ ⟨19628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136928) = [(19626, 2), (19627, 2), (19628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum209 (mem098 Elkies28.K28Q005.datum209 hm0) ⟨19626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum210 (mem098 Elkies28.K28Q005.datum210 hm1) ⟨19627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum211 (mem098 Elkies28.K28Q005.datum211 hm2) ⟨19628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136928

namespace Row136929
local instance : Fact (Nat.Prime 220063) := ⟨Elkies28.K28Q005.datum217.prime⟩
noncomputable def split : SplitData 220063 where
  t0 := Elkies28.K28Q005.datum217.translatedRoot
  t1 := Elkies28.K28Q005.datum218.translatedRoot
  t2 := Elkies28.K28Q005.datum219.translatedRoot
  exponent := Elkies28.K28Q005.datum217.exponent
  root0 := Elkies28.K28Q005.datum217.root
  root1 := Elkies28.K28Q005.datum218.root
  root2 := Elkies28.K28Q005.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19634, by decide⟩ ⟨19635, by decide⟩ ⟨19636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136929) = [(19634, 2), (19635, 2), (19636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum217 (mem098 Elkies28.K28Q005.datum217 hm0) ⟨19634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum218 (mem098 Elkies28.K28Q005.datum218 hm1) ⟨19635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum219 (mem098 Elkies28.K28Q005.datum219 hm2) ⟨19636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136929

namespace Row136930
local instance : Fact (Nat.Prime 220291) := ⟨Elkies28.K28Q005.datum224.prime⟩
noncomputable def split : SplitData 220291 where
  t0 := Elkies28.K28Q005.datum224.translatedRoot
  t1 := Elkies28.K28Q005.datum225.translatedRoot
  t2 := Elkies28.K28Q005.datum226.translatedRoot
  exponent := Elkies28.K28Q005.datum224.exponent
  root0 := Elkies28.K28Q005.datum224.root
  root1 := Elkies28.K28Q005.datum225.root
  root2 := Elkies28.K28Q005.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19641, by decide⟩ ⟨19642, by decide⟩ ⟨19643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136930) = [(19641, 2), (19642, 2), (19643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum224 (mem098 Elkies28.K28Q005.datum224 hm0) ⟨19641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum225 (mem098 Elkies28.K28Q005.datum225 hm1) ⟨19642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum226 (mem098 Elkies28.K28Q005.datum226 hm2) ⟨19643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136930

namespace Row136931
local instance : Fact (Nat.Prime 220373) := ⟨Elkies28.K28Q005.datum232.prime⟩
noncomputable def split : SplitData 220373 where
  t0 := Elkies28.K28Q005.datum232.translatedRoot
  t1 := Elkies28.K28Q005.datum233.translatedRoot
  t2 := Elkies28.K28Q005.datum234.translatedRoot
  exponent := Elkies28.K28Q005.datum232.exponent
  root0 := Elkies28.K28Q005.datum232.root
  root1 := Elkies28.K28Q005.datum233.root
  root2 := Elkies28.K28Q005.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19649, by decide⟩ ⟨19650, by decide⟩ ⟨19651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136931) = [(19649, 2), (19650, 2), (19651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum232 (mem098 Elkies28.K28Q005.datum232 hm0) ⟨19649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum233 (mem098 Elkies28.K28Q005.datum233 hm1) ⟨19650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum234 (mem098 Elkies28.K28Q005.datum234 hm2) ⟨19651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136931

namespace Row136932
local instance : Fact (Nat.Prime 220471) := ⟨Elkies28.K28Q005.datum239.prime⟩
noncomputable def split : SplitData 220471 where
  t0 := Elkies28.K28Q005.datum239.translatedRoot
  t1 := Elkies28.K28Q005.datum240.translatedRoot
  t2 := Elkies28.K28Q005.datum241.translatedRoot
  exponent := Elkies28.K28Q005.datum239.exponent
  root0 := Elkies28.K28Q005.datum239.root
  root1 := Elkies28.K28Q005.datum240.root
  root2 := Elkies28.K28Q005.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19656, by decide⟩ ⟨19657, by decide⟩ ⟨19658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136932) = [(19656, 2), (19657, 2), (19658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum239 (mem098 Elkies28.K28Q005.datum239 hm0) ⟨19656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum240 (mem098 Elkies28.K28Q005.datum240 hm1) ⟨19657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum241 (mem098 Elkies28.K28Q005.datum241 hm2) ⟨19658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136932

namespace Row136933
local instance : Fact (Nat.Prime 220589) := ⟨Elkies28.K28Q005.datum246.prime⟩
noncomputable def split : SplitData 220589 where
  t0 := Elkies28.K28Q005.datum246.translatedRoot
  t1 := Elkies28.K28Q005.datum247.translatedRoot
  t2 := Elkies28.K28Q005.datum248.translatedRoot
  exponent := Elkies28.K28Q005.datum246.exponent
  root0 := Elkies28.K28Q005.datum246.root
  root1 := Elkies28.K28Q005.datum247.root
  root2 := Elkies28.K28Q005.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19663, by decide⟩ ⟨19664, by decide⟩ ⟨19665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136933) = [(19663, 2), (19664, 2), (19665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum246 (mem098 Elkies28.K28Q005.datum246 hm0) ⟨19663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum247 (mem098 Elkies28.K28Q005.datum247 hm1) ⟨19664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum248 (mem098 Elkies28.K28Q005.datum248 hm2) ⟨19665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136933

namespace Row136934
local instance : Fact (Nat.Prime 220613) := ⟨Elkies28.K28Q005.datum249.prime⟩
noncomputable def split : SplitData 220613 where
  t0 := Elkies28.K28Q005.datum249.translatedRoot
  t1 := Elkies28.K28Q005.datum250.translatedRoot
  t2 := Elkies28.K28Q005.datum251.translatedRoot
  exponent := Elkies28.K28Q005.datum249.exponent
  root0 := Elkies28.K28Q005.datum249.root
  root1 := Elkies28.K28Q005.datum250.root
  root2 := Elkies28.K28Q005.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19666, by decide⟩ ⟨19667, by decide⟩ ⟨19668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136934) = [(19666, 2), (19667, 2), (19668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum249 (mem098 Elkies28.K28Q005.datum249 hm0) ⟨19666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum250 (mem098 Elkies28.K28Q005.datum250 hm1) ⟨19667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum251 (mem098 Elkies28.K28Q005.datum251 hm2) ⟨19668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136934

namespace Row136935
local instance : Fact (Nat.Prime 220663) := ⟨Elkies28.K28Q005.datum252.prime⟩
noncomputable def split : SplitData 220663 where
  t0 := Elkies28.K28Q005.datum252.translatedRoot
  t1 := Elkies28.K28Q005.datum253.translatedRoot
  t2 := Elkies28.K28Q005.datum254.translatedRoot
  exponent := Elkies28.K28Q005.datum252.exponent
  root0 := Elkies28.K28Q005.datum252.root
  root1 := Elkies28.K28Q005.datum253.root
  root2 := Elkies28.K28Q005.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19669, by decide⟩ ⟨19670, by decide⟩ ⟨19671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136935) = [(19669, 2), (19670, 2), (19671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum252 (mem098 Elkies28.K28Q005.datum252 hm0) ⟨19669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum253 (mem098 Elkies28.K28Q005.datum253 hm1) ⟨19670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum254 (mem098 Elkies28.K28Q005.datum254 hm2) ⟨19671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136935

namespace Row136936
local instance : Fact (Nat.Prime 220709) := ⟨Elkies28.K28Q005.datum259.prime⟩
noncomputable def split : SplitData 220709 where
  t0 := Elkies28.K28Q005.datum259.translatedRoot
  t1 := Elkies28.K28Q005.datum260.translatedRoot
  t2 := Elkies28.K28Q005.datum261.translatedRoot
  exponent := Elkies28.K28Q005.datum259.exponent
  root0 := Elkies28.K28Q005.datum259.root
  root1 := Elkies28.K28Q005.datum260.root
  root2 := Elkies28.K28Q005.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19676, by decide⟩ ⟨19677, by decide⟩ ⟨19678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136936) = [(19676, 2), (19677, 2), (19678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum259 (mem098 Elkies28.K28Q005.datum259 hm0) ⟨19676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum260 (mem098 Elkies28.K28Q005.datum260 hm1) ⟨19677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum261 (mem098 Elkies28.K28Q005.datum261 hm2) ⟨19678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136936

namespace Row136937
local instance : Fact (Nat.Prime 220721) := ⟨Elkies28.K28Q005.datum262.prime⟩
noncomputable def split : SplitData 220721 where
  t0 := Elkies28.K28Q005.datum262.translatedRoot
  t1 := Elkies28.K28Q005.datum263.translatedRoot
  t2 := Elkies28.K28Q005.datum264.translatedRoot
  exponent := Elkies28.K28Q005.datum262.exponent
  root0 := Elkies28.K28Q005.datum262.root
  root1 := Elkies28.K28Q005.datum263.root
  root2 := Elkies28.K28Q005.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19679, by decide⟩ ⟨19680, by decide⟩ ⟨19681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136937) = [(19679, 2), (19680, 2), (19681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum262 (mem098 Elkies28.K28Q005.datum262 hm0) ⟨19679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum263 (mem098 Elkies28.K28Q005.datum263 hm1) ⟨19680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum264 (mem098 Elkies28.K28Q005.datum264 hm2) ⟨19681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136937

namespace Row136938
local instance : Fact (Nat.Prime 220747) := ⟨Elkies28.K28Q005.datum265.prime⟩
noncomputable def split : SplitData 220747 where
  t0 := Elkies28.K28Q005.datum265.translatedRoot
  t1 := Elkies28.K28Q005.datum266.translatedRoot
  t2 := Elkies28.K28Q005.datum267.translatedRoot
  exponent := Elkies28.K28Q005.datum265.exponent
  root0 := Elkies28.K28Q005.datum265.root
  root1 := Elkies28.K28Q005.datum266.root
  root2 := Elkies28.K28Q005.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19682, by decide⟩ ⟨19683, by decide⟩ ⟨19684, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136938) = [(19682, 2), (19683, 2), (19684, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum265 (mem098 Elkies28.K28Q005.datum265 hm0) ⟨19682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum266 (mem098 Elkies28.K28Q005.datum266 hm1) ⟨19683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum267 (mem098 Elkies28.K28Q005.datum267 hm2) ⟨19684, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136938

namespace Row136939
local instance : Fact (Nat.Prime 220877) := ⟨Elkies28.K28Q005.datum274.prime⟩
noncomputable def split : SplitData 220877 where
  t0 := Elkies28.K28Q005.datum274.translatedRoot
  t1 := Elkies28.K28Q005.datum275.translatedRoot
  t2 := Elkies28.K28Q005.datum276.translatedRoot
  exponent := Elkies28.K28Q005.datum274.exponent
  root0 := Elkies28.K28Q005.datum274.root
  root1 := Elkies28.K28Q005.datum275.root
  root2 := Elkies28.K28Q005.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19691, by decide⟩ ⟨19692, by decide⟩ ⟨19693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136939) = [(19691, 2), (19692, 2), (19693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum274 (mem098 Elkies28.K28Q005.datum274 hm0) ⟨19691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum275 (mem098 Elkies28.K28Q005.datum275 hm1) ⟨19692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum276 (mem098 Elkies28.K28Q005.datum276 hm2) ⟨19693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136939

namespace Row136940
local instance : Fact (Nat.Prime 220889) := ⟨Elkies28.K28Q005.datum278.prime⟩
noncomputable def split : SplitData 220889 where
  t0 := Elkies28.K28Q005.datum278.translatedRoot
  t1 := Elkies28.K28Q005.datum279.translatedRoot
  t2 := Elkies28.K28Q005.datum280.translatedRoot
  exponent := Elkies28.K28Q005.datum278.exponent
  root0 := Elkies28.K28Q005.datum278.root
  root1 := Elkies28.K28Q005.datum279.root
  root2 := Elkies28.K28Q005.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19695, by decide⟩ ⟨19696, by decide⟩ ⟨19697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136940) = [(19695, 2), (19696, 2), (19697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum278 (mem098 Elkies28.K28Q005.datum278 hm0) ⟨19695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum279 (mem098 Elkies28.K28Q005.datum279 hm1) ⟨19696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum280 (mem098 Elkies28.K28Q005.datum280 hm2) ⟨19697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136940

namespace Row136941
local instance : Fact (Nat.Prime 221021) := ⟨Elkies28.K28Q005.datum286.prime⟩
noncomputable def split : SplitData 221021 where
  t0 := Elkies28.K28Q005.datum286.translatedRoot
  t1 := Elkies28.K28Q005.datum287.translatedRoot
  t2 := Elkies28.K28Q005.datum288.translatedRoot
  exponent := Elkies28.K28Q005.datum286.exponent
  root0 := Elkies28.K28Q005.datum286.root
  root1 := Elkies28.K28Q005.datum287.root
  root2 := Elkies28.K28Q005.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19703, by decide⟩ ⟨19704, by decide⟩ ⟨19705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136941) = [(19703, 2), (19704, 2), (19705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum286 (mem098 Elkies28.K28Q005.datum286 hm0) ⟨19703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum287 (mem098 Elkies28.K28Q005.datum287 hm1) ⟨19704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum288 (mem098 Elkies28.K28Q005.datum288 hm2) ⟨19705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136941

namespace Row136942
local instance : Fact (Nat.Prime 221171) := ⟨Elkies28.K28Q005.datum293.prime⟩
noncomputable def split : SplitData 221171 where
  t0 := Elkies28.K28Q005.datum293.translatedRoot
  t1 := Elkies28.K28Q005.datum294.translatedRoot
  t2 := Elkies28.K28Q005.datum295.translatedRoot
  exponent := Elkies28.K28Q005.datum293.exponent
  root0 := Elkies28.K28Q005.datum293.root
  root1 := Elkies28.K28Q005.datum294.root
  root2 := Elkies28.K28Q005.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19710, by decide⟩ ⟨19711, by decide⟩ ⟨19712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136942) = [(19710, 2), (19711, 2), (19712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum293 (mem098 Elkies28.K28Q005.datum293 hm0) ⟨19710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum294 (mem098 Elkies28.K28Q005.datum294 hm1) ⟨19711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum295 (mem098 Elkies28.K28Q005.datum295 hm2) ⟨19712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136942

namespace Row136943
local instance : Fact (Nat.Prime 221197) := ⟨Elkies28.K28Q005.datum297.prime⟩
noncomputable def split : SplitData 221197 where
  t0 := Elkies28.K28Q005.datum297.translatedRoot
  t1 := Elkies28.K28Q005.datum298.translatedRoot
  t2 := Elkies28.K28Q005.datum299.translatedRoot
  exponent := Elkies28.K28Q005.datum297.exponent
  root0 := Elkies28.K28Q005.datum297.root
  root1 := Elkies28.K28Q005.datum298.root
  root2 := Elkies28.K28Q005.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19714, by decide⟩ ⟨19715, by decide⟩ ⟨19716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136943) = [(19714, 2), (19715, 2), (19716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum297 (mem098 Elkies28.K28Q005.datum297 hm0) ⟨19714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum298 (mem098 Elkies28.K28Q005.datum298 hm1) ⟨19715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum299 (mem098 Elkies28.K28Q005.datum299 hm2) ⟨19716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136943

namespace Row136944
local instance : Fact (Nat.Prime 221219) := ⟨Elkies28.K28Q005.datum301.prime⟩
noncomputable def split : SplitData 221219 where
  t0 := Elkies28.K28Q005.datum301.translatedRoot
  t1 := Elkies28.K28Q005.datum302.translatedRoot
  t2 := Elkies28.K28Q005.datum303.translatedRoot
  exponent := Elkies28.K28Q005.datum301.exponent
  root0 := Elkies28.K28Q005.datum301.root
  root1 := Elkies28.K28Q005.datum302.root
  root2 := Elkies28.K28Q005.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19718, by decide⟩ ⟨19719, by decide⟩ ⟨19720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136944) = [(19718, 2), (19719, 2), (19720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum301 (mem098 Elkies28.K28Q005.datum301 hm0) ⟨19718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum302 (mem098 Elkies28.K28Q005.datum302 hm1) ⟨19719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum303 (mem098 Elkies28.K28Q005.datum303 hm2) ⟨19720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136944

namespace Row136945
local instance : Fact (Nat.Prime 221261) := ⟨Elkies28.K28Q005.datum307.prime⟩
noncomputable def split : SplitData 221261 where
  t0 := Elkies28.K28Q005.datum307.translatedRoot
  t1 := Elkies28.K28Q005.datum308.translatedRoot
  t2 := Elkies28.K28Q005.datum309.translatedRoot
  exponent := Elkies28.K28Q005.datum307.exponent
  root0 := Elkies28.K28Q005.datum307.root
  root1 := Elkies28.K28Q005.datum308.root
  root2 := Elkies28.K28Q005.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19724, by decide⟩ ⟨19725, by decide⟩ ⟨19726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136945) = [(19724, 2), (19725, 2), (19726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum307 (mem098 Elkies28.K28Q005.datum307 hm0) ⟨19724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum308 (mem098 Elkies28.K28Q005.datum308 hm1) ⟨19725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum309 (mem098 Elkies28.K28Q005.datum309 hm2) ⟨19726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136945

namespace Row136946
local instance : Fact (Nat.Prime 221317) := ⟨Elkies28.K28Q005.datum312.prime⟩
noncomputable def split : SplitData 221317 where
  t0 := Elkies28.K28Q005.datum312.translatedRoot
  t1 := Elkies28.K28Q005.datum313.translatedRoot
  t2 := Elkies28.K28Q005.datum314.translatedRoot
  exponent := Elkies28.K28Q005.datum312.exponent
  root0 := Elkies28.K28Q005.datum312.root
  root1 := Elkies28.K28Q005.datum313.root
  root2 := Elkies28.K28Q005.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19729, by decide⟩ ⟨19730, by decide⟩ ⟨19731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136946) = [(19729, 2), (19730, 2), (19731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum312 (mem098 Elkies28.K28Q005.datum312 hm0) ⟨19729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum313 (mem098 Elkies28.K28Q005.datum313 hm1) ⟨19730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum314 (mem098 Elkies28.K28Q005.datum314 hm2) ⟨19731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136946

namespace Row136947
local instance : Fact (Nat.Prime 221537) := ⟨Elkies28.K28Q005.datum323.prime⟩
noncomputable def split : SplitData 221537 where
  t0 := Elkies28.K28Q005.datum323.translatedRoot
  t1 := Elkies28.K28Q005.datum324.translatedRoot
  t2 := Elkies28.K28Q005.datum325.translatedRoot
  exponent := Elkies28.K28Q005.datum323.exponent
  root0 := Elkies28.K28Q005.datum323.root
  root1 := Elkies28.K28Q005.datum324.root
  root2 := Elkies28.K28Q005.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨19740, by decide⟩ ⟨19741, by decide⟩ ⟨19742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136947) = [(19740, 2), (19741, 2), (19742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ Elkies28.K28C098.rawData := by simp [Elkies28.K28C098.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q005.datum323 (mem098 Elkies28.K28Q005.datum323 hm0) ⟨19740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum324 (mem098 Elkies28.K28Q005.datum324 hm1) ⟨19741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q005.datum325 (mem098 Elkies28.K28Q005.datum325 hm2) ⟨19742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136947

def part000 : List (Fin 149155) := [rowFin 136848, rowFin 136849, rowFin 136850, rowFin 136851, rowFin 136852, rowFin 136853, rowFin 136854, rowFin 136855, rowFin 136856, rowFin 136857]

def part001 : List (Fin 149155) := [rowFin 136858, rowFin 136859, rowFin 136860, rowFin 136861, rowFin 136862, rowFin 136863, rowFin 136864, rowFin 136865, rowFin 136866, rowFin 136867]

def part002 : List (Fin 149155) := [rowFin 136868, rowFin 136869, rowFin 136870, rowFin 136871, rowFin 136872, rowFin 136873, rowFin 136874, rowFin 136875, rowFin 136876, rowFin 136877]

def part003 : List (Fin 149155) := [rowFin 136878, rowFin 136879, rowFin 136880, rowFin 136881, rowFin 136882, rowFin 136883, rowFin 136884, rowFin 136885, rowFin 136886, rowFin 136887]

def part004 : List (Fin 149155) := [rowFin 136888, rowFin 136889, rowFin 136890, rowFin 136891, rowFin 136892, rowFin 136893, rowFin 136894, rowFin 136895, rowFin 136896, rowFin 136897]

def part005 : List (Fin 149155) := [rowFin 136898, rowFin 136899, rowFin 136900, rowFin 136901, rowFin 136902, rowFin 136903, rowFin 136904, rowFin 136905, rowFin 136906, rowFin 136907]

def part006 : List (Fin 149155) := [rowFin 136908, rowFin 136909, rowFin 136910, rowFin 136911, rowFin 136912, rowFin 136913, rowFin 136914, rowFin 136915, rowFin 136916, rowFin 136917]

def part007 : List (Fin 149155) := [rowFin 136918, rowFin 136919, rowFin 136920, rowFin 136921, rowFin 136922, rowFin 136923, rowFin 136924, rowFin 136925, rowFin 136926, rowFin 136927]

def part008 : List (Fin 149155) := [rowFin 136928, rowFin 136929, rowFin 136930, rowFin 136931, rowFin 136932, rowFin 136933, rowFin 136934, rowFin 136935, rowFin 136936, rowFin 136937]

def part009 : List (Fin 149155) := [rowFin 136938, rowFin 136939, rowFin 136940, rowFin 136941, rowFin 136942, rowFin 136943, rowFin 136944, rowFin 136945, rowFin 136946, rowFin 136947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136848.done (And.intro Row136849.done (And.intro Row136850.done (And.intro Row136851.done (And.intro Row136852.done (And.intro Row136853.done (And.intro Row136854.done (And.intro Row136855.done (And.intro Row136856.done (Row136857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136858.done (And.intro Row136859.done (And.intro Row136860.done (And.intro Row136861.done (And.intro Row136862.done (And.intro Row136863.done (And.intro Row136864.done (And.intro Row136865.done (And.intro Row136866.done (Row136867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136868.done (And.intro Row136869.done (And.intro Row136870.done (And.intro Row136871.done (And.intro Row136872.done (And.intro Row136873.done (And.intro Row136874.done (And.intro Row136875.done (And.intro Row136876.done (Row136877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136878.done (And.intro Row136879.done (And.intro Row136880.done (And.intro Row136881.done (And.intro Row136882.done (And.intro Row136883.done (And.intro Row136884.done (And.intro Row136885.done (And.intro Row136886.done (Row136887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136888.done (And.intro Row136889.done (And.intro Row136890.done (And.intro Row136891.done (And.intro Row136892.done (And.intro Row136893.done (And.intro Row136894.done (And.intro Row136895.done (And.intro Row136896.done (Row136897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136898.done (And.intro Row136899.done (And.intro Row136900.done (And.intro Row136901.done (And.intro Row136902.done (And.intro Row136903.done (And.intro Row136904.done (And.intro Row136905.done (And.intro Row136906.done (Row136907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136908.done (And.intro Row136909.done (And.intro Row136910.done (And.intro Row136911.done (And.intro Row136912.done (And.intro Row136913.done (And.intro Row136914.done (And.intro Row136915.done (And.intro Row136916.done (Row136917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136918.done (And.intro Row136919.done (And.intro Row136920.done (And.intro Row136921.done (And.intro Row136922.done (And.intro Row136923.done (And.intro Row136924.done (And.intro Row136925.done (And.intro Row136926.done (Row136927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136928.done (And.intro Row136929.done (And.intro Row136930.done (And.intro Row136931.done (And.intro Row136932.done (And.intro Row136933.done (And.intro Row136934.done (And.intro Row136935.done (And.intro Row136936.done (Row136937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136938.done (And.intro Row136939.done (And.intro Row136940.done (And.intro Row136941.done (And.intro Row136942.done (And.intro Row136943.done (And.intro Row136944.done (And.intro Row136945.done (And.intro Row136946.done (Row136947.done)))))))))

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
end Elkies28.ScalarShards.G033
