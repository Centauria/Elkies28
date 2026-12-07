import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q068
import roots.K28Q069
import roots.K28Q070

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G076
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem224 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C224.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem225 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C225.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem226 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C226.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem227 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C227.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row141148
local instance : Fact (Nat.Prime 544001) := ⟨Elkies28.K28Q068.datum207.prime⟩
noncomputable def split : SplitData 544001 where
  t0 := Elkies28.K28Q068.datum207.translatedRoot
  t1 := Elkies28.K28Q068.datum208.translatedRoot
  t2 := Elkies28.K28Q068.datum209.translatedRoot
  exponent := Elkies28.K28Q068.datum207.exponent
  root0 := Elkies28.K28Q068.datum207.root
  root1 := Elkies28.K28Q068.datum208.root
  root2 := Elkies28.K28Q068.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44824, by decide⟩ ⟨44825, by decide⟩ ⟨44826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141148) = [(44824, 2), (44825, 2), (44826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum207 (mem224 Elkies28.K28Q068.datum207 hm0) ⟨44824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum208 (mem224 Elkies28.K28Q068.datum208 hm1) ⟨44825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum209 (mem224 Elkies28.K28Q068.datum209 hm2) ⟨44826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141148

namespace Row141149
local instance : Fact (Nat.Prime 544007) := ⟨Elkies28.K28Q068.datum210.prime⟩
noncomputable def split : SplitData 544007 where
  t0 := Elkies28.K28Q068.datum210.translatedRoot
  t1 := Elkies28.K28Q068.datum211.translatedRoot
  t2 := Elkies28.K28Q068.datum212.translatedRoot
  exponent := Elkies28.K28Q068.datum210.exponent
  root0 := Elkies28.K28Q068.datum210.root
  root1 := Elkies28.K28Q068.datum211.root
  root2 := Elkies28.K28Q068.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44827, by decide⟩ ⟨44828, by decide⟩ ⟨44829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141149) = [(44827, 2), (44828, 2), (44829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum210 (mem224 Elkies28.K28Q068.datum210 hm0) ⟨44827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum211 (mem224 Elkies28.K28Q068.datum211 hm1) ⟨44828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum212 (mem224 Elkies28.K28Q068.datum212 hm2) ⟨44829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141149

namespace Row141150
local instance : Fact (Nat.Prime 544031) := ⟨Elkies28.K28Q068.datum215.prime⟩
noncomputable def split : SplitData 544031 where
  t0 := Elkies28.K28Q068.datum215.translatedRoot
  t1 := Elkies28.K28Q068.datum216.translatedRoot
  t2 := Elkies28.K28Q068.datum217.translatedRoot
  exponent := Elkies28.K28Q068.datum215.exponent
  root0 := Elkies28.K28Q068.datum215.root
  root1 := Elkies28.K28Q068.datum216.root
  root2 := Elkies28.K28Q068.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44832, by decide⟩ ⟨44833, by decide⟩ ⟨44834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141150) = [(44832, 2), (44833, 2), (44834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum215 (mem224 Elkies28.K28Q068.datum215 hm0) ⟨44832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum216 (mem224 Elkies28.K28Q068.datum216 hm1) ⟨44833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum217 (mem224 Elkies28.K28Q068.datum217 hm2) ⟨44834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141150

namespace Row141151
local instance : Fact (Nat.Prime 544177) := ⟨Elkies28.K28Q068.datum223.prime⟩
noncomputable def split : SplitData 544177 where
  t0 := Elkies28.K28Q068.datum223.translatedRoot
  t1 := Elkies28.K28Q068.datum224.translatedRoot
  t2 := Elkies28.K28Q068.datum225.translatedRoot
  exponent := Elkies28.K28Q068.datum223.exponent
  root0 := Elkies28.K28Q068.datum223.root
  root1 := Elkies28.K28Q068.datum224.root
  root2 := Elkies28.K28Q068.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44840, by decide⟩ ⟨44841, by decide⟩ ⟨44842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141151) = [(44840, 2), (44841, 2), (44842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum223 (mem224 Elkies28.K28Q068.datum223 hm0) ⟨44840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum224 (mem224 Elkies28.K28Q068.datum224 hm1) ⟨44841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum225 (mem224 Elkies28.K28Q068.datum225 hm2) ⟨44842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141151

namespace Row141152
local instance : Fact (Nat.Prime 544259) := ⟨Elkies28.K28Q068.datum228.prime⟩
noncomputable def split : SplitData 544259 where
  t0 := Elkies28.K28Q068.datum228.translatedRoot
  t1 := Elkies28.K28Q068.datum229.translatedRoot
  t2 := Elkies28.K28Q068.datum230.translatedRoot
  exponent := Elkies28.K28Q068.datum228.exponent
  root0 := Elkies28.K28Q068.datum228.root
  root1 := Elkies28.K28Q068.datum229.root
  root2 := Elkies28.K28Q068.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44845, by decide⟩ ⟨44846, by decide⟩ ⟨44847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141152) = [(44845, 2), (44846, 2), (44847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum228 (mem224 Elkies28.K28Q068.datum228 hm0) ⟨44845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum229 (mem224 Elkies28.K28Q068.datum229 hm1) ⟨44846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum230 (mem224 Elkies28.K28Q068.datum230 hm2) ⟨44847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141152

namespace Row141153
local instance : Fact (Nat.Prime 544279) := ⟨Elkies28.K28Q068.datum232.prime⟩
noncomputable def split : SplitData 544279 where
  t0 := Elkies28.K28Q068.datum232.translatedRoot
  t1 := Elkies28.K28Q068.datum233.translatedRoot
  t2 := Elkies28.K28Q068.datum234.translatedRoot
  exponent := Elkies28.K28Q068.datum232.exponent
  root0 := Elkies28.K28Q068.datum232.root
  root1 := Elkies28.K28Q068.datum233.root
  root2 := Elkies28.K28Q068.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44849, by decide⟩ ⟨44850, by decide⟩ ⟨44851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141153) = [(44849, 2), (44850, 2), (44851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum232 (mem224 Elkies28.K28Q068.datum232 hm0) ⟨44849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum233 (mem224 Elkies28.K28Q068.datum233 hm1) ⟨44850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum234 (mem224 Elkies28.K28Q068.datum234 hm2) ⟨44851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141153

namespace Row141154
local instance : Fact (Nat.Prime 544471) := ⟨Elkies28.K28Q068.datum236.prime⟩
noncomputable def split : SplitData 544471 where
  t0 := Elkies28.K28Q068.datum236.translatedRoot
  t1 := Elkies28.K28Q068.datum237.translatedRoot
  t2 := Elkies28.K28Q068.datum238.translatedRoot
  exponent := Elkies28.K28Q068.datum236.exponent
  root0 := Elkies28.K28Q068.datum236.root
  root1 := Elkies28.K28Q068.datum237.root
  root2 := Elkies28.K28Q068.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44853, by decide⟩ ⟨44854, by decide⟩ ⟨44855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141154) = [(44853, 2), (44854, 2), (44855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum236 (mem224 Elkies28.K28Q068.datum236 hm0) ⟨44853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum237 (mem224 Elkies28.K28Q068.datum237 hm1) ⟨44854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum238 (mem224 Elkies28.K28Q068.datum238 hm2) ⟨44855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141154

namespace Row141155
local instance : Fact (Nat.Prime 544477) := ⟨Elkies28.K28Q068.datum239.prime⟩
noncomputable def split : SplitData 544477 where
  t0 := Elkies28.K28Q068.datum239.translatedRoot
  t1 := Elkies28.K28Q068.datum240.translatedRoot
  t2 := Elkies28.K28Q068.datum241.translatedRoot
  exponent := Elkies28.K28Q068.datum239.exponent
  root0 := Elkies28.K28Q068.datum239.root
  root1 := Elkies28.K28Q068.datum240.root
  root2 := Elkies28.K28Q068.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44856, by decide⟩ ⟨44857, by decide⟩ ⟨44858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141155) = [(44856, 2), (44857, 2), (44858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum239 (mem224 Elkies28.K28Q068.datum239 hm0) ⟨44856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum240 (mem224 Elkies28.K28Q068.datum240 hm1) ⟨44857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum241 (mem224 Elkies28.K28Q068.datum241 hm2) ⟨44858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141155

namespace Row141156
local instance : Fact (Nat.Prime 544487) := ⟨Elkies28.K28Q068.datum242.prime⟩
noncomputable def split : SplitData 544487 where
  t0 := Elkies28.K28Q068.datum242.translatedRoot
  t1 := Elkies28.K28Q068.datum243.translatedRoot
  t2 := Elkies28.K28Q068.datum244.translatedRoot
  exponent := Elkies28.K28Q068.datum242.exponent
  root0 := Elkies28.K28Q068.datum242.root
  root1 := Elkies28.K28Q068.datum243.root
  root2 := Elkies28.K28Q068.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44859, by decide⟩ ⟨44860, by decide⟩ ⟨44861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141156) = [(44859, 2), (44860, 2), (44861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum242 (mem224 Elkies28.K28Q068.datum242 hm0) ⟨44859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum243 (mem224 Elkies28.K28Q068.datum243 hm1) ⟨44860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum244 (mem224 Elkies28.K28Q068.datum244 hm2) ⟨44861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141156

namespace Row141157
local instance : Fact (Nat.Prime 544513) := ⟨Elkies28.K28Q068.datum245.prime⟩
noncomputable def split : SplitData 544513 where
  t0 := Elkies28.K28Q068.datum245.translatedRoot
  t1 := Elkies28.K28Q068.datum246.translatedRoot
  t2 := Elkies28.K28Q068.datum247.translatedRoot
  exponent := Elkies28.K28Q068.datum245.exponent
  root0 := Elkies28.K28Q068.datum245.root
  root1 := Elkies28.K28Q068.datum246.root
  root2 := Elkies28.K28Q068.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44862, by decide⟩ ⟨44863, by decide⟩ ⟨44864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141157) = [(44862, 2), (44863, 2), (44864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum245 (mem224 Elkies28.K28Q068.datum245 hm0) ⟨44862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum246 (mem224 Elkies28.K28Q068.datum246 hm1) ⟨44863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum247 (mem224 Elkies28.K28Q068.datum247 hm2) ⟨44864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141157

namespace Row141158
local instance : Fact (Nat.Prime 544667) := ⟨Elkies28.K28Q068.datum254.prime⟩
noncomputable def split : SplitData 544667 where
  t0 := Elkies28.K28Q068.datum254.translatedRoot
  t1 := Elkies28.K28Q068.datum255.translatedRoot
  t2 := Elkies28.K28Q068.datum256.translatedRoot
  exponent := Elkies28.K28Q068.datum254.exponent
  root0 := Elkies28.K28Q068.datum254.root
  root1 := Elkies28.K28Q068.datum255.root
  root2 := Elkies28.K28Q068.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44871, by decide⟩ ⟨44872, by decide⟩ ⟨44873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141158) = [(44871, 2), (44872, 2), (44873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum254 (mem224 Elkies28.K28Q068.datum254 hm0) ⟨44871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum255 (mem224 Elkies28.K28Q068.datum255 hm1) ⟨44872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum256 (mem224 Elkies28.K28Q068.datum256 hm2) ⟨44873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141158

namespace Row141159
local instance : Fact (Nat.Prime 544727) := ⟨Elkies28.K28Q068.datum261.prime⟩
noncomputable def split : SplitData 544727 where
  t0 := Elkies28.K28Q068.datum261.translatedRoot
  t1 := Elkies28.K28Q068.datum262.translatedRoot
  t2 := Elkies28.K28Q068.datum263.translatedRoot
  exponent := Elkies28.K28Q068.datum261.exponent
  root0 := Elkies28.K28Q068.datum261.root
  root1 := Elkies28.K28Q068.datum262.root
  root2 := Elkies28.K28Q068.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44878, by decide⟩ ⟨44879, by decide⟩ ⟨44880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141159) = [(44878, 2), (44879, 2), (44880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum261 (mem224 Elkies28.K28Q068.datum261 hm0) ⟨44878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum262 (mem224 Elkies28.K28Q068.datum262 hm1) ⟨44879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum263 (mem224 Elkies28.K28Q068.datum263 hm2) ⟨44880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141159

namespace Row141160
local instance : Fact (Nat.Prime 544837) := ⟨Elkies28.K28Q068.datum267.prime⟩
noncomputable def split : SplitData 544837 where
  t0 := Elkies28.K28Q068.datum267.translatedRoot
  t1 := Elkies28.K28Q068.datum268.translatedRoot
  t2 := Elkies28.K28Q068.datum269.translatedRoot
  exponent := Elkies28.K28Q068.datum267.exponent
  root0 := Elkies28.K28Q068.datum267.root
  root1 := Elkies28.K28Q068.datum268.root
  root2 := Elkies28.K28Q068.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44884, by decide⟩ ⟨44885, by decide⟩ ⟨44886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141160) = [(44884, 2), (44885, 2), (44886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum267 (mem224 Elkies28.K28Q068.datum267 hm0) ⟨44884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum268 (mem224 Elkies28.K28Q068.datum268 hm1) ⟨44885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum269 (mem224 Elkies28.K28Q068.datum269 hm2) ⟨44886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141160

namespace Row141161
local instance : Fact (Nat.Prime 544937) := ⟨Elkies28.K28Q068.datum278.prime⟩
noncomputable def split : SplitData 544937 where
  t0 := Elkies28.K28Q068.datum278.translatedRoot
  t1 := Elkies28.K28Q068.datum279.translatedRoot
  t2 := Elkies28.K28Q068.datum280.translatedRoot
  exponent := Elkies28.K28Q068.datum278.exponent
  root0 := Elkies28.K28Q068.datum278.root
  root1 := Elkies28.K28Q068.datum279.root
  root2 := Elkies28.K28Q068.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44895, by decide⟩ ⟨44896, by decide⟩ ⟨44897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141161) = [(44895, 2), (44896, 2), (44897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum278 (mem224 Elkies28.K28Q068.datum278 hm0) ⟨44895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum279 (mem224 Elkies28.K28Q068.datum279 hm1) ⟨44896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum280 (mem224 Elkies28.K28Q068.datum280 hm2) ⟨44897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141161

namespace Row141162
local instance : Fact (Nat.Prime 545093) := ⟨Elkies28.K28Q068.datum286.prime⟩
noncomputable def split : SplitData 545093 where
  t0 := Elkies28.K28Q068.datum286.translatedRoot
  t1 := Elkies28.K28Q068.datum287.translatedRoot
  t2 := Elkies28.K28Q068.datum288.translatedRoot
  exponent := Elkies28.K28Q068.datum286.exponent
  root0 := Elkies28.K28Q068.datum286.root
  root1 := Elkies28.K28Q068.datum287.root
  root2 := Elkies28.K28Q068.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44903, by decide⟩ ⟨44904, by decide⟩ ⟨44905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141162) = [(44903, 2), (44904, 2), (44905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum286 (mem224 Elkies28.K28Q068.datum286 hm0) ⟨44903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum287 (mem224 Elkies28.K28Q068.datum287 hm1) ⟨44904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum288 (mem224 Elkies28.K28Q068.datum288 hm2) ⟨44905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141162

namespace Row141163
local instance : Fact (Nat.Prime 545131) := ⟨Elkies28.K28Q068.datum289.prime⟩
noncomputable def split : SplitData 545131 where
  t0 := Elkies28.K28Q068.datum289.translatedRoot
  t1 := Elkies28.K28Q068.datum290.translatedRoot
  t2 := Elkies28.K28Q068.datum291.translatedRoot
  exponent := Elkies28.K28Q068.datum289.exponent
  root0 := Elkies28.K28Q068.datum289.root
  root1 := Elkies28.K28Q068.datum290.root
  root2 := Elkies28.K28Q068.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44906, by decide⟩ ⟨44907, by decide⟩ ⟨44908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141163) = [(44906, 2), (44907, 2), (44908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum289 (mem224 Elkies28.K28Q068.datum289 hm0) ⟨44906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum290 (mem224 Elkies28.K28Q068.datum290 hm1) ⟨44907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum291 (mem224 Elkies28.K28Q068.datum291 hm2) ⟨44908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141163

namespace Row141164
local instance : Fact (Nat.Prime 545161) := ⟨Elkies28.K28Q068.datum294.prime⟩
noncomputable def split : SplitData 545161 where
  t0 := Elkies28.K28Q068.datum294.translatedRoot
  t1 := Elkies28.K28Q068.datum295.translatedRoot
  t2 := Elkies28.K28Q068.datum296.translatedRoot
  exponent := Elkies28.K28Q068.datum294.exponent
  root0 := Elkies28.K28Q068.datum294.root
  root1 := Elkies28.K28Q068.datum295.root
  root2 := Elkies28.K28Q068.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44911, by decide⟩ ⟨44912, by decide⟩ ⟨44913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141164) = [(44911, 2), (44912, 2), (44913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum294 (mem224 Elkies28.K28Q068.datum294 hm0) ⟨44911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum295 (mem224 Elkies28.K28Q068.datum295 hm1) ⟨44912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum296 (mem224 Elkies28.K28Q068.datum296 hm2) ⟨44913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141164

namespace Row141165
local instance : Fact (Nat.Prime 545449) := ⟨Elkies28.K28Q068.datum304.prime⟩
noncomputable def split : SplitData 545449 where
  t0 := Elkies28.K28Q068.datum304.translatedRoot
  t1 := Elkies28.K28Q068.datum305.translatedRoot
  t2 := Elkies28.K28Q068.datum306.translatedRoot
  exponent := Elkies28.K28Q068.datum304.exponent
  root0 := Elkies28.K28Q068.datum304.root
  root1 := Elkies28.K28Q068.datum305.root
  root2 := Elkies28.K28Q068.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44921, by decide⟩ ⟨44922, by decide⟩ ⟨44923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141165) = [(44921, 2), (44922, 2), (44923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum304 (mem224 Elkies28.K28Q068.datum304 hm0) ⟨44921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum305 (mem224 Elkies28.K28Q068.datum305 hm1) ⟨44922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum306 (mem224 Elkies28.K28Q068.datum306 hm2) ⟨44923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141165

namespace Row141166
local instance : Fact (Nat.Prime 545527) := ⟨Elkies28.K28Q068.datum310.prime⟩
noncomputable def split : SplitData 545527 where
  t0 := Elkies28.K28Q068.datum310.translatedRoot
  t1 := Elkies28.K28Q068.datum311.translatedRoot
  t2 := Elkies28.K28Q068.datum312.translatedRoot
  exponent := Elkies28.K28Q068.datum310.exponent
  root0 := Elkies28.K28Q068.datum310.root
  root1 := Elkies28.K28Q068.datum311.root
  root2 := Elkies28.K28Q068.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44927, by decide⟩ ⟨44928, by decide⟩ ⟨44929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141166) = [(44927, 2), (44928, 2), (44929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum310 (mem224 Elkies28.K28Q068.datum310 hm0) ⟨44927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum311 (mem224 Elkies28.K28Q068.datum311 hm1) ⟨44928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum312 (mem224 Elkies28.K28Q068.datum312 hm2) ⟨44929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141166

namespace Row141167
local instance : Fact (Nat.Prime 545549) := ⟨Elkies28.K28Q068.datum314.prime⟩
noncomputable def split : SplitData 545549 where
  t0 := Elkies28.K28Q068.datum314.translatedRoot
  t1 := Elkies28.K28Q068.datum315.translatedRoot
  t2 := Elkies28.K28Q068.datum316.translatedRoot
  exponent := Elkies28.K28Q068.datum314.exponent
  root0 := Elkies28.K28Q068.datum314.root
  root1 := Elkies28.K28Q068.datum315.root
  root2 := Elkies28.K28Q068.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44931, by decide⟩ ⟨44932, by decide⟩ ⟨44933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141167) = [(44931, 2), (44932, 2), (44933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum314 (mem224 Elkies28.K28Q068.datum314 hm0) ⟨44931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum315 (mem224 Elkies28.K28Q068.datum315 hm1) ⟨44932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum316 (mem224 Elkies28.K28Q068.datum316 hm2) ⟨44933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141167

namespace Row141168
local instance : Fact (Nat.Prime 545651) := ⟨Elkies28.K28Q068.datum322.prime⟩
noncomputable def split : SplitData 545651 where
  t0 := Elkies28.K28Q068.datum322.translatedRoot
  t1 := Elkies28.K28Q068.datum323.translatedRoot
  t2 := Elkies28.K28Q068.datum324.translatedRoot
  exponent := Elkies28.K28Q068.datum322.exponent
  root0 := Elkies28.K28Q068.datum322.root
  root1 := Elkies28.K28Q068.datum323.root
  root2 := Elkies28.K28Q068.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44939, by decide⟩ ⟨44940, by decide⟩ ⟨44941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141168) = [(44939, 2), (44940, 2), (44941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum322 (mem224 Elkies28.K28Q068.datum322 hm0) ⟨44939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum323 (mem224 Elkies28.K28Q068.datum323 hm1) ⟨44940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum324 (mem224 Elkies28.K28Q068.datum324 hm2) ⟨44941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141168

namespace Row141169
local instance : Fact (Nat.Prime 545893) := ⟨Elkies28.K28Q068.datum331.prime⟩
noncomputable def split : SplitData 545893 where
  t0 := Elkies28.K28Q068.datum331.translatedRoot
  t1 := Elkies28.K28Q068.datum332.translatedRoot
  t2 := Elkies28.K28Q068.datum333.translatedRoot
  exponent := Elkies28.K28Q068.datum331.exponent
  root0 := Elkies28.K28Q068.datum331.root
  root1 := Elkies28.K28Q068.datum332.root
  root2 := Elkies28.K28Q068.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44948, by decide⟩ ⟨44949, by decide⟩ ⟨44950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141169) = [(44948, 2), (44949, 2), (44950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum331 (mem224 Elkies28.K28Q068.datum331 hm0) ⟨44948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum332 (mem224 Elkies28.K28Q068.datum332 hm1) ⟨44949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum333 (mem224 Elkies28.K28Q068.datum333 hm2) ⟨44950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141169

namespace Row141170
local instance : Fact (Nat.Prime 546017) := ⟨Elkies28.K28Q068.datum341.prime⟩
noncomputable def split : SplitData 546017 where
  t0 := Elkies28.K28Q068.datum341.translatedRoot
  t1 := Elkies28.K28Q068.datum342.translatedRoot
  t2 := Elkies28.K28Q068.datum343.translatedRoot
  exponent := Elkies28.K28Q068.datum341.exponent
  root0 := Elkies28.K28Q068.datum341.root
  root1 := Elkies28.K28Q068.datum342.root
  root2 := Elkies28.K28Q068.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44958, by decide⟩ ⟨44959, by decide⟩ ⟨44960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141170) = [(44958, 2), (44959, 2), (44960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum341 (mem224 Elkies28.K28Q068.datum341 hm0) ⟨44958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum342 (mem224 Elkies28.K28Q068.datum342 hm1) ⟨44959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum343 (mem224 Elkies28.K28Q068.datum343 hm2) ⟨44960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141170

namespace Row141171
local instance : Fact (Nat.Prime 546071) := ⟨Elkies28.K28Q068.datum346.prime⟩
noncomputable def split : SplitData 546071 where
  t0 := Elkies28.K28Q068.datum346.translatedRoot
  t1 := Elkies28.K28Q068.datum347.translatedRoot
  t2 := Elkies28.K28Q068.datum348.translatedRoot
  exponent := Elkies28.K28Q068.datum346.exponent
  root0 := Elkies28.K28Q068.datum346.root
  root1 := Elkies28.K28Q068.datum347.root
  root2 := Elkies28.K28Q068.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44963, by decide⟩ ⟨44964, by decide⟩ ⟨44965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141171) = [(44963, 2), (44964, 2), (44965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum346 (mem224 Elkies28.K28Q068.datum346 hm0) ⟨44963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum347 (mem224 Elkies28.K28Q068.datum347 hm1) ⟨44964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum348 (mem224 Elkies28.K28Q068.datum348 hm2) ⟨44965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141171

namespace Row141172
local instance : Fact (Nat.Prime 546151) := ⟨Elkies28.K28Q068.datum353.prime⟩
noncomputable def split : SplitData 546151 where
  t0 := Elkies28.K28Q068.datum353.translatedRoot
  t1 := Elkies28.K28Q068.datum354.translatedRoot
  t2 := Elkies28.K28Q068.datum355.translatedRoot
  exponent := Elkies28.K28Q068.datum353.exponent
  root0 := Elkies28.K28Q068.datum353.root
  root1 := Elkies28.K28Q068.datum354.root
  root2 := Elkies28.K28Q068.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44970, by decide⟩ ⟨44971, by decide⟩ ⟨44972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141172) = [(44970, 2), (44971, 2), (44972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum353 (mem224 Elkies28.K28Q068.datum353 hm0) ⟨44970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum354 (mem224 Elkies28.K28Q068.datum354 hm1) ⟨44971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum355 (mem224 Elkies28.K28Q068.datum355 hm2) ⟨44972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141172

namespace Row141173
local instance : Fact (Nat.Prime 546173) := ⟨Elkies28.K28Q068.datum356.prime⟩
noncomputable def split : SplitData 546173 where
  t0 := Elkies28.K28Q068.datum356.translatedRoot
  t1 := Elkies28.K28Q068.datum357.translatedRoot
  t2 := Elkies28.K28Q068.datum358.translatedRoot
  exponent := Elkies28.K28Q068.datum356.exponent
  root0 := Elkies28.K28Q068.datum356.root
  root1 := Elkies28.K28Q068.datum357.root
  root2 := Elkies28.K28Q068.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44973, by decide⟩ ⟨44974, by decide⟩ ⟨44975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141173) = [(44973, 2), (44974, 2), (44975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum356 (mem224 Elkies28.K28Q068.datum356 hm0) ⟨44973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum357 (mem224 Elkies28.K28Q068.datum357 hm1) ⟨44974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum358 (mem224 Elkies28.K28Q068.datum358 hm2) ⟨44975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141173

namespace Row141174
local instance : Fact (Nat.Prime 546253) := ⟨Elkies28.K28Q068.datum363.prime⟩
noncomputable def split : SplitData 546253 where
  t0 := Elkies28.K28Q068.datum363.translatedRoot
  t1 := Elkies28.K28Q068.datum364.translatedRoot
  t2 := Elkies28.K28Q068.datum365.translatedRoot
  exponent := Elkies28.K28Q068.datum363.exponent
  root0 := Elkies28.K28Q068.datum363.root
  root1 := Elkies28.K28Q068.datum364.root
  root2 := Elkies28.K28Q068.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44980, by decide⟩ ⟨44981, by decide⟩ ⟨44982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141174) = [(44980, 2), (44981, 2), (44982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum363 (mem224 Elkies28.K28Q068.datum363 hm0) ⟨44980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum364 (mem224 Elkies28.K28Q068.datum364 hm1) ⟨44981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum365 (mem224 Elkies28.K28Q068.datum365 hm2) ⟨44982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141174

namespace Row141175
local instance : Fact (Nat.Prime 546317) := ⟨Elkies28.K28Q068.datum369.prime⟩
noncomputable def split : SplitData 546317 where
  t0 := Elkies28.K28Q068.datum369.translatedRoot
  t1 := Elkies28.K28Q068.datum370.translatedRoot
  t2 := Elkies28.K28Q068.datum371.translatedRoot
  exponent := Elkies28.K28Q068.datum369.exponent
  root0 := Elkies28.K28Q068.datum369.root
  root1 := Elkies28.K28Q068.datum370.root
  root2 := Elkies28.K28Q068.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44986, by decide⟩ ⟨44987, by decide⟩ ⟨44988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141175) = [(44986, 2), (44987, 2), (44988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum369 (mem224 Elkies28.K28Q068.datum369 hm0) ⟨44986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum370 (mem224 Elkies28.K28Q068.datum370 hm1) ⟨44987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum371 (mem224 Elkies28.K28Q068.datum371 hm2) ⟨44988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141175

namespace Row141176
local instance : Fact (Nat.Prime 546373) := ⟨Elkies28.K28Q068.datum377.prime⟩
noncomputable def split : SplitData 546373 where
  t0 := Elkies28.K28Q068.datum377.translatedRoot
  t1 := Elkies28.K28Q068.datum378.translatedRoot
  t2 := Elkies28.K28Q068.datum379.translatedRoot
  exponent := Elkies28.K28Q068.datum377.exponent
  root0 := Elkies28.K28Q068.datum377.root
  root1 := Elkies28.K28Q068.datum378.root
  root2 := Elkies28.K28Q068.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44994, by decide⟩ ⟨44995, by decide⟩ ⟨44996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141176) = [(44994, 2), (44995, 2), (44996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum377 (mem224 Elkies28.K28Q068.datum377 hm0) ⟨44994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum378 (mem224 Elkies28.K28Q068.datum378 hm1) ⟨44995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum379 (mem224 Elkies28.K28Q068.datum379 hm2) ⟨44996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141176

namespace Row141177
local instance : Fact (Nat.Prime 546691) := ⟨Elkies28.K28Q068.datum390.prime⟩
noncomputable def split : SplitData 546691 where
  t0 := Elkies28.K28Q068.datum390.translatedRoot
  t1 := Elkies28.K28Q068.datum391.translatedRoot
  t2 := Elkies28.K28Q068.datum392.translatedRoot
  exponent := Elkies28.K28Q068.datum390.exponent
  root0 := Elkies28.K28Q068.datum390.root
  root1 := Elkies28.K28Q068.datum391.root
  root2 := Elkies28.K28Q068.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45007, by decide⟩ ⟨45008, by decide⟩ ⟨45009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141177) = [(45007, 2), (45008, 2), (45009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum390 (mem225 Elkies28.K28Q068.datum390 hm0) ⟨45007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum391 (mem225 Elkies28.K28Q068.datum391 hm1) ⟨45008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum392 (mem225 Elkies28.K28Q068.datum392 hm2) ⟨45009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141177

namespace Row141178
local instance : Fact (Nat.Prime 547007) := ⟨Elkies28.K28Q069.datum001.prime⟩
noncomputable def split : SplitData 547007 where
  t0 := Elkies28.K28Q069.datum001.translatedRoot
  t1 := Elkies28.K28Q069.datum002.translatedRoot
  t2 := Elkies28.K28Q069.datum003.translatedRoot
  exponent := Elkies28.K28Q069.datum001.exponent
  root0 := Elkies28.K28Q069.datum001.root
  root1 := Elkies28.K28Q069.datum002.root
  root2 := Elkies28.K28Q069.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45018, by decide⟩ ⟨45019, by decide⟩ ⟨45020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141178) = [(45018, 2), (45019, 2), (45020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum001 (mem225 Elkies28.K28Q069.datum001 hm0) ⟨45018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum002 (mem225 Elkies28.K28Q069.datum002 hm1) ⟨45019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum003 (mem225 Elkies28.K28Q069.datum003 hm2) ⟨45020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141178

namespace Row141179
local instance : Fact (Nat.Prime 547061) := ⟨Elkies28.K28Q069.datum005.prime⟩
noncomputable def split : SplitData 547061 where
  t0 := Elkies28.K28Q069.datum005.translatedRoot
  t1 := Elkies28.K28Q069.datum006.translatedRoot
  t2 := Elkies28.K28Q069.datum007.translatedRoot
  exponent := Elkies28.K28Q069.datum005.exponent
  root0 := Elkies28.K28Q069.datum005.root
  root1 := Elkies28.K28Q069.datum006.root
  root2 := Elkies28.K28Q069.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45022, by decide⟩ ⟨45023, by decide⟩ ⟨45024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141179) = [(45022, 2), (45023, 2), (45024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum005 (mem225 Elkies28.K28Q069.datum005 hm0) ⟨45022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum006 (mem225 Elkies28.K28Q069.datum006 hm1) ⟨45023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum007 (mem225 Elkies28.K28Q069.datum007 hm2) ⟨45024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141179

namespace Row141180
local instance : Fact (Nat.Prime 547291) := ⟨Elkies28.K28Q069.datum018.prime⟩
noncomputable def split : SplitData 547291 where
  t0 := Elkies28.K28Q069.datum018.translatedRoot
  t1 := Elkies28.K28Q069.datum019.translatedRoot
  t2 := Elkies28.K28Q069.datum020.translatedRoot
  exponent := Elkies28.K28Q069.datum018.exponent
  root0 := Elkies28.K28Q069.datum018.root
  root1 := Elkies28.K28Q069.datum019.root
  root2 := Elkies28.K28Q069.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45035, by decide⟩ ⟨45036, by decide⟩ ⟨45037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141180) = [(45035, 2), (45036, 2), (45037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum018 (mem225 Elkies28.K28Q069.datum018 hm0) ⟨45035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum019 (mem225 Elkies28.K28Q069.datum019 hm1) ⟨45036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum020 (mem225 Elkies28.K28Q069.datum020 hm2) ⟨45037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141180

namespace Row141181
local instance : Fact (Nat.Prime 547301) := ⟨Elkies28.K28Q069.datum021.prime⟩
noncomputable def split : SplitData 547301 where
  t0 := Elkies28.K28Q069.datum021.translatedRoot
  t1 := Elkies28.K28Q069.datum022.translatedRoot
  t2 := Elkies28.K28Q069.datum023.translatedRoot
  exponent := Elkies28.K28Q069.datum021.exponent
  root0 := Elkies28.K28Q069.datum021.root
  root1 := Elkies28.K28Q069.datum022.root
  root2 := Elkies28.K28Q069.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45038, by decide⟩ ⟨45039, by decide⟩ ⟨45040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141181) = [(45038, 2), (45039, 2), (45040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum021 (mem225 Elkies28.K28Q069.datum021 hm0) ⟨45038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum022 (mem225 Elkies28.K28Q069.datum022 hm1) ⟨45039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum023 (mem225 Elkies28.K28Q069.datum023 hm2) ⟨45040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141181

namespace Row141182
local instance : Fact (Nat.Prime 547373) := ⟨Elkies28.K28Q069.datum024.prime⟩
noncomputable def split : SplitData 547373 where
  t0 := Elkies28.K28Q069.datum024.translatedRoot
  t1 := Elkies28.K28Q069.datum025.translatedRoot
  t2 := Elkies28.K28Q069.datum026.translatedRoot
  exponent := Elkies28.K28Q069.datum024.exponent
  root0 := Elkies28.K28Q069.datum024.root
  root1 := Elkies28.K28Q069.datum025.root
  root2 := Elkies28.K28Q069.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45041, by decide⟩ ⟨45042, by decide⟩ ⟨45043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141182) = [(45041, 2), (45042, 2), (45043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum024 (mem225 Elkies28.K28Q069.datum024 hm0) ⟨45041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum025 (mem225 Elkies28.K28Q069.datum025 hm1) ⟨45042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum026 (mem225 Elkies28.K28Q069.datum026 hm2) ⟨45043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141182

namespace Row141183
local instance : Fact (Nat.Prime 547643) := ⟨Elkies28.K28Q069.datum041.prime⟩
noncomputable def split : SplitData 547643 where
  t0 := Elkies28.K28Q069.datum041.translatedRoot
  t1 := Elkies28.K28Q069.datum042.translatedRoot
  t2 := Elkies28.K28Q069.datum043.translatedRoot
  exponent := Elkies28.K28Q069.datum041.exponent
  root0 := Elkies28.K28Q069.datum041.root
  root1 := Elkies28.K28Q069.datum042.root
  root2 := Elkies28.K28Q069.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45058, by decide⟩ ⟨45059, by decide⟩ ⟨45060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141183) = [(45058, 2), (45059, 2), (45060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum041 (mem225 Elkies28.K28Q069.datum041 hm0) ⟨45058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum042 (mem225 Elkies28.K28Q069.datum042 hm1) ⟨45059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum043 (mem225 Elkies28.K28Q069.datum043 hm2) ⟨45060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141183

namespace Row141184
local instance : Fact (Nat.Prime 547661) := ⟨Elkies28.K28Q069.datum044.prime⟩
noncomputable def split : SplitData 547661 where
  t0 := Elkies28.K28Q069.datum044.translatedRoot
  t1 := Elkies28.K28Q069.datum045.translatedRoot
  t2 := Elkies28.K28Q069.datum046.translatedRoot
  exponent := Elkies28.K28Q069.datum044.exponent
  root0 := Elkies28.K28Q069.datum044.root
  root1 := Elkies28.K28Q069.datum045.root
  root2 := Elkies28.K28Q069.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45061, by decide⟩ ⟨45062, by decide⟩ ⟨45063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141184) = [(45061, 2), (45062, 2), (45063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum044 (mem225 Elkies28.K28Q069.datum044 hm0) ⟨45061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum045 (mem225 Elkies28.K28Q069.datum045 hm1) ⟨45062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum046 (mem225 Elkies28.K28Q069.datum046 hm2) ⟨45063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141184

namespace Row141185
local instance : Fact (Nat.Prime 547681) := ⟨Elkies28.K28Q069.datum048.prime⟩
noncomputable def split : SplitData 547681 where
  t0 := Elkies28.K28Q069.datum048.translatedRoot
  t1 := Elkies28.K28Q069.datum049.translatedRoot
  t2 := Elkies28.K28Q069.datum050.translatedRoot
  exponent := Elkies28.K28Q069.datum048.exponent
  root0 := Elkies28.K28Q069.datum048.root
  root1 := Elkies28.K28Q069.datum049.root
  root2 := Elkies28.K28Q069.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45065, by decide⟩ ⟨45066, by decide⟩ ⟨45067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141185) = [(45065, 2), (45066, 2), (45067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum048 (mem225 Elkies28.K28Q069.datum048 hm0) ⟨45065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum049 (mem225 Elkies28.K28Q069.datum049 hm1) ⟨45066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum050 (mem225 Elkies28.K28Q069.datum050 hm2) ⟨45067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141185

namespace Row141186
local instance : Fact (Nat.Prime 547747) := ⟨Elkies28.K28Q069.datum053.prime⟩
noncomputable def split : SplitData 547747 where
  t0 := Elkies28.K28Q069.datum053.translatedRoot
  t1 := Elkies28.K28Q069.datum054.translatedRoot
  t2 := Elkies28.K28Q069.datum055.translatedRoot
  exponent := Elkies28.K28Q069.datum053.exponent
  root0 := Elkies28.K28Q069.datum053.root
  root1 := Elkies28.K28Q069.datum054.root
  root2 := Elkies28.K28Q069.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45070, by decide⟩ ⟨45071, by decide⟩ ⟨45072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141186) = [(45070, 2), (45071, 2), (45072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum053 (mem225 Elkies28.K28Q069.datum053 hm0) ⟨45070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum054 (mem225 Elkies28.K28Q069.datum054 hm1) ⟨45071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum055 (mem225 Elkies28.K28Q069.datum055 hm2) ⟨45072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141186

namespace Row141187
local instance : Fact (Nat.Prime 547753) := ⟨Elkies28.K28Q069.datum056.prime⟩
noncomputable def split : SplitData 547753 where
  t0 := Elkies28.K28Q069.datum056.translatedRoot
  t1 := Elkies28.K28Q069.datum057.translatedRoot
  t2 := Elkies28.K28Q069.datum058.translatedRoot
  exponent := Elkies28.K28Q069.datum056.exponent
  root0 := Elkies28.K28Q069.datum056.root
  root1 := Elkies28.K28Q069.datum057.root
  root2 := Elkies28.K28Q069.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45073, by decide⟩ ⟨45074, by decide⟩ ⟨45075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141187) = [(45073, 2), (45074, 2), (45075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum056 (mem225 Elkies28.K28Q069.datum056 hm0) ⟨45073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum057 (mem225 Elkies28.K28Q069.datum057 hm1) ⟨45074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum058 (mem225 Elkies28.K28Q069.datum058 hm2) ⟨45075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141187

namespace Row141188
local instance : Fact (Nat.Prime 547769) := ⟨Elkies28.K28Q069.datum060.prime⟩
noncomputable def split : SplitData 547769 where
  t0 := Elkies28.K28Q069.datum060.translatedRoot
  t1 := Elkies28.K28Q069.datum061.translatedRoot
  t2 := Elkies28.K28Q069.datum062.translatedRoot
  exponent := Elkies28.K28Q069.datum060.exponent
  root0 := Elkies28.K28Q069.datum060.root
  root1 := Elkies28.K28Q069.datum061.root
  root2 := Elkies28.K28Q069.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45077, by decide⟩ ⟨45078, by decide⟩ ⟨45079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141188) = [(45077, 2), (45078, 2), (45079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum060 (mem225 Elkies28.K28Q069.datum060 hm0) ⟨45077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum061 (mem225 Elkies28.K28Q069.datum061 hm1) ⟨45078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum062 (mem225 Elkies28.K28Q069.datum062 hm2) ⟨45079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141188

namespace Row141189
local instance : Fact (Nat.Prime 547951) := ⟨Elkies28.K28Q069.datum069.prime⟩
noncomputable def split : SplitData 547951 where
  t0 := Elkies28.K28Q069.datum069.translatedRoot
  t1 := Elkies28.K28Q069.datum070.translatedRoot
  t2 := Elkies28.K28Q069.datum071.translatedRoot
  exponent := Elkies28.K28Q069.datum069.exponent
  root0 := Elkies28.K28Q069.datum069.root
  root1 := Elkies28.K28Q069.datum070.root
  root2 := Elkies28.K28Q069.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45086, by decide⟩ ⟨45087, by decide⟩ ⟨45088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141189) = [(45086, 2), (45087, 2), (45088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum069 (mem225 Elkies28.K28Q069.datum069 hm0) ⟨45086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum070 (mem225 Elkies28.K28Q069.datum070 hm1) ⟨45087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum071 (mem225 Elkies28.K28Q069.datum071 hm2) ⟨45088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141189

namespace Row141190
local instance : Fact (Nat.Prime 548059) := ⟨Elkies28.K28Q069.datum074.prime⟩
noncomputable def split : SplitData 548059 where
  t0 := Elkies28.K28Q069.datum074.translatedRoot
  t1 := Elkies28.K28Q069.datum075.translatedRoot
  t2 := Elkies28.K28Q069.datum076.translatedRoot
  exponent := Elkies28.K28Q069.datum074.exponent
  root0 := Elkies28.K28Q069.datum074.root
  root1 := Elkies28.K28Q069.datum075.root
  root2 := Elkies28.K28Q069.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45091, by decide⟩ ⟨45092, by decide⟩ ⟨45093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141190) = [(45091, 2), (45092, 2), (45093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum074 (mem225 Elkies28.K28Q069.datum074 hm0) ⟨45091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum075 (mem225 Elkies28.K28Q069.datum075 hm1) ⟨45092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum076 (mem225 Elkies28.K28Q069.datum076 hm2) ⟨45093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141190

namespace Row141191
local instance : Fact (Nat.Prime 548243) := ⟨Elkies28.K28Q069.datum084.prime⟩
noncomputable def split : SplitData 548243 where
  t0 := Elkies28.K28Q069.datum084.translatedRoot
  t1 := Elkies28.K28Q069.datum085.translatedRoot
  t2 := Elkies28.K28Q069.datum086.translatedRoot
  exponent := Elkies28.K28Q069.datum084.exponent
  root0 := Elkies28.K28Q069.datum084.root
  root1 := Elkies28.K28Q069.datum085.root
  root2 := Elkies28.K28Q069.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45101, by decide⟩ ⟨45102, by decide⟩ ⟨45103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141191) = [(45101, 2), (45102, 2), (45103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum084 (mem225 Elkies28.K28Q069.datum084 hm0) ⟨45101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum085 (mem225 Elkies28.K28Q069.datum085 hm1) ⟨45102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum086 (mem225 Elkies28.K28Q069.datum086 hm2) ⟨45103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141191

namespace Row141192
local instance : Fact (Nat.Prime 548453) := ⟨Elkies28.K28Q069.datum095.prime⟩
noncomputable def split : SplitData 548453 where
  t0 := Elkies28.K28Q069.datum095.translatedRoot
  t1 := Elkies28.K28Q069.datum096.translatedRoot
  t2 := Elkies28.K28Q069.datum097.translatedRoot
  exponent := Elkies28.K28Q069.datum095.exponent
  root0 := Elkies28.K28Q069.datum095.root
  root1 := Elkies28.K28Q069.datum096.root
  root2 := Elkies28.K28Q069.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45112, by decide⟩ ⟨45113, by decide⟩ ⟨45114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141192) = [(45112, 2), (45113, 2), (45114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum095 (mem225 Elkies28.K28Q069.datum095 hm0) ⟨45112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum096 (mem225 Elkies28.K28Q069.datum096 hm1) ⟨45113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum097 (mem225 Elkies28.K28Q069.datum097 hm2) ⟨45114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141192

namespace Row141193
local instance : Fact (Nat.Prime 548671) := ⟨Elkies28.K28Q069.datum108.prime⟩
noncomputable def split : SplitData 548671 where
  t0 := Elkies28.K28Q069.datum108.translatedRoot
  t1 := Elkies28.K28Q069.datum109.translatedRoot
  t2 := Elkies28.K28Q069.datum110.translatedRoot
  exponent := Elkies28.K28Q069.datum108.exponent
  root0 := Elkies28.K28Q069.datum108.root
  root1 := Elkies28.K28Q069.datum109.root
  root2 := Elkies28.K28Q069.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45125, by decide⟩ ⟨45126, by decide⟩ ⟨45127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141193) = [(45125, 2), (45126, 2), (45127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum108 (mem225 Elkies28.K28Q069.datum108 hm0) ⟨45125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum109 (mem225 Elkies28.K28Q069.datum109 hm1) ⟨45126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum110 (mem225 Elkies28.K28Q069.datum110 hm2) ⟨45127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141193

namespace Row141194
local instance : Fact (Nat.Prime 548761) := ⟨Elkies28.K28Q069.datum112.prime⟩
noncomputable def split : SplitData 548761 where
  t0 := Elkies28.K28Q069.datum112.translatedRoot
  t1 := Elkies28.K28Q069.datum113.translatedRoot
  t2 := Elkies28.K28Q069.datum114.translatedRoot
  exponent := Elkies28.K28Q069.datum112.exponent
  root0 := Elkies28.K28Q069.datum112.root
  root1 := Elkies28.K28Q069.datum113.root
  root2 := Elkies28.K28Q069.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45129, by decide⟩ ⟨45130, by decide⟩ ⟨45131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141194) = [(45129, 2), (45130, 2), (45131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum112 (mem225 Elkies28.K28Q069.datum112 hm0) ⟨45129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum113 (mem225 Elkies28.K28Q069.datum113 hm1) ⟨45130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum114 (mem225 Elkies28.K28Q069.datum114 hm2) ⟨45131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141194

namespace Row141195
local instance : Fact (Nat.Prime 548791) := ⟨Elkies28.K28Q069.datum116.prime⟩
noncomputable def split : SplitData 548791 where
  t0 := Elkies28.K28Q069.datum116.translatedRoot
  t1 := Elkies28.K28Q069.datum117.translatedRoot
  t2 := Elkies28.K28Q069.datum118.translatedRoot
  exponent := Elkies28.K28Q069.datum116.exponent
  root0 := Elkies28.K28Q069.datum116.root
  root1 := Elkies28.K28Q069.datum117.root
  root2 := Elkies28.K28Q069.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45133, by decide⟩ ⟨45134, by decide⟩ ⟨45135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141195) = [(45133, 2), (45134, 2), (45135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum116 (mem225 Elkies28.K28Q069.datum116 hm0) ⟨45133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum117 (mem225 Elkies28.K28Q069.datum117 hm1) ⟨45134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum118 (mem225 Elkies28.K28Q069.datum118 hm2) ⟨45135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141195

namespace Row141196
local instance : Fact (Nat.Prime 548827) := ⟨Elkies28.K28Q069.datum119.prime⟩
noncomputable def split : SplitData 548827 where
  t0 := Elkies28.K28Q069.datum119.translatedRoot
  t1 := Elkies28.K28Q069.datum120.translatedRoot
  t2 := Elkies28.K28Q069.datum121.translatedRoot
  exponent := Elkies28.K28Q069.datum119.exponent
  root0 := Elkies28.K28Q069.datum119.root
  root1 := Elkies28.K28Q069.datum120.root
  root2 := Elkies28.K28Q069.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45136, by decide⟩ ⟨45137, by decide⟩ ⟨45138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141196) = [(45136, 2), (45137, 2), (45138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum119 (mem225 Elkies28.K28Q069.datum119 hm0) ⟨45136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum120 (mem225 Elkies28.K28Q069.datum120 hm1) ⟨45137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum121 (mem225 Elkies28.K28Q069.datum121 hm2) ⟨45138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141196

namespace Row141197
local instance : Fact (Nat.Prime 549011) := ⟨Elkies28.K28Q069.datum131.prime⟩
noncomputable def split : SplitData 549011 where
  t0 := Elkies28.K28Q069.datum131.translatedRoot
  t1 := Elkies28.K28Q069.datum132.translatedRoot
  t2 := Elkies28.K28Q069.datum133.translatedRoot
  exponent := Elkies28.K28Q069.datum131.exponent
  root0 := Elkies28.K28Q069.datum131.root
  root1 := Elkies28.K28Q069.datum132.root
  root2 := Elkies28.K28Q069.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45148, by decide⟩ ⟨45149, by decide⟩ ⟨45150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141197) = [(45148, 2), (45149, 2), (45150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum131 (mem225 Elkies28.K28Q069.datum131 hm0) ⟨45148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum132 (mem225 Elkies28.K28Q069.datum132 hm1) ⟨45149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum133 (mem225 Elkies28.K28Q069.datum133 hm2) ⟨45150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141197

namespace Row141198
local instance : Fact (Nat.Prime 549149) := ⟨Elkies28.K28Q069.datum141.prime⟩
noncomputable def split : SplitData 549149 where
  t0 := Elkies28.K28Q069.datum141.translatedRoot
  t1 := Elkies28.K28Q069.datum142.translatedRoot
  t2 := Elkies28.K28Q069.datum143.translatedRoot
  exponent := Elkies28.K28Q069.datum141.exponent
  root0 := Elkies28.K28Q069.datum141.root
  root1 := Elkies28.K28Q069.datum142.root
  root2 := Elkies28.K28Q069.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45158, by decide⟩ ⟨45159, by decide⟩ ⟨45160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141198) = [(45158, 2), (45159, 2), (45160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum141 (mem225 Elkies28.K28Q069.datum141 hm0) ⟨45158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum142 (mem225 Elkies28.K28Q069.datum142 hm1) ⟨45159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum143 (mem225 Elkies28.K28Q069.datum143 hm2) ⟨45160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141198

namespace Row141199
local instance : Fact (Nat.Prime 549281) := ⟨Elkies28.K28Q069.datum152.prime⟩
noncomputable def split : SplitData 549281 where
  t0 := Elkies28.K28Q069.datum152.translatedRoot
  t1 := Elkies28.K28Q069.datum153.translatedRoot
  t2 := Elkies28.K28Q069.datum154.translatedRoot
  exponent := Elkies28.K28Q069.datum152.exponent
  root0 := Elkies28.K28Q069.datum152.root
  root1 := Elkies28.K28Q069.datum153.root
  root2 := Elkies28.K28Q069.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45169, by decide⟩ ⟨45170, by decide⟩ ⟨45171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141199) = [(45169, 2), (45170, 2), (45171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum152 (mem225 Elkies28.K28Q069.datum152 hm0) ⟨45169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum153 (mem225 Elkies28.K28Q069.datum153 hm1) ⟨45170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum154 (mem225 Elkies28.K28Q069.datum154 hm2) ⟨45171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141199

namespace Row141200
local instance : Fact (Nat.Prime 549331) := ⟨Elkies28.K28Q069.datum158.prime⟩
noncomputable def split : SplitData 549331 where
  t0 := Elkies28.K28Q069.datum158.translatedRoot
  t1 := Elkies28.K28Q069.datum159.translatedRoot
  t2 := Elkies28.K28Q069.datum160.translatedRoot
  exponent := Elkies28.K28Q069.datum158.exponent
  root0 := Elkies28.K28Q069.datum158.root
  root1 := Elkies28.K28Q069.datum159.root
  root2 := Elkies28.K28Q069.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45175, by decide⟩ ⟨45176, by decide⟩ ⟨45177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141200) = [(45175, 2), (45176, 2), (45177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum158 (mem225 Elkies28.K28Q069.datum158 hm0) ⟨45175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum159 (mem225 Elkies28.K28Q069.datum159 hm1) ⟨45176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum160 (mem225 Elkies28.K28Q069.datum160 hm2) ⟨45177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141200

namespace Row141201
local instance : Fact (Nat.Prime 549649) := ⟨Elkies28.K28Q069.datum177.prime⟩
noncomputable def split : SplitData 549649 where
  t0 := Elkies28.K28Q069.datum177.translatedRoot
  t1 := Elkies28.K28Q069.datum178.translatedRoot
  t2 := Elkies28.K28Q069.datum179.translatedRoot
  exponent := Elkies28.K28Q069.datum177.exponent
  root0 := Elkies28.K28Q069.datum177.root
  root1 := Elkies28.K28Q069.datum178.root
  root2 := Elkies28.K28Q069.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45194, by decide⟩ ⟨45195, by decide⟩ ⟨45196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141201) = [(45194, 2), (45195, 2), (45196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum177 (mem225 Elkies28.K28Q069.datum177 hm0) ⟨45194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum178 (mem225 Elkies28.K28Q069.datum178 hm1) ⟨45195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum179 (mem225 Elkies28.K28Q069.datum179 hm2) ⟨45196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141201

namespace Row141202
local instance : Fact (Nat.Prime 549691) := ⟨Elkies28.K28Q069.datum182.prime⟩
noncomputable def split : SplitData 549691 where
  t0 := Elkies28.K28Q069.datum182.translatedRoot
  t1 := Elkies28.K28Q069.datum183.translatedRoot
  t2 := Elkies28.K28Q069.datum184.translatedRoot
  exponent := Elkies28.K28Q069.datum182.exponent
  root0 := Elkies28.K28Q069.datum182.root
  root1 := Elkies28.K28Q069.datum183.root
  root2 := Elkies28.K28Q069.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45199, by decide⟩ ⟨45200, by decide⟩ ⟨45201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141202) = [(45199, 2), (45200, 2), (45201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ Elkies28.K28C225.rawData := by simp [Elkies28.K28C225.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum182 (mem225 Elkies28.K28Q069.datum182 hm0) ⟨45199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum183 (mem226 Elkies28.K28Q069.datum183 hm1) ⟨45200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum184 (mem226 Elkies28.K28Q069.datum184 hm2) ⟨45201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141202

namespace Row141203
local instance : Fact (Nat.Prime 549733) := ⟨Elkies28.K28Q069.datum188.prime⟩
noncomputable def split : SplitData 549733 where
  t0 := Elkies28.K28Q069.datum188.translatedRoot
  t1 := Elkies28.K28Q069.datum189.translatedRoot
  t2 := Elkies28.K28Q069.datum190.translatedRoot
  exponent := Elkies28.K28Q069.datum188.exponent
  root0 := Elkies28.K28Q069.datum188.root
  root1 := Elkies28.K28Q069.datum189.root
  root2 := Elkies28.K28Q069.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45205, by decide⟩ ⟨45206, by decide⟩ ⟨45207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141203) = [(45205, 2), (45206, 2), (45207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum188 (mem226 Elkies28.K28Q069.datum188 hm0) ⟨45205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum189 (mem226 Elkies28.K28Q069.datum189 hm1) ⟨45206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum190 (mem226 Elkies28.K28Q069.datum190 hm2) ⟨45207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141203

namespace Row141204
local instance : Fact (Nat.Prime 549751) := ⟨Elkies28.K28Q069.datum193.prime⟩
noncomputable def split : SplitData 549751 where
  t0 := Elkies28.K28Q069.datum193.translatedRoot
  t1 := Elkies28.K28Q069.datum194.translatedRoot
  t2 := Elkies28.K28Q069.datum195.translatedRoot
  exponent := Elkies28.K28Q069.datum193.exponent
  root0 := Elkies28.K28Q069.datum193.root
  root1 := Elkies28.K28Q069.datum194.root
  root2 := Elkies28.K28Q069.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45210, by decide⟩ ⟨45211, by decide⟩ ⟨45212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141204) = [(45210, 2), (45211, 2), (45212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum193 (mem226 Elkies28.K28Q069.datum193 hm0) ⟨45210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum194 (mem226 Elkies28.K28Q069.datum194 hm1) ⟨45211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum195 (mem226 Elkies28.K28Q069.datum195 hm2) ⟨45212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141204

namespace Row141205
local instance : Fact (Nat.Prime 549877) := ⟨Elkies28.K28Q069.datum200.prime⟩
noncomputable def split : SplitData 549877 where
  t0 := Elkies28.K28Q069.datum200.translatedRoot
  t1 := Elkies28.K28Q069.datum201.translatedRoot
  t2 := Elkies28.K28Q069.datum202.translatedRoot
  exponent := Elkies28.K28Q069.datum200.exponent
  root0 := Elkies28.K28Q069.datum200.root
  root1 := Elkies28.K28Q069.datum201.root
  root2 := Elkies28.K28Q069.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45217, by decide⟩ ⟨45218, by decide⟩ ⟨45219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141205) = [(45217, 2), (45218, 2), (45219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum200 (mem226 Elkies28.K28Q069.datum200 hm0) ⟨45217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum201 (mem226 Elkies28.K28Q069.datum201 hm1) ⟨45218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum202 (mem226 Elkies28.K28Q069.datum202 hm2) ⟨45219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141205

namespace Row141206
local instance : Fact (Nat.Prime 549979) := ⟨Elkies28.K28Q069.datum207.prime⟩
noncomputable def split : SplitData 549979 where
  t0 := Elkies28.K28Q069.datum207.translatedRoot
  t1 := Elkies28.K28Q069.datum208.translatedRoot
  t2 := Elkies28.K28Q069.datum209.translatedRoot
  exponent := Elkies28.K28Q069.datum207.exponent
  root0 := Elkies28.K28Q069.datum207.root
  root1 := Elkies28.K28Q069.datum208.root
  root2 := Elkies28.K28Q069.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45224, by decide⟩ ⟨45225, by decide⟩ ⟨45226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141206) = [(45224, 2), (45225, 2), (45226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum207 (mem226 Elkies28.K28Q069.datum207 hm0) ⟨45224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum208 (mem226 Elkies28.K28Q069.datum208 hm1) ⟨45225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum209 (mem226 Elkies28.K28Q069.datum209 hm2) ⟨45226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141206

namespace Row141207
local instance : Fact (Nat.Prime 550127) := ⟨Elkies28.K28Q069.datum215.prime⟩
noncomputable def split : SplitData 550127 where
  t0 := Elkies28.K28Q069.datum215.translatedRoot
  t1 := Elkies28.K28Q069.datum216.translatedRoot
  t2 := Elkies28.K28Q069.datum217.translatedRoot
  exponent := Elkies28.K28Q069.datum215.exponent
  root0 := Elkies28.K28Q069.datum215.root
  root1 := Elkies28.K28Q069.datum216.root
  root2 := Elkies28.K28Q069.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45232, by decide⟩ ⟨45233, by decide⟩ ⟨45234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141207) = [(45232, 2), (45233, 2), (45234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum215 (mem226 Elkies28.K28Q069.datum215 hm0) ⟨45232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum216 (mem226 Elkies28.K28Q069.datum216 hm1) ⟨45233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum217 (mem226 Elkies28.K28Q069.datum217 hm2) ⟨45234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141207

namespace Row141208
local instance : Fact (Nat.Prime 550139) := ⟨Elkies28.K28Q069.datum219.prime⟩
noncomputable def split : SplitData 550139 where
  t0 := Elkies28.K28Q069.datum219.translatedRoot
  t1 := Elkies28.K28Q069.datum220.translatedRoot
  t2 := Elkies28.K28Q069.datum221.translatedRoot
  exponent := Elkies28.K28Q069.datum219.exponent
  root0 := Elkies28.K28Q069.datum219.root
  root1 := Elkies28.K28Q069.datum220.root
  root2 := Elkies28.K28Q069.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45236, by decide⟩ ⟨45237, by decide⟩ ⟨45238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141208) = [(45236, 2), (45237, 2), (45238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum219 (mem226 Elkies28.K28Q069.datum219 hm0) ⟨45236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum220 (mem226 Elkies28.K28Q069.datum220 hm1) ⟨45237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum221 (mem226 Elkies28.K28Q069.datum221 hm2) ⟨45238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141208

namespace Row141209
local instance : Fact (Nat.Prime 550169) := ⟨Elkies28.K28Q069.datum222.prime⟩
noncomputable def split : SplitData 550169 where
  t0 := Elkies28.K28Q069.datum222.translatedRoot
  t1 := Elkies28.K28Q069.datum223.translatedRoot
  t2 := Elkies28.K28Q069.datum224.translatedRoot
  exponent := Elkies28.K28Q069.datum222.exponent
  root0 := Elkies28.K28Q069.datum222.root
  root1 := Elkies28.K28Q069.datum223.root
  root2 := Elkies28.K28Q069.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45239, by decide⟩ ⟨45240, by decide⟩ ⟨45241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141209) = [(45239, 2), (45240, 2), (45241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum222 (mem226 Elkies28.K28Q069.datum222 hm0) ⟨45239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum223 (mem226 Elkies28.K28Q069.datum223 hm1) ⟨45240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum224 (mem226 Elkies28.K28Q069.datum224 hm2) ⟨45241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141209

namespace Row141210
local instance : Fact (Nat.Prime 550241) := ⟨Elkies28.K28Q069.datum227.prime⟩
noncomputable def split : SplitData 550241 where
  t0 := Elkies28.K28Q069.datum227.translatedRoot
  t1 := Elkies28.K28Q069.datum228.translatedRoot
  t2 := Elkies28.K28Q069.datum229.translatedRoot
  exponent := Elkies28.K28Q069.datum227.exponent
  root0 := Elkies28.K28Q069.datum227.root
  root1 := Elkies28.K28Q069.datum228.root
  root2 := Elkies28.K28Q069.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45244, by decide⟩ ⟨45245, by decide⟩ ⟨45246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141210) = [(45244, 2), (45245, 2), (45246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum227 (mem226 Elkies28.K28Q069.datum227 hm0) ⟨45244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum228 (mem226 Elkies28.K28Q069.datum228 hm1) ⟨45245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum229 (mem226 Elkies28.K28Q069.datum229 hm2) ⟨45246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141210

namespace Row141211
local instance : Fact (Nat.Prime 550267) := ⟨Elkies28.K28Q069.datum230.prime⟩
noncomputable def split : SplitData 550267 where
  t0 := Elkies28.K28Q069.datum230.translatedRoot
  t1 := Elkies28.K28Q069.datum231.translatedRoot
  t2 := Elkies28.K28Q069.datum232.translatedRoot
  exponent := Elkies28.K28Q069.datum230.exponent
  root0 := Elkies28.K28Q069.datum230.root
  root1 := Elkies28.K28Q069.datum231.root
  root2 := Elkies28.K28Q069.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45247, by decide⟩ ⟨45248, by decide⟩ ⟨45249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141211) = [(45247, 2), (45248, 2), (45249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum230 (mem226 Elkies28.K28Q069.datum230 hm0) ⟨45247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum231 (mem226 Elkies28.K28Q069.datum231 hm1) ⟨45248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum232 (mem226 Elkies28.K28Q069.datum232 hm2) ⟨45249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141211

namespace Row141212
local instance : Fact (Nat.Prime 550289) := ⟨Elkies28.K28Q069.datum234.prime⟩
noncomputable def split : SplitData 550289 where
  t0 := Elkies28.K28Q069.datum234.translatedRoot
  t1 := Elkies28.K28Q069.datum235.translatedRoot
  t2 := Elkies28.K28Q069.datum236.translatedRoot
  exponent := Elkies28.K28Q069.datum234.exponent
  root0 := Elkies28.K28Q069.datum234.root
  root1 := Elkies28.K28Q069.datum235.root
  root2 := Elkies28.K28Q069.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45251, by decide⟩ ⟨45252, by decide⟩ ⟨45253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141212) = [(45251, 2), (45252, 2), (45253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum234 (mem226 Elkies28.K28Q069.datum234 hm0) ⟨45251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum235 (mem226 Elkies28.K28Q069.datum235 hm1) ⟨45252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum236 (mem226 Elkies28.K28Q069.datum236 hm2) ⟨45253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141212

namespace Row141213
local instance : Fact (Nat.Prime 550369) := ⟨Elkies28.K28Q069.datum239.prime⟩
noncomputable def split : SplitData 550369 where
  t0 := Elkies28.K28Q069.datum239.translatedRoot
  t1 := Elkies28.K28Q069.datum240.translatedRoot
  t2 := Elkies28.K28Q069.datum241.translatedRoot
  exponent := Elkies28.K28Q069.datum239.exponent
  root0 := Elkies28.K28Q069.datum239.root
  root1 := Elkies28.K28Q069.datum240.root
  root2 := Elkies28.K28Q069.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45256, by decide⟩ ⟨45257, by decide⟩ ⟨45258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141213) = [(45256, 2), (45257, 2), (45258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum239 (mem226 Elkies28.K28Q069.datum239 hm0) ⟨45256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum240 (mem226 Elkies28.K28Q069.datum240 hm1) ⟨45257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum241 (mem226 Elkies28.K28Q069.datum241 hm2) ⟨45258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141213

namespace Row141214
local instance : Fact (Nat.Prime 550471) := ⟨Elkies28.K28Q069.datum246.prime⟩
noncomputable def split : SplitData 550471 where
  t0 := Elkies28.K28Q069.datum246.translatedRoot
  t1 := Elkies28.K28Q069.datum247.translatedRoot
  t2 := Elkies28.K28Q069.datum248.translatedRoot
  exponent := Elkies28.K28Q069.datum246.exponent
  root0 := Elkies28.K28Q069.datum246.root
  root1 := Elkies28.K28Q069.datum247.root
  root2 := Elkies28.K28Q069.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45263, by decide⟩ ⟨45264, by decide⟩ ⟨45265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141214) = [(45263, 2), (45264, 2), (45265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum246 (mem226 Elkies28.K28Q069.datum246 hm0) ⟨45263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum247 (mem226 Elkies28.K28Q069.datum247 hm1) ⟨45264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum248 (mem226 Elkies28.K28Q069.datum248 hm2) ⟨45265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141214

namespace Row141215
local instance : Fact (Nat.Prime 550553) := ⟨Elkies28.K28Q069.datum250.prime⟩
noncomputable def split : SplitData 550553 where
  t0 := Elkies28.K28Q069.datum250.translatedRoot
  t1 := Elkies28.K28Q069.datum251.translatedRoot
  t2 := Elkies28.K28Q069.datum252.translatedRoot
  exponent := Elkies28.K28Q069.datum250.exponent
  root0 := Elkies28.K28Q069.datum250.root
  root1 := Elkies28.K28Q069.datum251.root
  root2 := Elkies28.K28Q069.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45267, by decide⟩ ⟨45268, by decide⟩ ⟨45269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141215) = [(45267, 2), (45268, 2), (45269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum250 (mem226 Elkies28.K28Q069.datum250 hm0) ⟨45267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum251 (mem226 Elkies28.K28Q069.datum251 hm1) ⟨45268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum252 (mem226 Elkies28.K28Q069.datum252 hm2) ⟨45269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141215

namespace Row141216
local instance : Fact (Nat.Prime 550637) := ⟨Elkies28.K28Q069.datum255.prime⟩
noncomputable def split : SplitData 550637 where
  t0 := Elkies28.K28Q069.datum255.translatedRoot
  t1 := Elkies28.K28Q069.datum256.translatedRoot
  t2 := Elkies28.K28Q069.datum257.translatedRoot
  exponent := Elkies28.K28Q069.datum255.exponent
  root0 := Elkies28.K28Q069.datum255.root
  root1 := Elkies28.K28Q069.datum256.root
  root2 := Elkies28.K28Q069.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45272, by decide⟩ ⟨45273, by decide⟩ ⟨45274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141216) = [(45272, 2), (45273, 2), (45274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum255 (mem226 Elkies28.K28Q069.datum255 hm0) ⟨45272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum256 (mem226 Elkies28.K28Q069.datum256 hm1) ⟨45273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum257 (mem226 Elkies28.K28Q069.datum257 hm2) ⟨45274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141216

namespace Row141217
local instance : Fact (Nat.Prime 550657) := ⟨Elkies28.K28Q069.datum258.prime⟩
noncomputable def split : SplitData 550657 where
  t0 := Elkies28.K28Q069.datum258.translatedRoot
  t1 := Elkies28.K28Q069.datum259.translatedRoot
  t2 := Elkies28.K28Q069.datum260.translatedRoot
  exponent := Elkies28.K28Q069.datum258.exponent
  root0 := Elkies28.K28Q069.datum258.root
  root1 := Elkies28.K28Q069.datum259.root
  root2 := Elkies28.K28Q069.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45275, by decide⟩ ⟨45276, by decide⟩ ⟨45277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141217) = [(45275, 2), (45276, 2), (45277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum258 (mem226 Elkies28.K28Q069.datum258 hm0) ⟨45275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum259 (mem226 Elkies28.K28Q069.datum259 hm1) ⟨45276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum260 (mem226 Elkies28.K28Q069.datum260 hm2) ⟨45277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141217

namespace Row141218
local instance : Fact (Nat.Prime 550691) := ⟨Elkies28.K28Q069.datum264.prime⟩
noncomputable def split : SplitData 550691 where
  t0 := Elkies28.K28Q069.datum264.translatedRoot
  t1 := Elkies28.K28Q069.datum265.translatedRoot
  t2 := Elkies28.K28Q069.datum266.translatedRoot
  exponent := Elkies28.K28Q069.datum264.exponent
  root0 := Elkies28.K28Q069.datum264.root
  root1 := Elkies28.K28Q069.datum265.root
  root2 := Elkies28.K28Q069.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45281, by decide⟩ ⟨45282, by decide⟩ ⟨45283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141218) = [(45281, 2), (45282, 2), (45283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum264 (mem226 Elkies28.K28Q069.datum264 hm0) ⟨45281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum265 (mem226 Elkies28.K28Q069.datum265 hm1) ⟨45282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum266 (mem226 Elkies28.K28Q069.datum266 hm2) ⟨45283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141218

namespace Row141219
local instance : Fact (Nat.Prime 550757) := ⟨Elkies28.K28Q069.datum271.prime⟩
noncomputable def split : SplitData 550757 where
  t0 := Elkies28.K28Q069.datum271.translatedRoot
  t1 := Elkies28.K28Q069.datum272.translatedRoot
  t2 := Elkies28.K28Q069.datum273.translatedRoot
  exponent := Elkies28.K28Q069.datum271.exponent
  root0 := Elkies28.K28Q069.datum271.root
  root1 := Elkies28.K28Q069.datum272.root
  root2 := Elkies28.K28Q069.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45288, by decide⟩ ⟨45289, by decide⟩ ⟨45290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141219) = [(45288, 2), (45289, 2), (45290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum271 (mem226 Elkies28.K28Q069.datum271 hm0) ⟨45288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum272 (mem226 Elkies28.K28Q069.datum272 hm1) ⟨45289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum273 (mem226 Elkies28.K28Q069.datum273 hm2) ⟨45290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141219

namespace Row141220
local instance : Fact (Nat.Prime 550763) := ⟨Elkies28.K28Q069.datum274.prime⟩
noncomputable def split : SplitData 550763 where
  t0 := Elkies28.K28Q069.datum274.translatedRoot
  t1 := Elkies28.K28Q069.datum275.translatedRoot
  t2 := Elkies28.K28Q069.datum276.translatedRoot
  exponent := Elkies28.K28Q069.datum274.exponent
  root0 := Elkies28.K28Q069.datum274.root
  root1 := Elkies28.K28Q069.datum275.root
  root2 := Elkies28.K28Q069.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45291, by decide⟩ ⟨45292, by decide⟩ ⟨45293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141220) = [(45291, 2), (45292, 2), (45293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum274 (mem226 Elkies28.K28Q069.datum274 hm0) ⟨45291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum275 (mem226 Elkies28.K28Q069.datum275 hm1) ⟨45292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum276 (mem226 Elkies28.K28Q069.datum276 hm2) ⟨45293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141220

namespace Row141221
local instance : Fact (Nat.Prime 551003) := ⟨Elkies28.K28Q069.datum289.prime⟩
noncomputable def split : SplitData 551003 where
  t0 := Elkies28.K28Q069.datum289.translatedRoot
  t1 := Elkies28.K28Q069.datum290.translatedRoot
  t2 := Elkies28.K28Q069.datum291.translatedRoot
  exponent := Elkies28.K28Q069.datum289.exponent
  root0 := Elkies28.K28Q069.datum289.root
  root1 := Elkies28.K28Q069.datum290.root
  root2 := Elkies28.K28Q069.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45306, by decide⟩ ⟨45307, by decide⟩ ⟨45308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141221) = [(45306, 2), (45307, 2), (45308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum289 (mem226 Elkies28.K28Q069.datum289 hm0) ⟨45306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum290 (mem226 Elkies28.K28Q069.datum290 hm1) ⟨45307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum291 (mem226 Elkies28.K28Q069.datum291 hm2) ⟨45308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141221

namespace Row141222
local instance : Fact (Nat.Prime 551063) := ⟨Elkies28.K28Q069.datum294.prime⟩
noncomputable def split : SplitData 551063 where
  t0 := Elkies28.K28Q069.datum294.translatedRoot
  t1 := Elkies28.K28Q069.datum295.translatedRoot
  t2 := Elkies28.K28Q069.datum296.translatedRoot
  exponent := Elkies28.K28Q069.datum294.exponent
  root0 := Elkies28.K28Q069.datum294.root
  root1 := Elkies28.K28Q069.datum295.root
  root2 := Elkies28.K28Q069.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45311, by decide⟩ ⟨45312, by decide⟩ ⟨45313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141222) = [(45311, 2), (45312, 2), (45313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum294 (mem226 Elkies28.K28Q069.datum294 hm0) ⟨45311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum295 (mem226 Elkies28.K28Q069.datum295 hm1) ⟨45312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum296 (mem226 Elkies28.K28Q069.datum296 hm2) ⟨45313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141222

namespace Row141223
local instance : Fact (Nat.Prime 551197) := ⟨Elkies28.K28Q069.datum304.prime⟩
noncomputable def split : SplitData 551197 where
  t0 := Elkies28.K28Q069.datum304.translatedRoot
  t1 := Elkies28.K28Q069.datum305.translatedRoot
  t2 := Elkies28.K28Q069.datum306.translatedRoot
  exponent := Elkies28.K28Q069.datum304.exponent
  root0 := Elkies28.K28Q069.datum304.root
  root1 := Elkies28.K28Q069.datum305.root
  root2 := Elkies28.K28Q069.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45321, by decide⟩ ⟨45322, by decide⟩ ⟨45323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141223) = [(45321, 2), (45322, 2), (45323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum304 (mem226 Elkies28.K28Q069.datum304 hm0) ⟨45321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum305 (mem226 Elkies28.K28Q069.datum305 hm1) ⟨45322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum306 (mem226 Elkies28.K28Q069.datum306 hm2) ⟨45323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141223

namespace Row141224
local instance : Fact (Nat.Prime 551207) := ⟨Elkies28.K28Q069.datum307.prime⟩
noncomputable def split : SplitData 551207 where
  t0 := Elkies28.K28Q069.datum307.translatedRoot
  t1 := Elkies28.K28Q069.datum308.translatedRoot
  t2 := Elkies28.K28Q069.datum309.translatedRoot
  exponent := Elkies28.K28Q069.datum307.exponent
  root0 := Elkies28.K28Q069.datum307.root
  root1 := Elkies28.K28Q069.datum308.root
  root2 := Elkies28.K28Q069.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45324, by decide⟩ ⟨45325, by decide⟩ ⟨45326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141224) = [(45324, 2), (45325, 2), (45326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum307 (mem226 Elkies28.K28Q069.datum307 hm0) ⟨45324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum308 (mem226 Elkies28.K28Q069.datum308 hm1) ⟨45325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum309 (mem226 Elkies28.K28Q069.datum309 hm2) ⟨45326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141224

namespace Row141225
local instance : Fact (Nat.Prime 551461) := ⟨Elkies28.K28Q069.datum320.prime⟩
noncomputable def split : SplitData 551461 where
  t0 := Elkies28.K28Q069.datum320.translatedRoot
  t1 := Elkies28.K28Q069.datum321.translatedRoot
  t2 := Elkies28.K28Q069.datum322.translatedRoot
  exponent := Elkies28.K28Q069.datum320.exponent
  root0 := Elkies28.K28Q069.datum320.root
  root1 := Elkies28.K28Q069.datum321.root
  root2 := Elkies28.K28Q069.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45337, by decide⟩ ⟨45338, by decide⟩ ⟨45339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141225) = [(45337, 2), (45338, 2), (45339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum320 (mem226 Elkies28.K28Q069.datum320 hm0) ⟨45337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum321 (mem226 Elkies28.K28Q069.datum321 hm1) ⟨45338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum322 (mem226 Elkies28.K28Q069.datum322 hm2) ⟨45339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141225

namespace Row141226
local instance : Fact (Nat.Prime 551653) := ⟨Elkies28.K28Q069.datum330.prime⟩
noncomputable def split : SplitData 551653 where
  t0 := Elkies28.K28Q069.datum330.translatedRoot
  t1 := Elkies28.K28Q069.datum331.translatedRoot
  t2 := Elkies28.K28Q069.datum332.translatedRoot
  exponent := Elkies28.K28Q069.datum330.exponent
  root0 := Elkies28.K28Q069.datum330.root
  root1 := Elkies28.K28Q069.datum331.root
  root2 := Elkies28.K28Q069.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45347, by decide⟩ ⟨45348, by decide⟩ ⟨45349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141226) = [(45347, 2), (45348, 2), (45349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum330 (mem226 Elkies28.K28Q069.datum330 hm0) ⟨45347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum331 (mem226 Elkies28.K28Q069.datum331 hm1) ⟨45348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum332 (mem226 Elkies28.K28Q069.datum332 hm2) ⟨45349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141226

namespace Row141227
local instance : Fact (Nat.Prime 551659) := ⟨Elkies28.K28Q069.datum333.prime⟩
noncomputable def split : SplitData 551659 where
  t0 := Elkies28.K28Q069.datum333.translatedRoot
  t1 := Elkies28.K28Q069.datum334.translatedRoot
  t2 := Elkies28.K28Q069.datum335.translatedRoot
  exponent := Elkies28.K28Q069.datum333.exponent
  root0 := Elkies28.K28Q069.datum333.root
  root1 := Elkies28.K28Q069.datum334.root
  root2 := Elkies28.K28Q069.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45350, by decide⟩ ⟨45351, by decide⟩ ⟨45352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141227) = [(45350, 2), (45351, 2), (45352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum333 (mem226 Elkies28.K28Q069.datum333 hm0) ⟨45350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum334 (mem226 Elkies28.K28Q069.datum334 hm1) ⟨45351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum335 (mem226 Elkies28.K28Q069.datum335 hm2) ⟨45352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141227

namespace Row141228
local instance : Fact (Nat.Prime 551773) := ⟨Elkies28.K28Q069.datum347.prime⟩
noncomputable def split : SplitData 551773 where
  t0 := Elkies28.K28Q069.datum347.translatedRoot
  t1 := Elkies28.K28Q069.datum348.translatedRoot
  t2 := Elkies28.K28Q069.datum349.translatedRoot
  exponent := Elkies28.K28Q069.datum347.exponent
  root0 := Elkies28.K28Q069.datum347.root
  root1 := Elkies28.K28Q069.datum348.root
  root2 := Elkies28.K28Q069.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45364, by decide⟩ ⟨45365, by decide⟩ ⟨45366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141228) = [(45364, 2), (45365, 2), (45366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum347 (mem226 Elkies28.K28Q069.datum347 hm0) ⟨45364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum348 (mem226 Elkies28.K28Q069.datum348 hm1) ⟨45365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum349 (mem226 Elkies28.K28Q069.datum349 hm2) ⟨45366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141228

namespace Row141229
local instance : Fact (Nat.Prime 551909) := ⟨Elkies28.K28Q069.datum352.prime⟩
noncomputable def split : SplitData 551909 where
  t0 := Elkies28.K28Q069.datum352.translatedRoot
  t1 := Elkies28.K28Q069.datum353.translatedRoot
  t2 := Elkies28.K28Q069.datum354.translatedRoot
  exponent := Elkies28.K28Q069.datum352.exponent
  root0 := Elkies28.K28Q069.datum352.root
  root1 := Elkies28.K28Q069.datum353.root
  root2 := Elkies28.K28Q069.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45369, by decide⟩ ⟨45370, by decide⟩ ⟨45371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141229) = [(45369, 2), (45370, 2), (45371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum352 (mem226 Elkies28.K28Q069.datum352 hm0) ⟨45369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum353 (mem226 Elkies28.K28Q069.datum353 hm1) ⟨45370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum354 (mem226 Elkies28.K28Q069.datum354 hm2) ⟨45371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141229

namespace Row141230
local instance : Fact (Nat.Prime 552011) := ⟨Elkies28.K28Q069.datum358.prime⟩
noncomputable def split : SplitData 552011 where
  t0 := Elkies28.K28Q069.datum358.translatedRoot
  t1 := Elkies28.K28Q069.datum359.translatedRoot
  t2 := Elkies28.K28Q069.datum360.translatedRoot
  exponent := Elkies28.K28Q069.datum358.exponent
  root0 := Elkies28.K28Q069.datum358.root
  root1 := Elkies28.K28Q069.datum359.root
  root2 := Elkies28.K28Q069.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45375, by decide⟩ ⟨45376, by decide⟩ ⟨45377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141230) = [(45375, 2), (45376, 2), (45377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum358 (mem226 Elkies28.K28Q069.datum358 hm0) ⟨45375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum359 (mem226 Elkies28.K28Q069.datum359 hm1) ⟨45376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum360 (mem226 Elkies28.K28Q069.datum360 hm2) ⟨45377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141230

namespace Row141231
local instance : Fact (Nat.Prime 552053) := ⟨Elkies28.K28Q069.datum364.prime⟩
noncomputable def split : SplitData 552053 where
  t0 := Elkies28.K28Q069.datum364.translatedRoot
  t1 := Elkies28.K28Q069.datum365.translatedRoot
  t2 := Elkies28.K28Q069.datum366.translatedRoot
  exponent := Elkies28.K28Q069.datum364.exponent
  root0 := Elkies28.K28Q069.datum364.root
  root1 := Elkies28.K28Q069.datum365.root
  root2 := Elkies28.K28Q069.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45381, by decide⟩ ⟨45382, by decide⟩ ⟨45383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141231) = [(45381, 2), (45382, 2), (45383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum364 (mem226 Elkies28.K28Q069.datum364 hm0) ⟨45381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum365 (mem226 Elkies28.K28Q069.datum365 hm1) ⟨45382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum366 (mem226 Elkies28.K28Q069.datum366 hm2) ⟨45383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141231

namespace Row141232
local instance : Fact (Nat.Prime 552259) := ⟨Elkies28.K28Q069.datum375.prime⟩
noncomputable def split : SplitData 552259 where
  t0 := Elkies28.K28Q069.datum375.translatedRoot
  t1 := Elkies28.K28Q069.datum376.translatedRoot
  t2 := Elkies28.K28Q069.datum377.translatedRoot
  exponent := Elkies28.K28Q069.datum375.exponent
  root0 := Elkies28.K28Q069.datum375.root
  root1 := Elkies28.K28Q069.datum376.root
  root2 := Elkies28.K28Q069.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45392, by decide⟩ ⟨45393, by decide⟩ ⟨45394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141232) = [(45392, 2), (45393, 2), (45394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum375 (mem226 Elkies28.K28Q069.datum375 hm0) ⟨45392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum376 (mem226 Elkies28.K28Q069.datum376 hm1) ⟨45393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum377 (mem226 Elkies28.K28Q069.datum377 hm2) ⟨45394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141232

namespace Row141233
local instance : Fact (Nat.Prime 552271) := ⟨Elkies28.K28Q069.datum379.prime⟩
noncomputable def split : SplitData 552271 where
  t0 := Elkies28.K28Q069.datum379.translatedRoot
  t1 := Elkies28.K28Q069.datum380.translatedRoot
  t2 := Elkies28.K28Q069.datum381.translatedRoot
  exponent := Elkies28.K28Q069.datum379.exponent
  root0 := Elkies28.K28Q069.datum379.root
  root1 := Elkies28.K28Q069.datum380.root
  root2 := Elkies28.K28Q069.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45396, by decide⟩ ⟨45397, by decide⟩ ⟨45398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141233) = [(45396, 2), (45397, 2), (45398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ Elkies28.K28C226.rawData := by simp [Elkies28.K28C226.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum379 (mem226 Elkies28.K28Q069.datum379 hm0) ⟨45396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum380 (mem226 Elkies28.K28Q069.datum380 hm1) ⟨45397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum381 (mem226 Elkies28.K28Q069.datum381 hm2) ⟨45398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141233

namespace Row141234
local instance : Fact (Nat.Prime 552301) := ⟨Elkies28.K28Q069.datum383.prime⟩
noncomputable def split : SplitData 552301 where
  t0 := Elkies28.K28Q069.datum383.translatedRoot
  t1 := Elkies28.K28Q069.datum384.translatedRoot
  t2 := Elkies28.K28Q069.datum385.translatedRoot
  exponent := Elkies28.K28Q069.datum383.exponent
  root0 := Elkies28.K28Q069.datum383.root
  root1 := Elkies28.K28Q069.datum384.root
  root2 := Elkies28.K28Q069.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45400, by decide⟩ ⟨45401, by decide⟩ ⟨45402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141234) = [(45400, 2), (45401, 2), (45402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum383 (mem227 Elkies28.K28Q069.datum383 hm0) ⟨45400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum384 (mem227 Elkies28.K28Q069.datum384 hm1) ⟨45401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum385 (mem227 Elkies28.K28Q069.datum385 hm2) ⟨45402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141234

namespace Row141235
local instance : Fact (Nat.Prime 552379) := ⟨Elkies28.K28Q069.datum389.prime⟩
noncomputable def split : SplitData 552379 where
  t0 := Elkies28.K28Q069.datum389.translatedRoot
  t1 := Elkies28.K28Q069.datum390.translatedRoot
  t2 := Elkies28.K28Q069.datum391.translatedRoot
  exponent := Elkies28.K28Q069.datum389.exponent
  root0 := Elkies28.K28Q069.datum389.root
  root1 := Elkies28.K28Q069.datum390.root
  root2 := Elkies28.K28Q069.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45406, by decide⟩ ⟨45407, by decide⟩ ⟨45408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141235) = [(45406, 2), (45407, 2), (45408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum389 (mem227 Elkies28.K28Q069.datum389 hm0) ⟨45406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum390 (mem227 Elkies28.K28Q069.datum390 hm1) ⟨45407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum391 (mem227 Elkies28.K28Q069.datum391 hm2) ⟨45408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141235

namespace Row141236
local instance : Fact (Nat.Prime 552523) := ⟨Elkies28.K28Q069.datum396.prime⟩
noncomputable def split : SplitData 552523 where
  t0 := Elkies28.K28Q069.datum396.translatedRoot
  t1 := Elkies28.K28Q069.datum397.translatedRoot
  t2 := Elkies28.K28Q069.datum398.translatedRoot
  exponent := Elkies28.K28Q069.datum396.exponent
  root0 := Elkies28.K28Q069.datum396.root
  root1 := Elkies28.K28Q069.datum397.root
  root2 := Elkies28.K28Q069.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45413, by decide⟩ ⟨45414, by decide⟩ ⟨45415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141236) = [(45413, 2), (45414, 2), (45415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q069.datum396 (mem227 Elkies28.K28Q069.datum396 hm0) ⟨45413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum397 (mem227 Elkies28.K28Q069.datum397 hm1) ⟨45414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q069.datum398 (mem227 Elkies28.K28Q069.datum398 hm2) ⟨45415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141236

namespace Row141237
local instance : Fact (Nat.Prime 552709) := ⟨Elkies28.K28Q070.datum005.prime⟩
noncomputable def split : SplitData 552709 where
  t0 := Elkies28.K28Q070.datum005.translatedRoot
  t1 := Elkies28.K28Q070.datum006.translatedRoot
  t2 := Elkies28.K28Q070.datum007.translatedRoot
  exponent := Elkies28.K28Q070.datum005.exponent
  root0 := Elkies28.K28Q070.datum005.root
  root1 := Elkies28.K28Q070.datum006.root
  root2 := Elkies28.K28Q070.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45422, by decide⟩ ⟨45423, by decide⟩ ⟨45424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141237) = [(45422, 2), (45423, 2), (45424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum005 (mem227 Elkies28.K28Q070.datum005 hm0) ⟨45422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum006 (mem227 Elkies28.K28Q070.datum006 hm1) ⟨45423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum007 (mem227 Elkies28.K28Q070.datum007 hm2) ⟨45424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141237

namespace Row141238
local instance : Fact (Nat.Prime 552749) := ⟨Elkies28.K28Q070.datum008.prime⟩
noncomputable def split : SplitData 552749 where
  t0 := Elkies28.K28Q070.datum008.translatedRoot
  t1 := Elkies28.K28Q070.datum009.translatedRoot
  t2 := Elkies28.K28Q070.datum010.translatedRoot
  exponent := Elkies28.K28Q070.datum008.exponent
  root0 := Elkies28.K28Q070.datum008.root
  root1 := Elkies28.K28Q070.datum009.root
  root2 := Elkies28.K28Q070.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45425, by decide⟩ ⟨45426, by decide⟩ ⟨45427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141238) = [(45425, 2), (45426, 2), (45427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum008 (mem227 Elkies28.K28Q070.datum008 hm0) ⟨45425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum009 (mem227 Elkies28.K28Q070.datum009 hm1) ⟨45426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum010 (mem227 Elkies28.K28Q070.datum010 hm2) ⟨45427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141238

namespace Row141239
local instance : Fact (Nat.Prime 552787) := ⟨Elkies28.K28Q070.datum012.prime⟩
noncomputable def split : SplitData 552787 where
  t0 := Elkies28.K28Q070.datum012.translatedRoot
  t1 := Elkies28.K28Q070.datum013.translatedRoot
  t2 := Elkies28.K28Q070.datum014.translatedRoot
  exponent := Elkies28.K28Q070.datum012.exponent
  root0 := Elkies28.K28Q070.datum012.root
  root1 := Elkies28.K28Q070.datum013.root
  root2 := Elkies28.K28Q070.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45429, by decide⟩ ⟨45430, by decide⟩ ⟨45431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141239) = [(45429, 2), (45430, 2), (45431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum012 (mem227 Elkies28.K28Q070.datum012 hm0) ⟨45429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum013 (mem227 Elkies28.K28Q070.datum013 hm1) ⟨45430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum014 (mem227 Elkies28.K28Q070.datum014 hm2) ⟨45431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141239

namespace Row141240
local instance : Fact (Nat.Prime 552883) := ⟨Elkies28.K28Q070.datum019.prime⟩
noncomputable def split : SplitData 552883 where
  t0 := Elkies28.K28Q070.datum019.translatedRoot
  t1 := Elkies28.K28Q070.datum020.translatedRoot
  t2 := Elkies28.K28Q070.datum021.translatedRoot
  exponent := Elkies28.K28Q070.datum019.exponent
  root0 := Elkies28.K28Q070.datum019.root
  root1 := Elkies28.K28Q070.datum020.root
  root2 := Elkies28.K28Q070.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45436, by decide⟩ ⟨45437, by decide⟩ ⟨45438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141240) = [(45436, 2), (45437, 2), (45438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum019 (mem227 Elkies28.K28Q070.datum019 hm0) ⟨45436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum020 (mem227 Elkies28.K28Q070.datum020 hm1) ⟨45437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum021 (mem227 Elkies28.K28Q070.datum021 hm2) ⟨45438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141240

namespace Row141241
local instance : Fact (Nat.Prime 552991) := ⟨Elkies28.K28Q070.datum026.prime⟩
noncomputable def split : SplitData 552991 where
  t0 := Elkies28.K28Q070.datum026.translatedRoot
  t1 := Elkies28.K28Q070.datum027.translatedRoot
  t2 := Elkies28.K28Q070.datum028.translatedRoot
  exponent := Elkies28.K28Q070.datum026.exponent
  root0 := Elkies28.K28Q070.datum026.root
  root1 := Elkies28.K28Q070.datum027.root
  root2 := Elkies28.K28Q070.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45443, by decide⟩ ⟨45444, by decide⟩ ⟨45445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141241) = [(45443, 2), (45444, 2), (45445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum026 (mem227 Elkies28.K28Q070.datum026 hm0) ⟨45443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum027 (mem227 Elkies28.K28Q070.datum027 hm1) ⟨45444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum028 (mem227 Elkies28.K28Q070.datum028 hm2) ⟨45445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141241

namespace Row141242
local instance : Fact (Nat.Prime 553207) := ⟨Elkies28.K28Q070.datum039.prime⟩
noncomputable def split : SplitData 553207 where
  t0 := Elkies28.K28Q070.datum039.translatedRoot
  t1 := Elkies28.K28Q070.datum040.translatedRoot
  t2 := Elkies28.K28Q070.datum041.translatedRoot
  exponent := Elkies28.K28Q070.datum039.exponent
  root0 := Elkies28.K28Q070.datum039.root
  root1 := Elkies28.K28Q070.datum040.root
  root2 := Elkies28.K28Q070.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45456, by decide⟩ ⟨45457, by decide⟩ ⟨45458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141242) = [(45456, 2), (45457, 2), (45458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum039 (mem227 Elkies28.K28Q070.datum039 hm0) ⟨45456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum040 (mem227 Elkies28.K28Q070.datum040 hm1) ⟨45457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum041 (mem227 Elkies28.K28Q070.datum041 hm2) ⟨45458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141242

namespace Row141243
local instance : Fact (Nat.Prime 553279) := ⟨Elkies28.K28Q070.datum045.prime⟩
noncomputable def split : SplitData 553279 where
  t0 := Elkies28.K28Q070.datum045.translatedRoot
  t1 := Elkies28.K28Q070.datum046.translatedRoot
  t2 := Elkies28.K28Q070.datum047.translatedRoot
  exponent := Elkies28.K28Q070.datum045.exponent
  root0 := Elkies28.K28Q070.datum045.root
  root1 := Elkies28.K28Q070.datum046.root
  root2 := Elkies28.K28Q070.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45462, by decide⟩ ⟨45463, by decide⟩ ⟨45464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141243) = [(45462, 2), (45463, 2), (45464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum045 (mem227 Elkies28.K28Q070.datum045 hm0) ⟨45462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum046 (mem227 Elkies28.K28Q070.datum046 hm1) ⟨45463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum047 (mem227 Elkies28.K28Q070.datum047 hm2) ⟨45464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141243

namespace Row141244
local instance : Fact (Nat.Prime 553363) := ⟨Elkies28.K28Q070.datum048.prime⟩
noncomputable def split : SplitData 553363 where
  t0 := Elkies28.K28Q070.datum048.translatedRoot
  t1 := Elkies28.K28Q070.datum049.translatedRoot
  t2 := Elkies28.K28Q070.datum050.translatedRoot
  exponent := Elkies28.K28Q070.datum048.exponent
  root0 := Elkies28.K28Q070.datum048.root
  root1 := Elkies28.K28Q070.datum049.root
  root2 := Elkies28.K28Q070.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45465, by decide⟩ ⟨45466, by decide⟩ ⟨45467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141244) = [(45465, 2), (45466, 2), (45467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum048 (mem227 Elkies28.K28Q070.datum048 hm0) ⟨45465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum049 (mem227 Elkies28.K28Q070.datum049 hm1) ⟨45466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum050 (mem227 Elkies28.K28Q070.datum050 hm2) ⟨45467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141244

namespace Row141245
local instance : Fact (Nat.Prime 553369) := ⟨Elkies28.K28Q070.datum051.prime⟩
noncomputable def split : SplitData 553369 where
  t0 := Elkies28.K28Q070.datum051.translatedRoot
  t1 := Elkies28.K28Q070.datum052.translatedRoot
  t2 := Elkies28.K28Q070.datum053.translatedRoot
  exponent := Elkies28.K28Q070.datum051.exponent
  root0 := Elkies28.K28Q070.datum051.root
  root1 := Elkies28.K28Q070.datum052.root
  root2 := Elkies28.K28Q070.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45468, by decide⟩ ⟨45469, by decide⟩ ⟨45470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141245) = [(45468, 2), (45469, 2), (45470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum051 (mem227 Elkies28.K28Q070.datum051 hm0) ⟨45468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum052 (mem227 Elkies28.K28Q070.datum052 hm1) ⟨45469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum053 (mem227 Elkies28.K28Q070.datum053 hm2) ⟨45470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141245

namespace Row141246
local instance : Fact (Nat.Prime 553481) := ⟨Elkies28.K28Q070.datum059.prime⟩
noncomputable def split : SplitData 553481 where
  t0 := Elkies28.K28Q070.datum059.translatedRoot
  t1 := Elkies28.K28Q070.datum060.translatedRoot
  t2 := Elkies28.K28Q070.datum061.translatedRoot
  exponent := Elkies28.K28Q070.datum059.exponent
  root0 := Elkies28.K28Q070.datum059.root
  root1 := Elkies28.K28Q070.datum060.root
  root2 := Elkies28.K28Q070.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45476, by decide⟩ ⟨45477, by decide⟩ ⟨45478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141246) = [(45476, 2), (45477, 2), (45478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum059 (mem227 Elkies28.K28Q070.datum059 hm0) ⟨45476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum060 (mem227 Elkies28.K28Q070.datum060 hm1) ⟨45477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum061 (mem227 Elkies28.K28Q070.datum061 hm2) ⟨45478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141246

namespace Row141247
local instance : Fact (Nat.Prime 553529) := ⟨Elkies28.K28Q070.datum064.prime⟩
noncomputable def split : SplitData 553529 where
  t0 := Elkies28.K28Q070.datum064.translatedRoot
  t1 := Elkies28.K28Q070.datum065.translatedRoot
  t2 := Elkies28.K28Q070.datum066.translatedRoot
  exponent := Elkies28.K28Q070.datum064.exponent
  root0 := Elkies28.K28Q070.datum064.root
  root1 := Elkies28.K28Q070.datum065.root
  root2 := Elkies28.K28Q070.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45481, by decide⟩ ⟨45482, by decide⟩ ⟨45483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141247) = [(45481, 2), (45482, 2), (45483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum064 (mem227 Elkies28.K28Q070.datum064 hm0) ⟨45481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum065 (mem227 Elkies28.K28Q070.datum065 hm1) ⟨45482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum066 (mem227 Elkies28.K28Q070.datum066 hm2) ⟨45483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141247

def part000 : List (Fin 149155) := [rowFin 141148, rowFin 141149, rowFin 141150, rowFin 141151, rowFin 141152, rowFin 141153, rowFin 141154, rowFin 141155, rowFin 141156, rowFin 141157]

def part001 : List (Fin 149155) := [rowFin 141158, rowFin 141159, rowFin 141160, rowFin 141161, rowFin 141162, rowFin 141163, rowFin 141164, rowFin 141165, rowFin 141166, rowFin 141167]

def part002 : List (Fin 149155) := [rowFin 141168, rowFin 141169, rowFin 141170, rowFin 141171, rowFin 141172, rowFin 141173, rowFin 141174, rowFin 141175, rowFin 141176, rowFin 141177]

def part003 : List (Fin 149155) := [rowFin 141178, rowFin 141179, rowFin 141180, rowFin 141181, rowFin 141182, rowFin 141183, rowFin 141184, rowFin 141185, rowFin 141186, rowFin 141187]

def part004 : List (Fin 149155) := [rowFin 141188, rowFin 141189, rowFin 141190, rowFin 141191, rowFin 141192, rowFin 141193, rowFin 141194, rowFin 141195, rowFin 141196, rowFin 141197]

def part005 : List (Fin 149155) := [rowFin 141198, rowFin 141199, rowFin 141200, rowFin 141201, rowFin 141202, rowFin 141203, rowFin 141204, rowFin 141205, rowFin 141206, rowFin 141207]

def part006 : List (Fin 149155) := [rowFin 141208, rowFin 141209, rowFin 141210, rowFin 141211, rowFin 141212, rowFin 141213, rowFin 141214, rowFin 141215, rowFin 141216, rowFin 141217]

def part007 : List (Fin 149155) := [rowFin 141218, rowFin 141219, rowFin 141220, rowFin 141221, rowFin 141222, rowFin 141223, rowFin 141224, rowFin 141225, rowFin 141226, rowFin 141227]

def part008 : List (Fin 149155) := [rowFin 141228, rowFin 141229, rowFin 141230, rowFin 141231, rowFin 141232, rowFin 141233, rowFin 141234, rowFin 141235, rowFin 141236, rowFin 141237]

def part009 : List (Fin 149155) := [rowFin 141238, rowFin 141239, rowFin 141240, rowFin 141241, rowFin 141242, rowFin 141243, rowFin 141244, rowFin 141245, rowFin 141246, rowFin 141247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141148.done (And.intro Row141149.done (And.intro Row141150.done (And.intro Row141151.done (And.intro Row141152.done (And.intro Row141153.done (And.intro Row141154.done (And.intro Row141155.done (And.intro Row141156.done (Row141157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141158.done (And.intro Row141159.done (And.intro Row141160.done (And.intro Row141161.done (And.intro Row141162.done (And.intro Row141163.done (And.intro Row141164.done (And.intro Row141165.done (And.intro Row141166.done (Row141167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141168.done (And.intro Row141169.done (And.intro Row141170.done (And.intro Row141171.done (And.intro Row141172.done (And.intro Row141173.done (And.intro Row141174.done (And.intro Row141175.done (And.intro Row141176.done (Row141177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141178.done (And.intro Row141179.done (And.intro Row141180.done (And.intro Row141181.done (And.intro Row141182.done (And.intro Row141183.done (And.intro Row141184.done (And.intro Row141185.done (And.intro Row141186.done (Row141187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141188.done (And.intro Row141189.done (And.intro Row141190.done (And.intro Row141191.done (And.intro Row141192.done (And.intro Row141193.done (And.intro Row141194.done (And.intro Row141195.done (And.intro Row141196.done (Row141197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141198.done (And.intro Row141199.done (And.intro Row141200.done (And.intro Row141201.done (And.intro Row141202.done (And.intro Row141203.done (And.intro Row141204.done (And.intro Row141205.done (And.intro Row141206.done (Row141207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141208.done (And.intro Row141209.done (And.intro Row141210.done (And.intro Row141211.done (And.intro Row141212.done (And.intro Row141213.done (And.intro Row141214.done (And.intro Row141215.done (And.intro Row141216.done (Row141217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141218.done (And.intro Row141219.done (And.intro Row141220.done (And.intro Row141221.done (And.intro Row141222.done (And.intro Row141223.done (And.intro Row141224.done (And.intro Row141225.done (And.intro Row141226.done (Row141227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141228.done (And.intro Row141229.done (And.intro Row141230.done (And.intro Row141231.done (And.intro Row141232.done (And.intro Row141233.done (And.intro Row141234.done (And.intro Row141235.done (And.intro Row141236.done (Row141237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141238.done (And.intro Row141239.done (And.intro Row141240.done (And.intro Row141241.done (And.intro Row141242.done (And.intro Row141243.done (And.intro Row141244.done (And.intro Row141245.done (And.intro Row141246.done (Row141247.done)))))))))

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
end Elkies28.ScalarShards.G076
