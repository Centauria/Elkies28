import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q047
import roots.K28Q048
import roots.K28Q049

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G062
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem182 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C182.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem183 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C183.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem184 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C184.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))

private lemma mem185 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C185.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row139748
local instance : Fact (Nat.Prime 435427) := ⟨Elkies28.K28Q047.datum337.prime⟩
noncomputable def split : SplitData 435427 where
  t0 := Elkies28.K28Q047.datum337.translatedRoot
  t1 := Elkies28.K28Q047.datum338.translatedRoot
  t2 := Elkies28.K28Q047.datum339.translatedRoot
  exponent := Elkies28.K28Q047.datum337.exponent
  root0 := Elkies28.K28Q047.datum337.root
  root1 := Elkies28.K28Q047.datum338.root
  root2 := Elkies28.K28Q047.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36554, by decide⟩ ⟨36555, by decide⟩ ⟨36556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139748) = [(36554, 2), (36555, 2), (36556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum337 (mem182 Elkies28.K28Q047.datum337 hm0) ⟨36554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum338 (mem182 Elkies28.K28Q047.datum338 hm1) ⟨36555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum339 (mem182 Elkies28.K28Q047.datum339 hm2) ⟨36556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139748

namespace Row139749
local instance : Fact (Nat.Prime 435529) := ⟨Elkies28.K28Q047.datum343.prime⟩
noncomputable def split : SplitData 435529 where
  t0 := Elkies28.K28Q047.datum343.translatedRoot
  t1 := Elkies28.K28Q047.datum344.translatedRoot
  t2 := Elkies28.K28Q047.datum345.translatedRoot
  exponent := Elkies28.K28Q047.datum343.exponent
  root0 := Elkies28.K28Q047.datum343.root
  root1 := Elkies28.K28Q047.datum344.root
  root2 := Elkies28.K28Q047.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36560, by decide⟩ ⟨36561, by decide⟩ ⟨36562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139749) = [(36560, 2), (36561, 2), (36562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum343 (mem182 Elkies28.K28Q047.datum343 hm0) ⟨36560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum344 (mem182 Elkies28.K28Q047.datum344 hm1) ⟨36561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum345 (mem182 Elkies28.K28Q047.datum345 hm2) ⟨36562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139749

namespace Row139750
local instance : Fact (Nat.Prime 435583) := ⟨Elkies28.K28Q047.datum352.prime⟩
noncomputable def split : SplitData 435583 where
  t0 := Elkies28.K28Q047.datum352.translatedRoot
  t1 := Elkies28.K28Q047.datum353.translatedRoot
  t2 := Elkies28.K28Q047.datum354.translatedRoot
  exponent := Elkies28.K28Q047.datum352.exponent
  root0 := Elkies28.K28Q047.datum352.root
  root1 := Elkies28.K28Q047.datum353.root
  root2 := Elkies28.K28Q047.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36569, by decide⟩ ⟨36570, by decide⟩ ⟨36571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139750) = [(36569, 2), (36570, 2), (36571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum352 (mem182 Elkies28.K28Q047.datum352 hm0) ⟨36569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum353 (mem182 Elkies28.K28Q047.datum353 hm1) ⟨36570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum354 (mem182 Elkies28.K28Q047.datum354 hm2) ⟨36571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139750

namespace Row139751
local instance : Fact (Nat.Prime 435593) := ⟨Elkies28.K28Q047.datum355.prime⟩
noncomputable def split : SplitData 435593 where
  t0 := Elkies28.K28Q047.datum355.translatedRoot
  t1 := Elkies28.K28Q047.datum356.translatedRoot
  t2 := Elkies28.K28Q047.datum357.translatedRoot
  exponent := Elkies28.K28Q047.datum355.exponent
  root0 := Elkies28.K28Q047.datum355.root
  root1 := Elkies28.K28Q047.datum356.root
  root2 := Elkies28.K28Q047.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36572, by decide⟩ ⟨36573, by decide⟩ ⟨36574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139751) = [(36572, 2), (36573, 2), (36574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum355 (mem182 Elkies28.K28Q047.datum355 hm0) ⟨36572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum356 (mem182 Elkies28.K28Q047.datum356 hm1) ⟨36573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum357 (mem182 Elkies28.K28Q047.datum357 hm2) ⟨36574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139751

namespace Row139752
local instance : Fact (Nat.Prime 435623) := ⟨Elkies28.K28Q047.datum359.prime⟩
noncomputable def split : SplitData 435623 where
  t0 := Elkies28.K28Q047.datum359.translatedRoot
  t1 := Elkies28.K28Q047.datum360.translatedRoot
  t2 := Elkies28.K28Q047.datum361.translatedRoot
  exponent := Elkies28.K28Q047.datum359.exponent
  root0 := Elkies28.K28Q047.datum359.root
  root1 := Elkies28.K28Q047.datum360.root
  root2 := Elkies28.K28Q047.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36576, by decide⟩ ⟨36577, by decide⟩ ⟨36578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139752) = [(36576, 2), (36577, 2), (36578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum359 (mem182 Elkies28.K28Q047.datum359 hm0) ⟨36576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum360 (mem182 Elkies28.K28Q047.datum360 hm1) ⟨36577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum361 (mem182 Elkies28.K28Q047.datum361 hm2) ⟨36578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139752

namespace Row139753
local instance : Fact (Nat.Prime 435679) := ⟨Elkies28.K28Q047.datum365.prime⟩
noncomputable def split : SplitData 435679 where
  t0 := Elkies28.K28Q047.datum365.translatedRoot
  t1 := Elkies28.K28Q047.datum366.translatedRoot
  t2 := Elkies28.K28Q047.datum367.translatedRoot
  exponent := Elkies28.K28Q047.datum365.exponent
  root0 := Elkies28.K28Q047.datum365.root
  root1 := Elkies28.K28Q047.datum366.root
  root2 := Elkies28.K28Q047.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36582, by decide⟩ ⟨36583, by decide⟩ ⟨36584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139753) = [(36582, 2), (36583, 2), (36584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum365 (mem182 Elkies28.K28Q047.datum365 hm0) ⟨36582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum366 (mem182 Elkies28.K28Q047.datum366 hm1) ⟨36583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum367 (mem182 Elkies28.K28Q047.datum367 hm2) ⟨36584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139753

namespace Row139754
local instance : Fact (Nat.Prime 435733) := ⟨Elkies28.K28Q047.datum369.prime⟩
noncomputable def split : SplitData 435733 where
  t0 := Elkies28.K28Q047.datum369.translatedRoot
  t1 := Elkies28.K28Q047.datum370.translatedRoot
  t2 := Elkies28.K28Q047.datum371.translatedRoot
  exponent := Elkies28.K28Q047.datum369.exponent
  root0 := Elkies28.K28Q047.datum369.root
  root1 := Elkies28.K28Q047.datum370.root
  root2 := Elkies28.K28Q047.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36586, by decide⟩ ⟨36587, by decide⟩ ⟨36588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139754) = [(36586, 2), (36587, 2), (36588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum369 (mem182 Elkies28.K28Q047.datum369 hm0) ⟨36586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum370 (mem182 Elkies28.K28Q047.datum370 hm1) ⟨36587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum371 (mem182 Elkies28.K28Q047.datum371 hm2) ⟨36588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139754

namespace Row139755
local instance : Fact (Nat.Prime 435769) := ⟨Elkies28.K28Q047.datum372.prime⟩
noncomputable def split : SplitData 435769 where
  t0 := Elkies28.K28Q047.datum372.translatedRoot
  t1 := Elkies28.K28Q047.datum373.translatedRoot
  t2 := Elkies28.K28Q047.datum374.translatedRoot
  exponent := Elkies28.K28Q047.datum372.exponent
  root0 := Elkies28.K28Q047.datum372.root
  root1 := Elkies28.K28Q047.datum373.root
  root2 := Elkies28.K28Q047.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36589, by decide⟩ ⟨36590, by decide⟩ ⟨36591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139755) = [(36589, 2), (36590, 2), (36591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum372 (mem182 Elkies28.K28Q047.datum372 hm0) ⟨36589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum373 (mem182 Elkies28.K28Q047.datum373 hm1) ⟨36590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum374 (mem182 Elkies28.K28Q047.datum374 hm2) ⟨36591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139755

namespace Row139756
local instance : Fact (Nat.Prime 435913) := ⟨Elkies28.K28Q047.datum381.prime⟩
noncomputable def split : SplitData 435913 where
  t0 := Elkies28.K28Q047.datum381.translatedRoot
  t1 := Elkies28.K28Q047.datum382.translatedRoot
  t2 := Elkies28.K28Q047.datum383.translatedRoot
  exponent := Elkies28.K28Q047.datum381.exponent
  root0 := Elkies28.K28Q047.datum381.root
  root1 := Elkies28.K28Q047.datum382.root
  root2 := Elkies28.K28Q047.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36598, by decide⟩ ⟨36599, by decide⟩ ⟨36600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139756) = [(36598, 2), (36599, 2), (36600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum381 (mem182 Elkies28.K28Q047.datum381 hm0) ⟨36598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum382 (mem182 Elkies28.K28Q047.datum382 hm1) ⟨36599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum383 (mem183 Elkies28.K28Q047.datum383 hm2) ⟨36600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139756

namespace Row139757
local instance : Fact (Nat.Prime 435947) := ⟨Elkies28.K28Q047.datum385.prime⟩
noncomputable def split : SplitData 435947 where
  t0 := Elkies28.K28Q047.datum385.translatedRoot
  t1 := Elkies28.K28Q047.datum386.translatedRoot
  t2 := Elkies28.K28Q047.datum387.translatedRoot
  exponent := Elkies28.K28Q047.datum385.exponent
  root0 := Elkies28.K28Q047.datum385.root
  root1 := Elkies28.K28Q047.datum386.root
  root2 := Elkies28.K28Q047.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36602, by decide⟩ ⟨36603, by decide⟩ ⟨36604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139757) = [(36602, 2), (36603, 2), (36604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum385 (mem183 Elkies28.K28Q047.datum385 hm0) ⟨36602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum386 (mem183 Elkies28.K28Q047.datum386 hm1) ⟨36603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum387 (mem183 Elkies28.K28Q047.datum387 hm2) ⟨36604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139757

namespace Row139758
local instance : Fact (Nat.Prime 436013) := ⟨Elkies28.K28Q047.datum390.prime⟩
noncomputable def split : SplitData 436013 where
  t0 := Elkies28.K28Q047.datum390.translatedRoot
  t1 := Elkies28.K28Q047.datum391.translatedRoot
  t2 := Elkies28.K28Q047.datum392.translatedRoot
  exponent := Elkies28.K28Q047.datum390.exponent
  root0 := Elkies28.K28Q047.datum390.root
  root1 := Elkies28.K28Q047.datum391.root
  root2 := Elkies28.K28Q047.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36607, by decide⟩ ⟨36608, by decide⟩ ⟨36609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139758) = [(36607, 2), (36608, 2), (36609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum390 (mem183 Elkies28.K28Q047.datum390 hm0) ⟨36607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum391 (mem183 Elkies28.K28Q047.datum391 hm1) ⟨36608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum392 (mem183 Elkies28.K28Q047.datum392 hm2) ⟨36609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139758

namespace Row139759
local instance : Fact (Nat.Prime 436081) := ⟨Elkies28.K28Q047.datum394.prime⟩
noncomputable def split : SplitData 436081 where
  t0 := Elkies28.K28Q047.datum394.translatedRoot
  t1 := Elkies28.K28Q047.datum395.translatedRoot
  t2 := Elkies28.K28Q047.datum396.translatedRoot
  exponent := Elkies28.K28Q047.datum394.exponent
  root0 := Elkies28.K28Q047.datum394.root
  root1 := Elkies28.K28Q047.datum395.root
  root2 := Elkies28.K28Q047.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36611, by decide⟩ ⟨36612, by decide⟩ ⟨36613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139759) = [(36611, 2), (36612, 2), (36613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum394 (mem183 Elkies28.K28Q047.datum394 hm0) ⟨36611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum395 (mem183 Elkies28.K28Q047.datum395 hm1) ⟨36612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum396 (mem183 Elkies28.K28Q047.datum396 hm2) ⟨36613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139759

namespace Row139760
local instance : Fact (Nat.Prime 436097) := ⟨Elkies28.K28Q047.datum398.prime⟩
noncomputable def split : SplitData 436097 where
  t0 := Elkies28.K28Q047.datum398.translatedRoot
  t1 := Elkies28.K28Q047.datum399.translatedRoot
  t2 := Elkies28.K28Q048.datum000.translatedRoot
  exponent := Elkies28.K28Q047.datum398.exponent
  root0 := Elkies28.K28Q047.datum398.root
  root1 := Elkies28.K28Q047.datum399.root
  root2 := Elkies28.K28Q048.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36615, by decide⟩ ⟨36616, by decide⟩ ⟨36617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139760) = [(36615, 2), (36616, 2), (36617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum398 (mem183 Elkies28.K28Q047.datum398 hm0) ⟨36615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum399 (mem183 Elkies28.K28Q047.datum399 hm1) ⟨36616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum000 (mem183 Elkies28.K28Q048.datum000 hm2) ⟨36617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139760

namespace Row139761
local instance : Fact (Nat.Prime 436279) := ⟨Elkies28.K28Q048.datum004.prime⟩
noncomputable def split : SplitData 436279 where
  t0 := Elkies28.K28Q048.datum004.translatedRoot
  t1 := Elkies28.K28Q048.datum005.translatedRoot
  t2 := Elkies28.K28Q048.datum006.translatedRoot
  exponent := Elkies28.K28Q048.datum004.exponent
  root0 := Elkies28.K28Q048.datum004.root
  root1 := Elkies28.K28Q048.datum005.root
  root2 := Elkies28.K28Q048.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36621, by decide⟩ ⟨36622, by decide⟩ ⟨36623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139761) = [(36621, 2), (36622, 2), (36623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum004 (mem183 Elkies28.K28Q048.datum004 hm0) ⟨36621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum005 (mem183 Elkies28.K28Q048.datum005 hm1) ⟨36622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum006 (mem183 Elkies28.K28Q048.datum006 hm2) ⟨36623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139761

namespace Row139762
local instance : Fact (Nat.Prime 436283) := ⟨Elkies28.K28Q048.datum007.prime⟩
noncomputable def split : SplitData 436283 where
  t0 := Elkies28.K28Q048.datum007.translatedRoot
  t1 := Elkies28.K28Q048.datum008.translatedRoot
  t2 := Elkies28.K28Q048.datum009.translatedRoot
  exponent := Elkies28.K28Q048.datum007.exponent
  root0 := Elkies28.K28Q048.datum007.root
  root1 := Elkies28.K28Q048.datum008.root
  root2 := Elkies28.K28Q048.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36624, by decide⟩ ⟨36625, by decide⟩ ⟨36626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139762) = [(36624, 2), (36625, 2), (36626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum007 (mem183 Elkies28.K28Q048.datum007 hm0) ⟨36624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum008 (mem183 Elkies28.K28Q048.datum008 hm1) ⟨36625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum009 (mem183 Elkies28.K28Q048.datum009 hm2) ⟨36626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139762

namespace Row139763
local instance : Fact (Nat.Prime 436417) := ⟨Elkies28.K28Q048.datum014.prime⟩
noncomputable def split : SplitData 436417 where
  t0 := Elkies28.K28Q048.datum014.translatedRoot
  t1 := Elkies28.K28Q048.datum015.translatedRoot
  t2 := Elkies28.K28Q048.datum016.translatedRoot
  exponent := Elkies28.K28Q048.datum014.exponent
  root0 := Elkies28.K28Q048.datum014.root
  root1 := Elkies28.K28Q048.datum015.root
  root2 := Elkies28.K28Q048.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36631, by decide⟩ ⟨36632, by decide⟩ ⟨36633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139763) = [(36631, 2), (36632, 2), (36633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum014 (mem183 Elkies28.K28Q048.datum014 hm0) ⟨36631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum015 (mem183 Elkies28.K28Q048.datum015 hm1) ⟨36632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum016 (mem183 Elkies28.K28Q048.datum016 hm2) ⟨36633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139763

namespace Row139764
local instance : Fact (Nat.Prime 436547) := ⟨Elkies28.K28Q048.datum024.prime⟩
noncomputable def split : SplitData 436547 where
  t0 := Elkies28.K28Q048.datum024.translatedRoot
  t1 := Elkies28.K28Q048.datum025.translatedRoot
  t2 := Elkies28.K28Q048.datum026.translatedRoot
  exponent := Elkies28.K28Q048.datum024.exponent
  root0 := Elkies28.K28Q048.datum024.root
  root1 := Elkies28.K28Q048.datum025.root
  root2 := Elkies28.K28Q048.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36641, by decide⟩ ⟨36642, by decide⟩ ⟨36643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139764) = [(36641, 2), (36642, 2), (36643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum024 (mem183 Elkies28.K28Q048.datum024 hm0) ⟨36641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum025 (mem183 Elkies28.K28Q048.datum025 hm1) ⟨36642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum026 (mem183 Elkies28.K28Q048.datum026 hm2) ⟨36643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139764

namespace Row139765
local instance : Fact (Nat.Prime 436549) := ⟨Elkies28.K28Q048.datum027.prime⟩
noncomputable def split : SplitData 436549 where
  t0 := Elkies28.K28Q048.datum027.translatedRoot
  t1 := Elkies28.K28Q048.datum028.translatedRoot
  t2 := Elkies28.K28Q048.datum029.translatedRoot
  exponent := Elkies28.K28Q048.datum027.exponent
  root0 := Elkies28.K28Q048.datum027.root
  root1 := Elkies28.K28Q048.datum028.root
  root2 := Elkies28.K28Q048.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36644, by decide⟩ ⟨36645, by decide⟩ ⟨36646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139765) = [(36644, 2), (36645, 2), (36646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum027 (mem183 Elkies28.K28Q048.datum027 hm0) ⟨36644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum028 (mem183 Elkies28.K28Q048.datum028 hm1) ⟨36645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum029 (mem183 Elkies28.K28Q048.datum029 hm2) ⟨36646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139765

namespace Row139766
local instance : Fact (Nat.Prime 436651) := ⟨Elkies28.K28Q048.datum034.prime⟩
noncomputable def split : SplitData 436651 where
  t0 := Elkies28.K28Q048.datum034.translatedRoot
  t1 := Elkies28.K28Q048.datum035.translatedRoot
  t2 := Elkies28.K28Q048.datum036.translatedRoot
  exponent := Elkies28.K28Q048.datum034.exponent
  root0 := Elkies28.K28Q048.datum034.root
  root1 := Elkies28.K28Q048.datum035.root
  root2 := Elkies28.K28Q048.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36651, by decide⟩ ⟨36652, by decide⟩ ⟨36653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139766) = [(36651, 2), (36652, 2), (36653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum034 (mem183 Elkies28.K28Q048.datum034 hm0) ⟨36651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum035 (mem183 Elkies28.K28Q048.datum035 hm1) ⟨36652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum036 (mem183 Elkies28.K28Q048.datum036 hm2) ⟨36653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139766

namespace Row139767
local instance : Fact (Nat.Prime 436673) := ⟨Elkies28.K28Q048.datum037.prime⟩
noncomputable def split : SplitData 436673 where
  t0 := Elkies28.K28Q048.datum037.translatedRoot
  t1 := Elkies28.K28Q048.datum038.translatedRoot
  t2 := Elkies28.K28Q048.datum039.translatedRoot
  exponent := Elkies28.K28Q048.datum037.exponent
  root0 := Elkies28.K28Q048.datum037.root
  root1 := Elkies28.K28Q048.datum038.root
  root2 := Elkies28.K28Q048.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36654, by decide⟩ ⟨36655, by decide⟩ ⟨36656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139767) = [(36654, 2), (36655, 2), (36656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum037 (mem183 Elkies28.K28Q048.datum037 hm0) ⟨36654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum038 (mem183 Elkies28.K28Q048.datum038 hm1) ⟨36655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum039 (mem183 Elkies28.K28Q048.datum039 hm2) ⟨36656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139767

namespace Row139768
local instance : Fact (Nat.Prime 436889) := ⟨Elkies28.K28Q048.datum048.prime⟩
noncomputable def split : SplitData 436889 where
  t0 := Elkies28.K28Q048.datum048.translatedRoot
  t1 := Elkies28.K28Q048.datum049.translatedRoot
  t2 := Elkies28.K28Q048.datum050.translatedRoot
  exponent := Elkies28.K28Q048.datum048.exponent
  root0 := Elkies28.K28Q048.datum048.root
  root1 := Elkies28.K28Q048.datum049.root
  root2 := Elkies28.K28Q048.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36665, by decide⟩ ⟨36666, by decide⟩ ⟨36667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139768) = [(36665, 2), (36666, 2), (36667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum048 (mem183 Elkies28.K28Q048.datum048 hm0) ⟨36665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum049 (mem183 Elkies28.K28Q048.datum049 hm1) ⟨36666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum050 (mem183 Elkies28.K28Q048.datum050 hm2) ⟨36667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139768

namespace Row139769
local instance : Fact (Nat.Prime 436967) := ⟨Elkies28.K28Q048.datum052.prime⟩
noncomputable def split : SplitData 436967 where
  t0 := Elkies28.K28Q048.datum052.translatedRoot
  t1 := Elkies28.K28Q048.datum053.translatedRoot
  t2 := Elkies28.K28Q048.datum054.translatedRoot
  exponent := Elkies28.K28Q048.datum052.exponent
  root0 := Elkies28.K28Q048.datum052.root
  root1 := Elkies28.K28Q048.datum053.root
  root2 := Elkies28.K28Q048.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36669, by decide⟩ ⟨36670, by decide⟩ ⟨36671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139769) = [(36669, 2), (36670, 2), (36671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum052 (mem183 Elkies28.K28Q048.datum052 hm0) ⟨36669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum053 (mem183 Elkies28.K28Q048.datum053 hm1) ⟨36670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum054 (mem183 Elkies28.K28Q048.datum054 hm2) ⟨36671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139769

namespace Row139770
local instance : Fact (Nat.Prime 437071) := ⟨Elkies28.K28Q048.datum059.prime⟩
noncomputable def split : SplitData 437071 where
  t0 := Elkies28.K28Q048.datum059.translatedRoot
  t1 := Elkies28.K28Q048.datum060.translatedRoot
  t2 := Elkies28.K28Q048.datum061.translatedRoot
  exponent := Elkies28.K28Q048.datum059.exponent
  root0 := Elkies28.K28Q048.datum059.root
  root1 := Elkies28.K28Q048.datum060.root
  root2 := Elkies28.K28Q048.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36676, by decide⟩ ⟨36677, by decide⟩ ⟨36678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139770) = [(36676, 2), (36677, 2), (36678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum059 (mem183 Elkies28.K28Q048.datum059 hm0) ⟨36676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum060 (mem183 Elkies28.K28Q048.datum060 hm1) ⟨36677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum061 (mem183 Elkies28.K28Q048.datum061 hm2) ⟨36678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139770

namespace Row139771
local instance : Fact (Nat.Prime 437111) := ⟨Elkies28.K28Q048.datum064.prime⟩
noncomputable def split : SplitData 437111 where
  t0 := Elkies28.K28Q048.datum064.translatedRoot
  t1 := Elkies28.K28Q048.datum065.translatedRoot
  t2 := Elkies28.K28Q048.datum066.translatedRoot
  exponent := Elkies28.K28Q048.datum064.exponent
  root0 := Elkies28.K28Q048.datum064.root
  root1 := Elkies28.K28Q048.datum065.root
  root2 := Elkies28.K28Q048.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36681, by decide⟩ ⟨36682, by decide⟩ ⟨36683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139771) = [(36681, 2), (36682, 2), (36683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum064 (mem183 Elkies28.K28Q048.datum064 hm0) ⟨36681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum065 (mem183 Elkies28.K28Q048.datum065 hm1) ⟨36682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum066 (mem183 Elkies28.K28Q048.datum066 hm2) ⟨36683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139771

namespace Row139772
local instance : Fact (Nat.Prime 437263) := ⟨Elkies28.K28Q048.datum076.prime⟩
noncomputable def split : SplitData 437263 where
  t0 := Elkies28.K28Q048.datum076.translatedRoot
  t1 := Elkies28.K28Q048.datum077.translatedRoot
  t2 := Elkies28.K28Q048.datum078.translatedRoot
  exponent := Elkies28.K28Q048.datum076.exponent
  root0 := Elkies28.K28Q048.datum076.root
  root1 := Elkies28.K28Q048.datum077.root
  root2 := Elkies28.K28Q048.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36693, by decide⟩ ⟨36694, by decide⟩ ⟨36695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139772) = [(36693, 2), (36694, 2), (36695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum076 (mem183 Elkies28.K28Q048.datum076 hm0) ⟨36693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum077 (mem183 Elkies28.K28Q048.datum077 hm1) ⟨36694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum078 (mem183 Elkies28.K28Q048.datum078 hm2) ⟨36695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139772

namespace Row139773
local instance : Fact (Nat.Prime 437357) := ⟨Elkies28.K28Q048.datum083.prime⟩
noncomputable def split : SplitData 437357 where
  t0 := Elkies28.K28Q048.datum083.translatedRoot
  t1 := Elkies28.K28Q048.datum084.translatedRoot
  t2 := Elkies28.K28Q048.datum085.translatedRoot
  exponent := Elkies28.K28Q048.datum083.exponent
  root0 := Elkies28.K28Q048.datum083.root
  root1 := Elkies28.K28Q048.datum084.root
  root2 := Elkies28.K28Q048.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36700, by decide⟩ ⟨36701, by decide⟩ ⟨36702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139773) = [(36700, 2), (36701, 2), (36702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum083 (mem183 Elkies28.K28Q048.datum083 hm0) ⟨36700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum084 (mem183 Elkies28.K28Q048.datum084 hm1) ⟨36701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum085 (mem183 Elkies28.K28Q048.datum085 hm2) ⟨36702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139773

namespace Row139774
local instance : Fact (Nat.Prime 437413) := ⟨Elkies28.K28Q048.datum088.prime⟩
noncomputable def split : SplitData 437413 where
  t0 := Elkies28.K28Q048.datum088.translatedRoot
  t1 := Elkies28.K28Q048.datum089.translatedRoot
  t2 := Elkies28.K28Q048.datum090.translatedRoot
  exponent := Elkies28.K28Q048.datum088.exponent
  root0 := Elkies28.K28Q048.datum088.root
  root1 := Elkies28.K28Q048.datum089.root
  root2 := Elkies28.K28Q048.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36705, by decide⟩ ⟨36706, by decide⟩ ⟨36707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139774) = [(36705, 2), (36706, 2), (36707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum088 (mem183 Elkies28.K28Q048.datum088 hm0) ⟨36705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum089 (mem183 Elkies28.K28Q048.datum089 hm1) ⟨36706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum090 (mem183 Elkies28.K28Q048.datum090 hm2) ⟨36707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139774

namespace Row139775
local instance : Fact (Nat.Prime 437629) := ⟨Elkies28.K28Q048.datum100.prime⟩
noncomputable def split : SplitData 437629 where
  t0 := Elkies28.K28Q048.datum100.translatedRoot
  t1 := Elkies28.K28Q048.datum101.translatedRoot
  t2 := Elkies28.K28Q048.datum102.translatedRoot
  exponent := Elkies28.K28Q048.datum100.exponent
  root0 := Elkies28.K28Q048.datum100.root
  root1 := Elkies28.K28Q048.datum101.root
  root2 := Elkies28.K28Q048.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36717, by decide⟩ ⟨36718, by decide⟩ ⟨36719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139775) = [(36717, 2), (36718, 2), (36719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum100 (mem183 Elkies28.K28Q048.datum100 hm0) ⟨36717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum101 (mem183 Elkies28.K28Q048.datum101 hm1) ⟨36718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum102 (mem183 Elkies28.K28Q048.datum102 hm2) ⟨36719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139775

namespace Row139776
local instance : Fact (Nat.Prime 437861) := ⟨Elkies28.K28Q048.datum115.prime⟩
noncomputable def split : SplitData 437861 where
  t0 := Elkies28.K28Q048.datum115.translatedRoot
  t1 := Elkies28.K28Q048.datum116.translatedRoot
  t2 := Elkies28.K28Q048.datum117.translatedRoot
  exponent := Elkies28.K28Q048.datum115.exponent
  root0 := Elkies28.K28Q048.datum115.root
  root1 := Elkies28.K28Q048.datum116.root
  root2 := Elkies28.K28Q048.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36732, by decide⟩ ⟨36733, by decide⟩ ⟨36734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139776) = [(36732, 2), (36733, 2), (36734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum115 (mem183 Elkies28.K28Q048.datum115 hm0) ⟨36732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum116 (mem183 Elkies28.K28Q048.datum116 hm1) ⟨36733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum117 (mem183 Elkies28.K28Q048.datum117 hm2) ⟨36734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139776

namespace Row139777
local instance : Fact (Nat.Prime 437947) := ⟨Elkies28.K28Q048.datum120.prime⟩
noncomputable def split : SplitData 437947 where
  t0 := Elkies28.K28Q048.datum120.translatedRoot
  t1 := Elkies28.K28Q048.datum121.translatedRoot
  t2 := Elkies28.K28Q048.datum122.translatedRoot
  exponent := Elkies28.K28Q048.datum120.exponent
  root0 := Elkies28.K28Q048.datum120.root
  root1 := Elkies28.K28Q048.datum121.root
  root2 := Elkies28.K28Q048.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36737, by decide⟩ ⟨36738, by decide⟩ ⟨36739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139777) = [(36737, 2), (36738, 2), (36739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum120 (mem183 Elkies28.K28Q048.datum120 hm0) ⟨36737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum121 (mem183 Elkies28.K28Q048.datum121 hm1) ⟨36738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum122 (mem183 Elkies28.K28Q048.datum122 hm2) ⟨36739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139777

namespace Row139778
local instance : Fact (Nat.Prime 437953) := ⟨Elkies28.K28Q048.datum123.prime⟩
noncomputable def split : SplitData 437953 where
  t0 := Elkies28.K28Q048.datum123.translatedRoot
  t1 := Elkies28.K28Q048.datum124.translatedRoot
  t2 := Elkies28.K28Q048.datum125.translatedRoot
  exponent := Elkies28.K28Q048.datum123.exponent
  root0 := Elkies28.K28Q048.datum123.root
  root1 := Elkies28.K28Q048.datum124.root
  root2 := Elkies28.K28Q048.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36740, by decide⟩ ⟨36741, by decide⟩ ⟨36742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139778) = [(36740, 2), (36741, 2), (36742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum123 (mem183 Elkies28.K28Q048.datum123 hm0) ⟨36740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum124 (mem183 Elkies28.K28Q048.datum124 hm1) ⟨36741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum125 (mem183 Elkies28.K28Q048.datum125 hm2) ⟨36742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139778

namespace Row139779
local instance : Fact (Nat.Prime 437977) := ⟨Elkies28.K28Q048.datum127.prime⟩
noncomputable def split : SplitData 437977 where
  t0 := Elkies28.K28Q048.datum127.translatedRoot
  t1 := Elkies28.K28Q048.datum128.translatedRoot
  t2 := Elkies28.K28Q048.datum129.translatedRoot
  exponent := Elkies28.K28Q048.datum127.exponent
  root0 := Elkies28.K28Q048.datum127.root
  root1 := Elkies28.K28Q048.datum128.root
  root2 := Elkies28.K28Q048.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36744, by decide⟩ ⟨36745, by decide⟩ ⟨36746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139779) = [(36744, 2), (36745, 2), (36746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum127 (mem183 Elkies28.K28Q048.datum127 hm0) ⟨36744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum128 (mem183 Elkies28.K28Q048.datum128 hm1) ⟨36745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum129 (mem183 Elkies28.K28Q048.datum129 hm2) ⟨36746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139779

namespace Row139780
local instance : Fact (Nat.Prime 438169) := ⟨Elkies28.K28Q048.datum135.prime⟩
noncomputable def split : SplitData 438169 where
  t0 := Elkies28.K28Q048.datum135.translatedRoot
  t1 := Elkies28.K28Q048.datum136.translatedRoot
  t2 := Elkies28.K28Q048.datum137.translatedRoot
  exponent := Elkies28.K28Q048.datum135.exponent
  root0 := Elkies28.K28Q048.datum135.root
  root1 := Elkies28.K28Q048.datum136.root
  root2 := Elkies28.K28Q048.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36752, by decide⟩ ⟨36753, by decide⟩ ⟨36754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139780) = [(36752, 2), (36753, 2), (36754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum135 (mem183 Elkies28.K28Q048.datum135 hm0) ⟨36752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum136 (mem183 Elkies28.K28Q048.datum136 hm1) ⟨36753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum137 (mem183 Elkies28.K28Q048.datum137 hm2) ⟨36754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139780

namespace Row139781
local instance : Fact (Nat.Prime 438259) := ⟨Elkies28.K28Q048.datum140.prime⟩
noncomputable def split : SplitData 438259 where
  t0 := Elkies28.K28Q048.datum140.translatedRoot
  t1 := Elkies28.K28Q048.datum141.translatedRoot
  t2 := Elkies28.K28Q048.datum142.translatedRoot
  exponent := Elkies28.K28Q048.datum140.exponent
  root0 := Elkies28.K28Q048.datum140.root
  root1 := Elkies28.K28Q048.datum141.root
  root2 := Elkies28.K28Q048.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36757, by decide⟩ ⟨36758, by decide⟩ ⟨36759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139781) = [(36757, 2), (36758, 2), (36759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum140 (mem183 Elkies28.K28Q048.datum140 hm0) ⟨36757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum141 (mem183 Elkies28.K28Q048.datum141 hm1) ⟨36758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum142 (mem183 Elkies28.K28Q048.datum142 hm2) ⟨36759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139781

namespace Row139782
local instance : Fact (Nat.Prime 438401) := ⟨Elkies28.K28Q048.datum149.prime⟩
noncomputable def split : SplitData 438401 where
  t0 := Elkies28.K28Q048.datum149.translatedRoot
  t1 := Elkies28.K28Q048.datum150.translatedRoot
  t2 := Elkies28.K28Q048.datum151.translatedRoot
  exponent := Elkies28.K28Q048.datum149.exponent
  root0 := Elkies28.K28Q048.datum149.root
  root1 := Elkies28.K28Q048.datum150.root
  root2 := Elkies28.K28Q048.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36766, by decide⟩ ⟨36767, by decide⟩ ⟨36768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139782) = [(36766, 2), (36767, 2), (36768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum149 (mem183 Elkies28.K28Q048.datum149 hm0) ⟨36766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum150 (mem183 Elkies28.K28Q048.datum150 hm1) ⟨36767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum151 (mem183 Elkies28.K28Q048.datum151 hm2) ⟨36768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139782

namespace Row139783
local instance : Fact (Nat.Prime 438551) := ⟨Elkies28.K28Q048.datum157.prime⟩
noncomputable def split : SplitData 438551 where
  t0 := Elkies28.K28Q048.datum157.translatedRoot
  t1 := Elkies28.K28Q048.datum158.translatedRoot
  t2 := Elkies28.K28Q048.datum159.translatedRoot
  exponent := Elkies28.K28Q048.datum157.exponent
  root0 := Elkies28.K28Q048.datum157.root
  root1 := Elkies28.K28Q048.datum158.root
  root2 := Elkies28.K28Q048.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36774, by decide⟩ ⟨36775, by decide⟩ ⟨36776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139783) = [(36774, 2), (36775, 2), (36776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum157 (mem183 Elkies28.K28Q048.datum157 hm0) ⟨36774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum158 (mem183 Elkies28.K28Q048.datum158 hm1) ⟨36775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum159 (mem183 Elkies28.K28Q048.datum159 hm2) ⟨36776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139783

namespace Row139784
local instance : Fact (Nat.Prime 438667) := ⟨Elkies28.K28Q048.datum165.prime⟩
noncomputable def split : SplitData 438667 where
  t0 := Elkies28.K28Q048.datum165.translatedRoot
  t1 := Elkies28.K28Q048.datum166.translatedRoot
  t2 := Elkies28.K28Q048.datum167.translatedRoot
  exponent := Elkies28.K28Q048.datum165.exponent
  root0 := Elkies28.K28Q048.datum165.root
  root1 := Elkies28.K28Q048.datum166.root
  root2 := Elkies28.K28Q048.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36782, by decide⟩ ⟨36783, by decide⟩ ⟨36784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139784) = [(36782, 2), (36783, 2), (36784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum165 (mem183 Elkies28.K28Q048.datum165 hm0) ⟨36782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum166 (mem183 Elkies28.K28Q048.datum166 hm1) ⟨36783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum167 (mem183 Elkies28.K28Q048.datum167 hm2) ⟨36784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139784

namespace Row139785
local instance : Fact (Nat.Prime 438769) := ⟨Elkies28.K28Q048.datum172.prime⟩
noncomputable def split : SplitData 438769 where
  t0 := Elkies28.K28Q048.datum172.translatedRoot
  t1 := Elkies28.K28Q048.datum173.translatedRoot
  t2 := Elkies28.K28Q048.datum174.translatedRoot
  exponent := Elkies28.K28Q048.datum172.exponent
  root0 := Elkies28.K28Q048.datum172.root
  root1 := Elkies28.K28Q048.datum173.root
  root2 := Elkies28.K28Q048.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36789, by decide⟩ ⟨36790, by decide⟩ ⟨36791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139785) = [(36789, 2), (36790, 2), (36791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum172 (mem183 Elkies28.K28Q048.datum172 hm0) ⟨36789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum173 (mem183 Elkies28.K28Q048.datum173 hm1) ⟨36790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum174 (mem183 Elkies28.K28Q048.datum174 hm2) ⟨36791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139785

namespace Row139786
local instance : Fact (Nat.Prime 438793) := ⟨Elkies28.K28Q048.datum175.prime⟩
noncomputable def split : SplitData 438793 where
  t0 := Elkies28.K28Q048.datum175.translatedRoot
  t1 := Elkies28.K28Q048.datum176.translatedRoot
  t2 := Elkies28.K28Q048.datum177.translatedRoot
  exponent := Elkies28.K28Q048.datum175.exponent
  root0 := Elkies28.K28Q048.datum175.root
  root1 := Elkies28.K28Q048.datum176.root
  root2 := Elkies28.K28Q048.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36792, by decide⟩ ⟨36793, by decide⟩ ⟨36794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139786) = [(36792, 2), (36793, 2), (36794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum175 (mem183 Elkies28.K28Q048.datum175 hm0) ⟨36792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum176 (mem183 Elkies28.K28Q048.datum176 hm1) ⟨36793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum177 (mem183 Elkies28.K28Q048.datum177 hm2) ⟨36794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139786

namespace Row139787
local instance : Fact (Nat.Prime 438913) := ⟨Elkies28.K28Q048.datum182.prime⟩
noncomputable def split : SplitData 438913 where
  t0 := Elkies28.K28Q048.datum182.translatedRoot
  t1 := Elkies28.K28Q048.datum183.translatedRoot
  t2 := Elkies28.K28Q048.datum184.translatedRoot
  exponent := Elkies28.K28Q048.datum182.exponent
  root0 := Elkies28.K28Q048.datum182.root
  root1 := Elkies28.K28Q048.datum183.root
  root2 := Elkies28.K28Q048.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36799, by decide⟩ ⟨36800, by decide⟩ ⟨36801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139787) = [(36799, 2), (36800, 2), (36801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ Elkies28.K28C183.rawData := by simp [Elkies28.K28C183.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum182 (mem183 Elkies28.K28Q048.datum182 hm0) ⟨36799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum183 (mem184 Elkies28.K28Q048.datum183 hm1) ⟨36800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum184 (mem184 Elkies28.K28Q048.datum184 hm2) ⟨36801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139787

namespace Row139788
local instance : Fact (Nat.Prime 439253) := ⟨Elkies28.K28Q048.datum199.prime⟩
noncomputable def split : SplitData 439253 where
  t0 := Elkies28.K28Q048.datum199.translatedRoot
  t1 := Elkies28.K28Q048.datum200.translatedRoot
  t2 := Elkies28.K28Q048.datum201.translatedRoot
  exponent := Elkies28.K28Q048.datum199.exponent
  root0 := Elkies28.K28Q048.datum199.root
  root1 := Elkies28.K28Q048.datum200.root
  root2 := Elkies28.K28Q048.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36816, by decide⟩ ⟨36817, by decide⟩ ⟨36818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139788) = [(36816, 2), (36817, 2), (36818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum199 (mem184 Elkies28.K28Q048.datum199 hm0) ⟨36816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum200 (mem184 Elkies28.K28Q048.datum200 hm1) ⟨36817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum201 (mem184 Elkies28.K28Q048.datum201 hm2) ⟨36818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139788

namespace Row139789
local instance : Fact (Nat.Prime 439289) := ⟨Elkies28.K28Q048.datum202.prime⟩
noncomputable def split : SplitData 439289 where
  t0 := Elkies28.K28Q048.datum202.translatedRoot
  t1 := Elkies28.K28Q048.datum203.translatedRoot
  t2 := Elkies28.K28Q048.datum204.translatedRoot
  exponent := Elkies28.K28Q048.datum202.exponent
  root0 := Elkies28.K28Q048.datum202.root
  root1 := Elkies28.K28Q048.datum203.root
  root2 := Elkies28.K28Q048.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36819, by decide⟩ ⟨36820, by decide⟩ ⟨36821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139789) = [(36819, 2), (36820, 2), (36821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum202 (mem184 Elkies28.K28Q048.datum202 hm0) ⟨36819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum203 (mem184 Elkies28.K28Q048.datum203 hm1) ⟨36820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum204 (mem184 Elkies28.K28Q048.datum204 hm2) ⟨36821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139789

namespace Row139790
local instance : Fact (Nat.Prime 439349) := ⟨Elkies28.K28Q048.datum206.prime⟩
noncomputable def split : SplitData 439349 where
  t0 := Elkies28.K28Q048.datum206.translatedRoot
  t1 := Elkies28.K28Q048.datum207.translatedRoot
  t2 := Elkies28.K28Q048.datum208.translatedRoot
  exponent := Elkies28.K28Q048.datum206.exponent
  root0 := Elkies28.K28Q048.datum206.root
  root1 := Elkies28.K28Q048.datum207.root
  root2 := Elkies28.K28Q048.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36823, by decide⟩ ⟨36824, by decide⟩ ⟨36825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139790) = [(36823, 2), (36824, 2), (36825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum206 (mem184 Elkies28.K28Q048.datum206 hm0) ⟨36823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum207 (mem184 Elkies28.K28Q048.datum207 hm1) ⟨36824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum208 (mem184 Elkies28.K28Q048.datum208 hm2) ⟨36825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139790

namespace Row139791
local instance : Fact (Nat.Prime 439429) := ⟨Elkies28.K28Q048.datum213.prime⟩
noncomputable def split : SplitData 439429 where
  t0 := Elkies28.K28Q048.datum213.translatedRoot
  t1 := Elkies28.K28Q048.datum214.translatedRoot
  t2 := Elkies28.K28Q048.datum215.translatedRoot
  exponent := Elkies28.K28Q048.datum213.exponent
  root0 := Elkies28.K28Q048.datum213.root
  root1 := Elkies28.K28Q048.datum214.root
  root2 := Elkies28.K28Q048.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36830, by decide⟩ ⟨36831, by decide⟩ ⟨36832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139791) = [(36830, 2), (36831, 2), (36832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum213 (mem184 Elkies28.K28Q048.datum213 hm0) ⟨36830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum214 (mem184 Elkies28.K28Q048.datum214 hm1) ⟨36831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum215 (mem184 Elkies28.K28Q048.datum215 hm2) ⟨36832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139791

namespace Row139792
local instance : Fact (Nat.Prime 439459) := ⟨Elkies28.K28Q048.datum217.prime⟩
noncomputable def split : SplitData 439459 where
  t0 := Elkies28.K28Q048.datum217.translatedRoot
  t1 := Elkies28.K28Q048.datum218.translatedRoot
  t2 := Elkies28.K28Q048.datum219.translatedRoot
  exponent := Elkies28.K28Q048.datum217.exponent
  root0 := Elkies28.K28Q048.datum217.root
  root1 := Elkies28.K28Q048.datum218.root
  root2 := Elkies28.K28Q048.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36834, by decide⟩ ⟨36835, by decide⟩ ⟨36836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139792) = [(36834, 2), (36835, 2), (36836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum217 (mem184 Elkies28.K28Q048.datum217 hm0) ⟨36834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum218 (mem184 Elkies28.K28Q048.datum218 hm1) ⟨36835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum219 (mem184 Elkies28.K28Q048.datum219 hm2) ⟨36836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139792

namespace Row139793
local instance : Fact (Nat.Prime 439471) := ⟨Elkies28.K28Q048.datum221.prime⟩
noncomputable def split : SplitData 439471 where
  t0 := Elkies28.K28Q048.datum221.translatedRoot
  t1 := Elkies28.K28Q048.datum222.translatedRoot
  t2 := Elkies28.K28Q048.datum223.translatedRoot
  exponent := Elkies28.K28Q048.datum221.exponent
  root0 := Elkies28.K28Q048.datum221.root
  root1 := Elkies28.K28Q048.datum222.root
  root2 := Elkies28.K28Q048.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36838, by decide⟩ ⟨36839, by decide⟩ ⟨36840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139793) = [(36838, 2), (36839, 2), (36840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum221 (mem184 Elkies28.K28Q048.datum221 hm0) ⟨36838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum222 (mem184 Elkies28.K28Q048.datum222 hm1) ⟨36839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum223 (mem184 Elkies28.K28Q048.datum223 hm2) ⟨36840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139793

namespace Row139794
local instance : Fact (Nat.Prime 439559) := ⟨Elkies28.K28Q048.datum226.prime⟩
noncomputable def split : SplitData 439559 where
  t0 := Elkies28.K28Q048.datum226.translatedRoot
  t1 := Elkies28.K28Q048.datum227.translatedRoot
  t2 := Elkies28.K28Q048.datum228.translatedRoot
  exponent := Elkies28.K28Q048.datum226.exponent
  root0 := Elkies28.K28Q048.datum226.root
  root1 := Elkies28.K28Q048.datum227.root
  root2 := Elkies28.K28Q048.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36843, by decide⟩ ⟨36844, by decide⟩ ⟨36845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139794) = [(36843, 2), (36844, 2), (36845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum226 (mem184 Elkies28.K28Q048.datum226 hm0) ⟨36843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum227 (mem184 Elkies28.K28Q048.datum227 hm1) ⟨36844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum228 (mem184 Elkies28.K28Q048.datum228 hm2) ⟨36845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139794

namespace Row139795
local instance : Fact (Nat.Prime 439631) := ⟨Elkies28.K28Q048.datum233.prime⟩
noncomputable def split : SplitData 439631 where
  t0 := Elkies28.K28Q048.datum233.translatedRoot
  t1 := Elkies28.K28Q048.datum234.translatedRoot
  t2 := Elkies28.K28Q048.datum235.translatedRoot
  exponent := Elkies28.K28Q048.datum233.exponent
  root0 := Elkies28.K28Q048.datum233.root
  root1 := Elkies28.K28Q048.datum234.root
  root2 := Elkies28.K28Q048.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36850, by decide⟩ ⟨36851, by decide⟩ ⟨36852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139795) = [(36850, 2), (36851, 2), (36852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum233 (mem184 Elkies28.K28Q048.datum233 hm0) ⟨36850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum234 (mem184 Elkies28.K28Q048.datum234 hm1) ⟨36851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum235 (mem184 Elkies28.K28Q048.datum235 hm2) ⟨36852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139795

namespace Row139796
local instance : Fact (Nat.Prime 439639) := ⟨Elkies28.K28Q048.datum236.prime⟩
noncomputable def split : SplitData 439639 where
  t0 := Elkies28.K28Q048.datum236.translatedRoot
  t1 := Elkies28.K28Q048.datum237.translatedRoot
  t2 := Elkies28.K28Q048.datum238.translatedRoot
  exponent := Elkies28.K28Q048.datum236.exponent
  root0 := Elkies28.K28Q048.datum236.root
  root1 := Elkies28.K28Q048.datum237.root
  root2 := Elkies28.K28Q048.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36853, by decide⟩ ⟨36854, by decide⟩ ⟨36855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139796) = [(36853, 2), (36854, 2), (36855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum236 (mem184 Elkies28.K28Q048.datum236 hm0) ⟨36853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum237 (mem184 Elkies28.K28Q048.datum237 hm1) ⟨36854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum238 (mem184 Elkies28.K28Q048.datum238 hm2) ⟨36855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139796

namespace Row139797
local instance : Fact (Nat.Prime 439687) := ⟨Elkies28.K28Q048.datum240.prime⟩
noncomputable def split : SplitData 439687 where
  t0 := Elkies28.K28Q048.datum240.translatedRoot
  t1 := Elkies28.K28Q048.datum241.translatedRoot
  t2 := Elkies28.K28Q048.datum242.translatedRoot
  exponent := Elkies28.K28Q048.datum240.exponent
  root0 := Elkies28.K28Q048.datum240.root
  root1 := Elkies28.K28Q048.datum241.root
  root2 := Elkies28.K28Q048.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36857, by decide⟩ ⟨36858, by decide⟩ ⟨36859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139797) = [(36857, 2), (36858, 2), (36859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum240 (mem184 Elkies28.K28Q048.datum240 hm0) ⟨36857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum241 (mem184 Elkies28.K28Q048.datum241 hm1) ⟨36858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum242 (mem184 Elkies28.K28Q048.datum242 hm2) ⟨36859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139797

namespace Row139798
local instance : Fact (Nat.Prime 439763) := ⟨Elkies28.K28Q048.datum248.prime⟩
noncomputable def split : SplitData 439763 where
  t0 := Elkies28.K28Q048.datum248.translatedRoot
  t1 := Elkies28.K28Q048.datum249.translatedRoot
  t2 := Elkies28.K28Q048.datum250.translatedRoot
  exponent := Elkies28.K28Q048.datum248.exponent
  root0 := Elkies28.K28Q048.datum248.root
  root1 := Elkies28.K28Q048.datum249.root
  root2 := Elkies28.K28Q048.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36865, by decide⟩ ⟨36866, by decide⟩ ⟨36867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139798) = [(36865, 2), (36866, 2), (36867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum248 (mem184 Elkies28.K28Q048.datum248 hm0) ⟨36865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum249 (mem184 Elkies28.K28Q048.datum249 hm1) ⟨36866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum250 (mem184 Elkies28.K28Q048.datum250 hm2) ⟨36867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139798

namespace Row139799
local instance : Fact (Nat.Prime 439771) := ⟨Elkies28.K28Q048.datum251.prime⟩
noncomputable def split : SplitData 439771 where
  t0 := Elkies28.K28Q048.datum251.translatedRoot
  t1 := Elkies28.K28Q048.datum252.translatedRoot
  t2 := Elkies28.K28Q048.datum253.translatedRoot
  exponent := Elkies28.K28Q048.datum251.exponent
  root0 := Elkies28.K28Q048.datum251.root
  root1 := Elkies28.K28Q048.datum252.root
  root2 := Elkies28.K28Q048.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36868, by decide⟩ ⟨36869, by decide⟩ ⟨36870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139799) = [(36868, 2), (36869, 2), (36870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum251 (mem184 Elkies28.K28Q048.datum251 hm0) ⟨36868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum252 (mem184 Elkies28.K28Q048.datum252 hm1) ⟨36869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum253 (mem184 Elkies28.K28Q048.datum253 hm2) ⟨36870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139799

namespace Row139800
local instance : Fact (Nat.Prime 439853) := ⟨Elkies28.K28Q048.datum256.prime⟩
noncomputable def split : SplitData 439853 where
  t0 := Elkies28.K28Q048.datum256.translatedRoot
  t1 := Elkies28.K28Q048.datum257.translatedRoot
  t2 := Elkies28.K28Q048.datum258.translatedRoot
  exponent := Elkies28.K28Q048.datum256.exponent
  root0 := Elkies28.K28Q048.datum256.root
  root1 := Elkies28.K28Q048.datum257.root
  root2 := Elkies28.K28Q048.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36873, by decide⟩ ⟨36874, by decide⟩ ⟨36875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139800) = [(36873, 2), (36874, 2), (36875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum256 (mem184 Elkies28.K28Q048.datum256 hm0) ⟨36873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum257 (mem184 Elkies28.K28Q048.datum257 hm1) ⟨36874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum258 (mem184 Elkies28.K28Q048.datum258 hm2) ⟨36875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139800

namespace Row139801
local instance : Fact (Nat.Prime 439949) := ⟨Elkies28.K28Q048.datum261.prime⟩
noncomputable def split : SplitData 439949 where
  t0 := Elkies28.K28Q048.datum261.translatedRoot
  t1 := Elkies28.K28Q048.datum262.translatedRoot
  t2 := Elkies28.K28Q048.datum263.translatedRoot
  exponent := Elkies28.K28Q048.datum261.exponent
  root0 := Elkies28.K28Q048.datum261.root
  root1 := Elkies28.K28Q048.datum262.root
  root2 := Elkies28.K28Q048.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36878, by decide⟩ ⟨36879, by decide⟩ ⟨36880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139801) = [(36878, 2), (36879, 2), (36880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum261 (mem184 Elkies28.K28Q048.datum261 hm0) ⟨36878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum262 (mem184 Elkies28.K28Q048.datum262 hm1) ⟨36879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum263 (mem184 Elkies28.K28Q048.datum263 hm2) ⟨36880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139801

namespace Row139802
local instance : Fact (Nat.Prime 439973) := ⟨Elkies28.K28Q048.datum265.prime⟩
noncomputable def split : SplitData 439973 where
  t0 := Elkies28.K28Q048.datum265.translatedRoot
  t1 := Elkies28.K28Q048.datum266.translatedRoot
  t2 := Elkies28.K28Q048.datum267.translatedRoot
  exponent := Elkies28.K28Q048.datum265.exponent
  root0 := Elkies28.K28Q048.datum265.root
  root1 := Elkies28.K28Q048.datum266.root
  root2 := Elkies28.K28Q048.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36882, by decide⟩ ⟨36883, by decide⟩ ⟨36884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139802) = [(36882, 2), (36883, 2), (36884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum265 (mem184 Elkies28.K28Q048.datum265 hm0) ⟨36882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum266 (mem184 Elkies28.K28Q048.datum266 hm1) ⟨36883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum267 (mem184 Elkies28.K28Q048.datum267 hm2) ⟨36884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139802

namespace Row139803
local instance : Fact (Nat.Prime 439981) := ⟨Elkies28.K28Q048.datum268.prime⟩
noncomputable def split : SplitData 439981 where
  t0 := Elkies28.K28Q048.datum268.translatedRoot
  t1 := Elkies28.K28Q048.datum269.translatedRoot
  t2 := Elkies28.K28Q048.datum270.translatedRoot
  exponent := Elkies28.K28Q048.datum268.exponent
  root0 := Elkies28.K28Q048.datum268.root
  root1 := Elkies28.K28Q048.datum269.root
  root2 := Elkies28.K28Q048.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36885, by decide⟩ ⟨36886, by decide⟩ ⟨36887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139803) = [(36885, 2), (36886, 2), (36887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum268 (mem184 Elkies28.K28Q048.datum268 hm0) ⟨36885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum269 (mem184 Elkies28.K28Q048.datum269 hm1) ⟨36886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum270 (mem184 Elkies28.K28Q048.datum270 hm2) ⟨36887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139803

namespace Row139804
local instance : Fact (Nat.Prime 440023) := ⟨Elkies28.K28Q048.datum272.prime⟩
noncomputable def split : SplitData 440023 where
  t0 := Elkies28.K28Q048.datum272.translatedRoot
  t1 := Elkies28.K28Q048.datum273.translatedRoot
  t2 := Elkies28.K28Q048.datum274.translatedRoot
  exponent := Elkies28.K28Q048.datum272.exponent
  root0 := Elkies28.K28Q048.datum272.root
  root1 := Elkies28.K28Q048.datum273.root
  root2 := Elkies28.K28Q048.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36889, by decide⟩ ⟨36890, by decide⟩ ⟨36891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139804) = [(36889, 2), (36890, 2), (36891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum272 (mem184 Elkies28.K28Q048.datum272 hm0) ⟨36889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum273 (mem184 Elkies28.K28Q048.datum273 hm1) ⟨36890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum274 (mem184 Elkies28.K28Q048.datum274 hm2) ⟨36891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139804

namespace Row139805
local instance : Fact (Nat.Prime 440159) := ⟨Elkies28.K28Q048.datum276.prime⟩
noncomputable def split : SplitData 440159 where
  t0 := Elkies28.K28Q048.datum276.translatedRoot
  t1 := Elkies28.K28Q048.datum277.translatedRoot
  t2 := Elkies28.K28Q048.datum278.translatedRoot
  exponent := Elkies28.K28Q048.datum276.exponent
  root0 := Elkies28.K28Q048.datum276.root
  root1 := Elkies28.K28Q048.datum277.root
  root2 := Elkies28.K28Q048.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36893, by decide⟩ ⟨36894, by decide⟩ ⟨36895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139805) = [(36893, 2), (36894, 2), (36895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum276 (mem184 Elkies28.K28Q048.datum276 hm0) ⟨36893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum277 (mem184 Elkies28.K28Q048.datum277 hm1) ⟨36894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum278 (mem184 Elkies28.K28Q048.datum278 hm2) ⟨36895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139805

namespace Row139806
local instance : Fact (Nat.Prime 440227) := ⟨Elkies28.K28Q048.datum282.prime⟩
noncomputable def split : SplitData 440227 where
  t0 := Elkies28.K28Q048.datum282.translatedRoot
  t1 := Elkies28.K28Q048.datum283.translatedRoot
  t2 := Elkies28.K28Q048.datum284.translatedRoot
  exponent := Elkies28.K28Q048.datum282.exponent
  root0 := Elkies28.K28Q048.datum282.root
  root1 := Elkies28.K28Q048.datum283.root
  root2 := Elkies28.K28Q048.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36899, by decide⟩ ⟨36900, by decide⟩ ⟨36901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139806) = [(36899, 2), (36900, 2), (36901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum282 (mem184 Elkies28.K28Q048.datum282 hm0) ⟨36899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum283 (mem184 Elkies28.K28Q048.datum283 hm1) ⟨36900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum284 (mem184 Elkies28.K28Q048.datum284 hm2) ⟨36901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139806

namespace Row139807
local instance : Fact (Nat.Prime 440389) := ⟨Elkies28.K28Q048.datum291.prime⟩
noncomputable def split : SplitData 440389 where
  t0 := Elkies28.K28Q048.datum291.translatedRoot
  t1 := Elkies28.K28Q048.datum292.translatedRoot
  t2 := Elkies28.K28Q048.datum293.translatedRoot
  exponent := Elkies28.K28Q048.datum291.exponent
  root0 := Elkies28.K28Q048.datum291.root
  root1 := Elkies28.K28Q048.datum292.root
  root2 := Elkies28.K28Q048.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36908, by decide⟩ ⟨36909, by decide⟩ ⟨36910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139807) = [(36908, 2), (36909, 2), (36910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum291 (mem184 Elkies28.K28Q048.datum291 hm0) ⟨36908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum292 (mem184 Elkies28.K28Q048.datum292 hm1) ⟨36909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum293 (mem184 Elkies28.K28Q048.datum293 hm2) ⟨36910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139807

namespace Row139808
local instance : Fact (Nat.Prime 440507) := ⟨Elkies28.K28Q048.datum298.prime⟩
noncomputable def split : SplitData 440507 where
  t0 := Elkies28.K28Q048.datum298.translatedRoot
  t1 := Elkies28.K28Q048.datum299.translatedRoot
  t2 := Elkies28.K28Q048.datum300.translatedRoot
  exponent := Elkies28.K28Q048.datum298.exponent
  root0 := Elkies28.K28Q048.datum298.root
  root1 := Elkies28.K28Q048.datum299.root
  root2 := Elkies28.K28Q048.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36915, by decide⟩ ⟨36916, by decide⟩ ⟨36917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139808) = [(36915, 2), (36916, 2), (36917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum298 (mem184 Elkies28.K28Q048.datum298 hm0) ⟨36915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum299 (mem184 Elkies28.K28Q048.datum299 hm1) ⟨36916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum300 (mem184 Elkies28.K28Q048.datum300 hm2) ⟨36917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139808

namespace Row139809
local instance : Fact (Nat.Prime 440651) := ⟨Elkies28.K28Q048.datum306.prime⟩
noncomputable def split : SplitData 440651 where
  t0 := Elkies28.K28Q048.datum306.translatedRoot
  t1 := Elkies28.K28Q048.datum307.translatedRoot
  t2 := Elkies28.K28Q048.datum308.translatedRoot
  exponent := Elkies28.K28Q048.datum306.exponent
  root0 := Elkies28.K28Q048.datum306.root
  root1 := Elkies28.K28Q048.datum307.root
  root2 := Elkies28.K28Q048.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36923, by decide⟩ ⟨36924, by decide⟩ ⟨36925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139809) = [(36923, 2), (36924, 2), (36925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum306 (mem184 Elkies28.K28Q048.datum306 hm0) ⟨36923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum307 (mem184 Elkies28.K28Q048.datum307 hm1) ⟨36924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum308 (mem184 Elkies28.K28Q048.datum308 hm2) ⟨36925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139809

namespace Row139810
local instance : Fact (Nat.Prime 440681) := ⟨Elkies28.K28Q048.datum311.prime⟩
noncomputable def split : SplitData 440681 where
  t0 := Elkies28.K28Q048.datum311.translatedRoot
  t1 := Elkies28.K28Q048.datum312.translatedRoot
  t2 := Elkies28.K28Q048.datum313.translatedRoot
  exponent := Elkies28.K28Q048.datum311.exponent
  root0 := Elkies28.K28Q048.datum311.root
  root1 := Elkies28.K28Q048.datum312.root
  root2 := Elkies28.K28Q048.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36928, by decide⟩ ⟨36929, by decide⟩ ⟨36930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139810) = [(36928, 2), (36929, 2), (36930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum311 (mem184 Elkies28.K28Q048.datum311 hm0) ⟨36928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum312 (mem184 Elkies28.K28Q048.datum312 hm1) ⟨36929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum313 (mem184 Elkies28.K28Q048.datum313 hm2) ⟨36930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139810

namespace Row139811
local instance : Fact (Nat.Prime 440939) := ⟨Elkies28.K28Q048.datum321.prime⟩
noncomputable def split : SplitData 440939 where
  t0 := Elkies28.K28Q048.datum321.translatedRoot
  t1 := Elkies28.K28Q048.datum322.translatedRoot
  t2 := Elkies28.K28Q048.datum323.translatedRoot
  exponent := Elkies28.K28Q048.datum321.exponent
  root0 := Elkies28.K28Q048.datum321.root
  root1 := Elkies28.K28Q048.datum322.root
  root2 := Elkies28.K28Q048.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36938, by decide⟩ ⟨36939, by decide⟩ ⟨36940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139811) = [(36938, 2), (36939, 2), (36940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum321 (mem184 Elkies28.K28Q048.datum321 hm0) ⟨36938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum322 (mem184 Elkies28.K28Q048.datum322 hm1) ⟨36939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum323 (mem184 Elkies28.K28Q048.datum323 hm2) ⟨36940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139811

namespace Row139812
local instance : Fact (Nat.Prime 440941) := ⟨Elkies28.K28Q048.datum324.prime⟩
noncomputable def split : SplitData 440941 where
  t0 := Elkies28.K28Q048.datum324.translatedRoot
  t1 := Elkies28.K28Q048.datum325.translatedRoot
  t2 := Elkies28.K28Q048.datum326.translatedRoot
  exponent := Elkies28.K28Q048.datum324.exponent
  root0 := Elkies28.K28Q048.datum324.root
  root1 := Elkies28.K28Q048.datum325.root
  root2 := Elkies28.K28Q048.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36941, by decide⟩ ⟨36942, by decide⟩ ⟨36943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139812) = [(36941, 2), (36942, 2), (36943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum324 (mem184 Elkies28.K28Q048.datum324 hm0) ⟨36941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum325 (mem184 Elkies28.K28Q048.datum325 hm1) ⟨36942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum326 (mem184 Elkies28.K28Q048.datum326 hm2) ⟨36943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139812

namespace Row139813
local instance : Fact (Nat.Prime 440953) := ⟨Elkies28.K28Q048.datum327.prime⟩
noncomputable def split : SplitData 440953 where
  t0 := Elkies28.K28Q048.datum327.translatedRoot
  t1 := Elkies28.K28Q048.datum328.translatedRoot
  t2 := Elkies28.K28Q048.datum329.translatedRoot
  exponent := Elkies28.K28Q048.datum327.exponent
  root0 := Elkies28.K28Q048.datum327.root
  root1 := Elkies28.K28Q048.datum328.root
  root2 := Elkies28.K28Q048.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36944, by decide⟩ ⟨36945, by decide⟩ ⟨36946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139813) = [(36944, 2), (36945, 2), (36946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum327 (mem184 Elkies28.K28Q048.datum327 hm0) ⟨36944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum328 (mem184 Elkies28.K28Q048.datum328 hm1) ⟨36945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum329 (mem184 Elkies28.K28Q048.datum329 hm2) ⟨36946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139813

namespace Row139814
local instance : Fact (Nat.Prime 440989) := ⟨Elkies28.K28Q048.datum332.prime⟩
noncomputable def split : SplitData 440989 where
  t0 := Elkies28.K28Q048.datum332.translatedRoot
  t1 := Elkies28.K28Q048.datum333.translatedRoot
  t2 := Elkies28.K28Q048.datum334.translatedRoot
  exponent := Elkies28.K28Q048.datum332.exponent
  root0 := Elkies28.K28Q048.datum332.root
  root1 := Elkies28.K28Q048.datum333.root
  root2 := Elkies28.K28Q048.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36949, by decide⟩ ⟨36950, by decide⟩ ⟨36951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139814) = [(36949, 2), (36950, 2), (36951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum332 (mem184 Elkies28.K28Q048.datum332 hm0) ⟨36949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum333 (mem184 Elkies28.K28Q048.datum333 hm1) ⟨36950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum334 (mem184 Elkies28.K28Q048.datum334 hm2) ⟨36951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139814

namespace Row139815
local instance : Fact (Nat.Prime 441053) := ⟨Elkies28.K28Q048.datum338.prime⟩
noncomputable def split : SplitData 441053 where
  t0 := Elkies28.K28Q048.datum338.translatedRoot
  t1 := Elkies28.K28Q048.datum339.translatedRoot
  t2 := Elkies28.K28Q048.datum340.translatedRoot
  exponent := Elkies28.K28Q048.datum338.exponent
  root0 := Elkies28.K28Q048.datum338.root
  root1 := Elkies28.K28Q048.datum339.root
  root2 := Elkies28.K28Q048.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36955, by decide⟩ ⟨36956, by decide⟩ ⟨36957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139815) = [(36955, 2), (36956, 2), (36957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum338 (mem184 Elkies28.K28Q048.datum338 hm0) ⟨36955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum339 (mem184 Elkies28.K28Q048.datum339 hm1) ⟨36956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum340 (mem184 Elkies28.K28Q048.datum340 hm2) ⟨36957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139815

namespace Row139816
local instance : Fact (Nat.Prime 441101) := ⟨Elkies28.K28Q048.datum342.prime⟩
noncomputable def split : SplitData 441101 where
  t0 := Elkies28.K28Q048.datum342.translatedRoot
  t1 := Elkies28.K28Q048.datum343.translatedRoot
  t2 := Elkies28.K28Q048.datum344.translatedRoot
  exponent := Elkies28.K28Q048.datum342.exponent
  root0 := Elkies28.K28Q048.datum342.root
  root1 := Elkies28.K28Q048.datum343.root
  root2 := Elkies28.K28Q048.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36959, by decide⟩ ⟨36960, by decide⟩ ⟨36961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139816) = [(36959, 2), (36960, 2), (36961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum342 (mem184 Elkies28.K28Q048.datum342 hm0) ⟨36959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum343 (mem184 Elkies28.K28Q048.datum343 hm1) ⟨36960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum344 (mem184 Elkies28.K28Q048.datum344 hm2) ⟨36961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139816

namespace Row139817
local instance : Fact (Nat.Prime 441121) := ⟨Elkies28.K28Q048.datum346.prime⟩
noncomputable def split : SplitData 441121 where
  t0 := Elkies28.K28Q048.datum346.translatedRoot
  t1 := Elkies28.K28Q048.datum347.translatedRoot
  t2 := Elkies28.K28Q048.datum348.translatedRoot
  exponent := Elkies28.K28Q048.datum346.exponent
  root0 := Elkies28.K28Q048.datum346.root
  root1 := Elkies28.K28Q048.datum347.root
  root2 := Elkies28.K28Q048.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36963, by decide⟩ ⟨36964, by decide⟩ ⟨36965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139817) = [(36963, 2), (36964, 2), (36965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum346 (mem184 Elkies28.K28Q048.datum346 hm0) ⟨36963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum347 (mem184 Elkies28.K28Q048.datum347 hm1) ⟨36964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum348 (mem184 Elkies28.K28Q048.datum348 hm2) ⟨36965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139817

namespace Row139818
local instance : Fact (Nat.Prime 441179) := ⟨Elkies28.K28Q048.datum350.prime⟩
noncomputable def split : SplitData 441179 where
  t0 := Elkies28.K28Q048.datum350.translatedRoot
  t1 := Elkies28.K28Q048.datum351.translatedRoot
  t2 := Elkies28.K28Q048.datum352.translatedRoot
  exponent := Elkies28.K28Q048.datum350.exponent
  root0 := Elkies28.K28Q048.datum350.root
  root1 := Elkies28.K28Q048.datum351.root
  root2 := Elkies28.K28Q048.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36967, by decide⟩ ⟨36968, by decide⟩ ⟨36969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139818) = [(36967, 2), (36968, 2), (36969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum350 (mem184 Elkies28.K28Q048.datum350 hm0) ⟨36967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum351 (mem184 Elkies28.K28Q048.datum351 hm1) ⟨36968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum352 (mem184 Elkies28.K28Q048.datum352 hm2) ⟨36969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139818

namespace Row139819
local instance : Fact (Nat.Prime 441361) := ⟨Elkies28.K28Q048.datum359.prime⟩
noncomputable def split : SplitData 441361 where
  t0 := Elkies28.K28Q048.datum359.translatedRoot
  t1 := Elkies28.K28Q048.datum360.translatedRoot
  t2 := Elkies28.K28Q048.datum361.translatedRoot
  exponent := Elkies28.K28Q048.datum359.exponent
  root0 := Elkies28.K28Q048.datum359.root
  root1 := Elkies28.K28Q048.datum360.root
  root2 := Elkies28.K28Q048.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36976, by decide⟩ ⟨36977, by decide⟩ ⟨36978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139819) = [(36976, 2), (36977, 2), (36978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum359 (mem184 Elkies28.K28Q048.datum359 hm0) ⟨36976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum360 (mem184 Elkies28.K28Q048.datum360 hm1) ⟨36977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum361 (mem184 Elkies28.K28Q048.datum361 hm2) ⟨36978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139819

namespace Row139820
local instance : Fact (Nat.Prime 441647) := ⟨Elkies28.K28Q048.datum376.prime⟩
noncomputable def split : SplitData 441647 where
  t0 := Elkies28.K28Q048.datum376.translatedRoot
  t1 := Elkies28.K28Q048.datum377.translatedRoot
  t2 := Elkies28.K28Q048.datum378.translatedRoot
  exponent := Elkies28.K28Q048.datum376.exponent
  root0 := Elkies28.K28Q048.datum376.root
  root1 := Elkies28.K28Q048.datum377.root
  root2 := Elkies28.K28Q048.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36993, by decide⟩ ⟨36994, by decide⟩ ⟨36995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139820) = [(36993, 2), (36994, 2), (36995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ Elkies28.K28C184.rawData := by simp [Elkies28.K28C184.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum376 (mem184 Elkies28.K28Q048.datum376 hm0) ⟨36993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum377 (mem184 Elkies28.K28Q048.datum377 hm1) ⟨36994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum378 (mem184 Elkies28.K28Q048.datum378 hm2) ⟨36995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139820

namespace Row139821
local instance : Fact (Nat.Prime 441811) := ⟨Elkies28.K28Q048.datum384.prime⟩
noncomputable def split : SplitData 441811 where
  t0 := Elkies28.K28Q048.datum384.translatedRoot
  t1 := Elkies28.K28Q048.datum385.translatedRoot
  t2 := Elkies28.K28Q048.datum386.translatedRoot
  exponent := Elkies28.K28Q048.datum384.exponent
  root0 := Elkies28.K28Q048.datum384.root
  root1 := Elkies28.K28Q048.datum385.root
  root2 := Elkies28.K28Q048.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37001, by decide⟩ ⟨37002, by decide⟩ ⟨37003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139821) = [(37001, 2), (37002, 2), (37003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum384 (mem185 Elkies28.K28Q048.datum384 hm0) ⟨37001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum385 (mem185 Elkies28.K28Q048.datum385 hm1) ⟨37002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum386 (mem185 Elkies28.K28Q048.datum386 hm2) ⟨37003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139821

namespace Row139822
local instance : Fact (Nat.Prime 441841) := ⟨Elkies28.K28Q048.datum388.prime⟩
noncomputable def split : SplitData 441841 where
  t0 := Elkies28.K28Q048.datum388.translatedRoot
  t1 := Elkies28.K28Q048.datum389.translatedRoot
  t2 := Elkies28.K28Q048.datum390.translatedRoot
  exponent := Elkies28.K28Q048.datum388.exponent
  root0 := Elkies28.K28Q048.datum388.root
  root1 := Elkies28.K28Q048.datum389.root
  root2 := Elkies28.K28Q048.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37005, by decide⟩ ⟨37006, by decide⟩ ⟨37007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139822) = [(37005, 2), (37006, 2), (37007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum388 (mem185 Elkies28.K28Q048.datum388 hm0) ⟨37005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum389 (mem185 Elkies28.K28Q048.datum389 hm1) ⟨37006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum390 (mem185 Elkies28.K28Q048.datum390 hm2) ⟨37007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139822

namespace Row139823
local instance : Fact (Nat.Prime 441907) := ⟨Elkies28.K28Q048.datum392.prime⟩
noncomputable def split : SplitData 441907 where
  t0 := Elkies28.K28Q048.datum392.translatedRoot
  t1 := Elkies28.K28Q048.datum393.translatedRoot
  t2 := Elkies28.K28Q048.datum394.translatedRoot
  exponent := Elkies28.K28Q048.datum392.exponent
  root0 := Elkies28.K28Q048.datum392.root
  root1 := Elkies28.K28Q048.datum393.root
  root2 := Elkies28.K28Q048.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37009, by decide⟩ ⟨37010, by decide⟩ ⟨37011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139823) = [(37009, 2), (37010, 2), (37011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum392 (mem185 Elkies28.K28Q048.datum392 hm0) ⟨37009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum393 (mem185 Elkies28.K28Q048.datum393 hm1) ⟨37010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum394 (mem185 Elkies28.K28Q048.datum394 hm2) ⟨37011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139823

namespace Row139824
local instance : Fact (Nat.Prime 441937) := ⟨Elkies28.K28Q048.datum396.prime⟩
noncomputable def split : SplitData 441937 where
  t0 := Elkies28.K28Q048.datum396.translatedRoot
  t1 := Elkies28.K28Q048.datum397.translatedRoot
  t2 := Elkies28.K28Q048.datum398.translatedRoot
  exponent := Elkies28.K28Q048.datum396.exponent
  root0 := Elkies28.K28Q048.datum396.root
  root1 := Elkies28.K28Q048.datum397.root
  root2 := Elkies28.K28Q048.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37013, by decide⟩ ⟨37014, by decide⟩ ⟨37015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139824) = [(37013, 2), (37014, 2), (37015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q048.datum396 (mem185 Elkies28.K28Q048.datum396 hm0) ⟨37013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum397 (mem185 Elkies28.K28Q048.datum397 hm1) ⟨37014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q048.datum398 (mem185 Elkies28.K28Q048.datum398 hm2) ⟨37015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139824

namespace Row139825
local instance : Fact (Nat.Prime 442003) := ⟨Elkies28.K28Q049.datum001.prime⟩
noncomputable def split : SplitData 442003 where
  t0 := Elkies28.K28Q049.datum001.translatedRoot
  t1 := Elkies28.K28Q049.datum002.translatedRoot
  t2 := Elkies28.K28Q049.datum003.translatedRoot
  exponent := Elkies28.K28Q049.datum001.exponent
  root0 := Elkies28.K28Q049.datum001.root
  root1 := Elkies28.K28Q049.datum002.root
  root2 := Elkies28.K28Q049.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37018, by decide⟩ ⟨37019, by decide⟩ ⟨37020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139825) = [(37018, 2), (37019, 2), (37020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum001 (mem185 Elkies28.K28Q049.datum001 hm0) ⟨37018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum002 (mem185 Elkies28.K28Q049.datum002 hm1) ⟨37019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum003 (mem185 Elkies28.K28Q049.datum003 hm2) ⟨37020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139825

namespace Row139826
local instance : Fact (Nat.Prime 442007) := ⟨Elkies28.K28Q049.datum004.prime⟩
noncomputable def split : SplitData 442007 where
  t0 := Elkies28.K28Q049.datum004.translatedRoot
  t1 := Elkies28.K28Q049.datum005.translatedRoot
  t2 := Elkies28.K28Q049.datum006.translatedRoot
  exponent := Elkies28.K28Q049.datum004.exponent
  root0 := Elkies28.K28Q049.datum004.root
  root1 := Elkies28.K28Q049.datum005.root
  root2 := Elkies28.K28Q049.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37021, by decide⟩ ⟨37022, by decide⟩ ⟨37023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139826) = [(37021, 2), (37022, 2), (37023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum004 (mem185 Elkies28.K28Q049.datum004 hm0) ⟨37021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum005 (mem185 Elkies28.K28Q049.datum005 hm1) ⟨37022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum006 (mem185 Elkies28.K28Q049.datum006 hm2) ⟨37023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139826

namespace Row139827
local instance : Fact (Nat.Prime 442033) := ⟨Elkies28.K28Q049.datum009.prime⟩
noncomputable def split : SplitData 442033 where
  t0 := Elkies28.K28Q049.datum009.translatedRoot
  t1 := Elkies28.K28Q049.datum010.translatedRoot
  t2 := Elkies28.K28Q049.datum011.translatedRoot
  exponent := Elkies28.K28Q049.datum009.exponent
  root0 := Elkies28.K28Q049.datum009.root
  root1 := Elkies28.K28Q049.datum010.root
  root2 := Elkies28.K28Q049.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37026, by decide⟩ ⟨37027, by decide⟩ ⟨37028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139827) = [(37026, 2), (37027, 2), (37028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum009 (mem185 Elkies28.K28Q049.datum009 hm0) ⟨37026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum010 (mem185 Elkies28.K28Q049.datum010 hm1) ⟨37027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum011 (mem185 Elkies28.K28Q049.datum011 hm2) ⟨37028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139827

namespace Row139828
local instance : Fact (Nat.Prime 442109) := ⟨Elkies28.K28Q049.datum013.prime⟩
noncomputable def split : SplitData 442109 where
  t0 := Elkies28.K28Q049.datum013.translatedRoot
  t1 := Elkies28.K28Q049.datum014.translatedRoot
  t2 := Elkies28.K28Q049.datum015.translatedRoot
  exponent := Elkies28.K28Q049.datum013.exponent
  root0 := Elkies28.K28Q049.datum013.root
  root1 := Elkies28.K28Q049.datum014.root
  root2 := Elkies28.K28Q049.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37030, by decide⟩ ⟨37031, by decide⟩ ⟨37032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139828) = [(37030, 2), (37031, 2), (37032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum013 (mem185 Elkies28.K28Q049.datum013 hm0) ⟨37030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum014 (mem185 Elkies28.K28Q049.datum014 hm1) ⟨37031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum015 (mem185 Elkies28.K28Q049.datum015 hm2) ⟨37032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139828

namespace Row139829
local instance : Fact (Nat.Prime 442121) := ⟨Elkies28.K28Q049.datum016.prime⟩
noncomputable def split : SplitData 442121 where
  t0 := Elkies28.K28Q049.datum016.translatedRoot
  t1 := Elkies28.K28Q049.datum017.translatedRoot
  t2 := Elkies28.K28Q049.datum018.translatedRoot
  exponent := Elkies28.K28Q049.datum016.exponent
  root0 := Elkies28.K28Q049.datum016.root
  root1 := Elkies28.K28Q049.datum017.root
  root2 := Elkies28.K28Q049.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37033, by decide⟩ ⟨37034, by decide⟩ ⟨37035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139829) = [(37033, 2), (37034, 2), (37035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum016 (mem185 Elkies28.K28Q049.datum016 hm0) ⟨37033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum017 (mem185 Elkies28.K28Q049.datum017 hm1) ⟨37034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum018 (mem185 Elkies28.K28Q049.datum018 hm2) ⟨37035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139829

namespace Row139830
local instance : Fact (Nat.Prime 442181) := ⟨Elkies28.K28Q049.datum023.prime⟩
noncomputable def split : SplitData 442181 where
  t0 := Elkies28.K28Q049.datum023.translatedRoot
  t1 := Elkies28.K28Q049.datum024.translatedRoot
  t2 := Elkies28.K28Q049.datum025.translatedRoot
  exponent := Elkies28.K28Q049.datum023.exponent
  root0 := Elkies28.K28Q049.datum023.root
  root1 := Elkies28.K28Q049.datum024.root
  root2 := Elkies28.K28Q049.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37040, by decide⟩ ⟨37041, by decide⟩ ⟨37042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139830) = [(37040, 2), (37041, 2), (37042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum023 (mem185 Elkies28.K28Q049.datum023 hm0) ⟨37040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum024 (mem185 Elkies28.K28Q049.datum024 hm1) ⟨37041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum025 (mem185 Elkies28.K28Q049.datum025 hm2) ⟨37042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139830

namespace Row139831
local instance : Fact (Nat.Prime 442439) := ⟨Elkies28.K28Q049.datum037.prime⟩
noncomputable def split : SplitData 442439 where
  t0 := Elkies28.K28Q049.datum037.translatedRoot
  t1 := Elkies28.K28Q049.datum038.translatedRoot
  t2 := Elkies28.K28Q049.datum039.translatedRoot
  exponent := Elkies28.K28Q049.datum037.exponent
  root0 := Elkies28.K28Q049.datum037.root
  root1 := Elkies28.K28Q049.datum038.root
  root2 := Elkies28.K28Q049.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37054, by decide⟩ ⟨37055, by decide⟩ ⟨37056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139831) = [(37054, 2), (37055, 2), (37056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum037 (mem185 Elkies28.K28Q049.datum037 hm0) ⟨37054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum038 (mem185 Elkies28.K28Q049.datum038 hm1) ⟨37055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum039 (mem185 Elkies28.K28Q049.datum039 hm2) ⟨37056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139831

namespace Row139832
local instance : Fact (Nat.Prime 442499) := ⟨Elkies28.K28Q049.datum043.prime⟩
noncomputable def split : SplitData 442499 where
  t0 := Elkies28.K28Q049.datum043.translatedRoot
  t1 := Elkies28.K28Q049.datum044.translatedRoot
  t2 := Elkies28.K28Q049.datum045.translatedRoot
  exponent := Elkies28.K28Q049.datum043.exponent
  root0 := Elkies28.K28Q049.datum043.root
  root1 := Elkies28.K28Q049.datum044.root
  root2 := Elkies28.K28Q049.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37060, by decide⟩ ⟨37061, by decide⟩ ⟨37062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139832) = [(37060, 2), (37061, 2), (37062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum043 (mem185 Elkies28.K28Q049.datum043 hm0) ⟨37060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum044 (mem185 Elkies28.K28Q049.datum044 hm1) ⟨37061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum045 (mem185 Elkies28.K28Q049.datum045 hm2) ⟨37062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139832

namespace Row139833
local instance : Fact (Nat.Prime 442601) := ⟨Elkies28.K28Q049.datum051.prime⟩
noncomputable def split : SplitData 442601 where
  t0 := Elkies28.K28Q049.datum051.translatedRoot
  t1 := Elkies28.K28Q049.datum052.translatedRoot
  t2 := Elkies28.K28Q049.datum053.translatedRoot
  exponent := Elkies28.K28Q049.datum051.exponent
  root0 := Elkies28.K28Q049.datum051.root
  root1 := Elkies28.K28Q049.datum052.root
  root2 := Elkies28.K28Q049.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37068, by decide⟩ ⟨37069, by decide⟩ ⟨37070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139833) = [(37068, 2), (37069, 2), (37070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum051 (mem185 Elkies28.K28Q049.datum051 hm0) ⟨37068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum052 (mem185 Elkies28.K28Q049.datum052 hm1) ⟨37069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum053 (mem185 Elkies28.K28Q049.datum053 hm2) ⟨37070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139833

namespace Row139834
local instance : Fact (Nat.Prime 442609) := ⟨Elkies28.K28Q049.datum054.prime⟩
noncomputable def split : SplitData 442609 where
  t0 := Elkies28.K28Q049.datum054.translatedRoot
  t1 := Elkies28.K28Q049.datum055.translatedRoot
  t2 := Elkies28.K28Q049.datum056.translatedRoot
  exponent := Elkies28.K28Q049.datum054.exponent
  root0 := Elkies28.K28Q049.datum054.root
  root1 := Elkies28.K28Q049.datum055.root
  root2 := Elkies28.K28Q049.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37071, by decide⟩ ⟨37072, by decide⟩ ⟨37073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139834) = [(37071, 2), (37072, 2), (37073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum054 (mem185 Elkies28.K28Q049.datum054 hm0) ⟨37071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum055 (mem185 Elkies28.K28Q049.datum055 hm1) ⟨37072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum056 (mem185 Elkies28.K28Q049.datum056 hm2) ⟨37073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139834

namespace Row139835
local instance : Fact (Nat.Prime 442633) := ⟨Elkies28.K28Q049.datum058.prime⟩
noncomputable def split : SplitData 442633 where
  t0 := Elkies28.K28Q049.datum058.translatedRoot
  t1 := Elkies28.K28Q049.datum059.translatedRoot
  t2 := Elkies28.K28Q049.datum060.translatedRoot
  exponent := Elkies28.K28Q049.datum058.exponent
  root0 := Elkies28.K28Q049.datum058.root
  root1 := Elkies28.K28Q049.datum059.root
  root2 := Elkies28.K28Q049.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37075, by decide⟩ ⟨37076, by decide⟩ ⟨37077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139835) = [(37075, 2), (37076, 2), (37077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum058 (mem185 Elkies28.K28Q049.datum058 hm0) ⟨37075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum059 (mem185 Elkies28.K28Q049.datum059 hm1) ⟨37076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum060 (mem185 Elkies28.K28Q049.datum060 hm2) ⟨37077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139835

namespace Row139836
local instance : Fact (Nat.Prime 442691) := ⟨Elkies28.K28Q049.datum061.prime⟩
noncomputable def split : SplitData 442691 where
  t0 := Elkies28.K28Q049.datum061.translatedRoot
  t1 := Elkies28.K28Q049.datum062.translatedRoot
  t2 := Elkies28.K28Q049.datum063.translatedRoot
  exponent := Elkies28.K28Q049.datum061.exponent
  root0 := Elkies28.K28Q049.datum061.root
  root1 := Elkies28.K28Q049.datum062.root
  root2 := Elkies28.K28Q049.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37078, by decide⟩ ⟨37079, by decide⟩ ⟨37080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139836) = [(37078, 2), (37079, 2), (37080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum061 (mem185 Elkies28.K28Q049.datum061 hm0) ⟨37078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum062 (mem185 Elkies28.K28Q049.datum062 hm1) ⟨37079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum063 (mem185 Elkies28.K28Q049.datum063 hm2) ⟨37080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139836

namespace Row139837
local instance : Fact (Nat.Prime 442699) := ⟨Elkies28.K28Q049.datum064.prime⟩
noncomputable def split : SplitData 442699 where
  t0 := Elkies28.K28Q049.datum064.translatedRoot
  t1 := Elkies28.K28Q049.datum065.translatedRoot
  t2 := Elkies28.K28Q049.datum066.translatedRoot
  exponent := Elkies28.K28Q049.datum064.exponent
  root0 := Elkies28.K28Q049.datum064.root
  root1 := Elkies28.K28Q049.datum065.root
  root2 := Elkies28.K28Q049.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37081, by decide⟩ ⟨37082, by decide⟩ ⟨37083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139837) = [(37081, 2), (37082, 2), (37083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum064 (mem185 Elkies28.K28Q049.datum064 hm0) ⟨37081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum065 (mem185 Elkies28.K28Q049.datum065 hm1) ⟨37082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum066 (mem185 Elkies28.K28Q049.datum066 hm2) ⟨37083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139837

namespace Row139838
local instance : Fact (Nat.Prime 442817) := ⟨Elkies28.K28Q049.datum075.prime⟩
noncomputable def split : SplitData 442817 where
  t0 := Elkies28.K28Q049.datum075.translatedRoot
  t1 := Elkies28.K28Q049.datum076.translatedRoot
  t2 := Elkies28.K28Q049.datum077.translatedRoot
  exponent := Elkies28.K28Q049.datum075.exponent
  root0 := Elkies28.K28Q049.datum075.root
  root1 := Elkies28.K28Q049.datum076.root
  root2 := Elkies28.K28Q049.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37092, by decide⟩ ⟨37093, by decide⟩ ⟨37094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139838) = [(37092, 2), (37093, 2), (37094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum075 (mem185 Elkies28.K28Q049.datum075 hm0) ⟨37092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum076 (mem185 Elkies28.K28Q049.datum076 hm1) ⟨37093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum077 (mem185 Elkies28.K28Q049.datum077 hm2) ⟨37094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139838

namespace Row139839
local instance : Fact (Nat.Prime 442837) := ⟨Elkies28.K28Q049.datum081.prime⟩
noncomputable def split : SplitData 442837 where
  t0 := Elkies28.K28Q049.datum081.translatedRoot
  t1 := Elkies28.K28Q049.datum082.translatedRoot
  t2 := Elkies28.K28Q049.datum083.translatedRoot
  exponent := Elkies28.K28Q049.datum081.exponent
  root0 := Elkies28.K28Q049.datum081.root
  root1 := Elkies28.K28Q049.datum082.root
  root2 := Elkies28.K28Q049.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37098, by decide⟩ ⟨37099, by decide⟩ ⟨37100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139839) = [(37098, 2), (37099, 2), (37100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum081 (mem185 Elkies28.K28Q049.datum081 hm0) ⟨37098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum082 (mem185 Elkies28.K28Q049.datum082 hm1) ⟨37099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum083 (mem185 Elkies28.K28Q049.datum083 hm2) ⟨37100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139839

namespace Row139840
local instance : Fact (Nat.Prime 443129) := ⟨Elkies28.K28Q049.datum100.prime⟩
noncomputable def split : SplitData 443129 where
  t0 := Elkies28.K28Q049.datum100.translatedRoot
  t1 := Elkies28.K28Q049.datum101.translatedRoot
  t2 := Elkies28.K28Q049.datum102.translatedRoot
  exponent := Elkies28.K28Q049.datum100.exponent
  root0 := Elkies28.K28Q049.datum100.root
  root1 := Elkies28.K28Q049.datum101.root
  root2 := Elkies28.K28Q049.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37117, by decide⟩ ⟨37118, by decide⟩ ⟨37119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139840) = [(37117, 2), (37118, 2), (37119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum100 (mem185 Elkies28.K28Q049.datum100 hm0) ⟨37117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum101 (mem185 Elkies28.K28Q049.datum101 hm1) ⟨37118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum102 (mem185 Elkies28.K28Q049.datum102 hm2) ⟨37119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139840

namespace Row139841
local instance : Fact (Nat.Prime 443147) := ⟨Elkies28.K28Q049.datum103.prime⟩
noncomputable def split : SplitData 443147 where
  t0 := Elkies28.K28Q049.datum103.translatedRoot
  t1 := Elkies28.K28Q049.datum104.translatedRoot
  t2 := Elkies28.K28Q049.datum105.translatedRoot
  exponent := Elkies28.K28Q049.datum103.exponent
  root0 := Elkies28.K28Q049.datum103.root
  root1 := Elkies28.K28Q049.datum104.root
  root2 := Elkies28.K28Q049.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37120, by decide⟩ ⟨37121, by decide⟩ ⟨37122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139841) = [(37120, 2), (37121, 2), (37122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum103 (mem185 Elkies28.K28Q049.datum103 hm0) ⟨37120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum104 (mem185 Elkies28.K28Q049.datum104 hm1) ⟨37121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum105 (mem185 Elkies28.K28Q049.datum105 hm2) ⟨37122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139841

namespace Row139842
local instance : Fact (Nat.Prime 443159) := ⟨Elkies28.K28Q049.datum106.prime⟩
noncomputable def split : SplitData 443159 where
  t0 := Elkies28.K28Q049.datum106.translatedRoot
  t1 := Elkies28.K28Q049.datum107.translatedRoot
  t2 := Elkies28.K28Q049.datum108.translatedRoot
  exponent := Elkies28.K28Q049.datum106.exponent
  root0 := Elkies28.K28Q049.datum106.root
  root1 := Elkies28.K28Q049.datum107.root
  root2 := Elkies28.K28Q049.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37123, by decide⟩ ⟨37124, by decide⟩ ⟨37125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139842) = [(37123, 2), (37124, 2), (37125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum106 (mem185 Elkies28.K28Q049.datum106 hm0) ⟨37123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum107 (mem185 Elkies28.K28Q049.datum107 hm1) ⟨37124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum108 (mem185 Elkies28.K28Q049.datum108 hm2) ⟨37125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139842

namespace Row139843
local instance : Fact (Nat.Prime 443293) := ⟨Elkies28.K28Q049.datum118.prime⟩
noncomputable def split : SplitData 443293 where
  t0 := Elkies28.K28Q049.datum118.translatedRoot
  t1 := Elkies28.K28Q049.datum119.translatedRoot
  t2 := Elkies28.K28Q049.datum120.translatedRoot
  exponent := Elkies28.K28Q049.datum118.exponent
  root0 := Elkies28.K28Q049.datum118.root
  root1 := Elkies28.K28Q049.datum119.root
  root2 := Elkies28.K28Q049.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37135, by decide⟩ ⟨37136, by decide⟩ ⟨37137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139843) = [(37135, 2), (37136, 2), (37137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum118 (mem185 Elkies28.K28Q049.datum118 hm0) ⟨37135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum119 (mem185 Elkies28.K28Q049.datum119 hm1) ⟨37136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum120 (mem185 Elkies28.K28Q049.datum120 hm2) ⟨37137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139843

namespace Row139844
local instance : Fact (Nat.Prime 443341) := ⟨Elkies28.K28Q049.datum121.prime⟩
noncomputable def split : SplitData 443341 where
  t0 := Elkies28.K28Q049.datum121.translatedRoot
  t1 := Elkies28.K28Q049.datum122.translatedRoot
  t2 := Elkies28.K28Q049.datum123.translatedRoot
  exponent := Elkies28.K28Q049.datum121.exponent
  root0 := Elkies28.K28Q049.datum121.root
  root1 := Elkies28.K28Q049.datum122.root
  root2 := Elkies28.K28Q049.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37138, by decide⟩ ⟨37139, by decide⟩ ⟨37140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139844) = [(37138, 2), (37139, 2), (37140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum121 (mem185 Elkies28.K28Q049.datum121 hm0) ⟨37138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum122 (mem185 Elkies28.K28Q049.datum122 hm1) ⟨37139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum123 (mem185 Elkies28.K28Q049.datum123 hm2) ⟨37140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139844

namespace Row139845
local instance : Fact (Nat.Prime 443363) := ⟨Elkies28.K28Q049.datum126.prime⟩
noncomputable def split : SplitData 443363 where
  t0 := Elkies28.K28Q049.datum126.translatedRoot
  t1 := Elkies28.K28Q049.datum127.translatedRoot
  t2 := Elkies28.K28Q049.datum128.translatedRoot
  exponent := Elkies28.K28Q049.datum126.exponent
  root0 := Elkies28.K28Q049.datum126.root
  root1 := Elkies28.K28Q049.datum127.root
  root2 := Elkies28.K28Q049.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37143, by decide⟩ ⟨37144, by decide⟩ ⟨37145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139845) = [(37143, 2), (37144, 2), (37145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum126 (mem185 Elkies28.K28Q049.datum126 hm0) ⟨37143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum127 (mem185 Elkies28.K28Q049.datum127 hm1) ⟨37144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum128 (mem185 Elkies28.K28Q049.datum128 hm2) ⟨37145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139845

namespace Row139846
local instance : Fact (Nat.Prime 443407) := ⟨Elkies28.K28Q049.datum131.prime⟩
noncomputable def split : SplitData 443407 where
  t0 := Elkies28.K28Q049.datum131.translatedRoot
  t1 := Elkies28.K28Q049.datum132.translatedRoot
  t2 := Elkies28.K28Q049.datum133.translatedRoot
  exponent := Elkies28.K28Q049.datum131.exponent
  root0 := Elkies28.K28Q049.datum131.root
  root1 := Elkies28.K28Q049.datum132.root
  root2 := Elkies28.K28Q049.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37148, by decide⟩ ⟨37149, by decide⟩ ⟨37150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139846) = [(37148, 2), (37149, 2), (37150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum131 (mem185 Elkies28.K28Q049.datum131 hm0) ⟨37148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum132 (mem185 Elkies28.K28Q049.datum132 hm1) ⟨37149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum133 (mem185 Elkies28.K28Q049.datum133 hm2) ⟨37150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139846

namespace Row139847
local instance : Fact (Nat.Prime 443561) := ⟨Elkies28.K28Q049.datum144.prime⟩
noncomputable def split : SplitData 443561 where
  t0 := Elkies28.K28Q049.datum144.translatedRoot
  t1 := Elkies28.K28Q049.datum145.translatedRoot
  t2 := Elkies28.K28Q049.datum146.translatedRoot
  exponent := Elkies28.K28Q049.datum144.exponent
  root0 := Elkies28.K28Q049.datum144.root
  root1 := Elkies28.K28Q049.datum145.root
  root2 := Elkies28.K28Q049.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨37161, by decide⟩ ⟨37162, by decide⟩ ⟨37163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139847) = [(37161, 2), (37162, 2), (37163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ Elkies28.K28C185.rawData := by simp [Elkies28.K28C185.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q049.datum144 (mem185 Elkies28.K28Q049.datum144 hm0) ⟨37161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum145 (mem185 Elkies28.K28Q049.datum145 hm1) ⟨37162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q049.datum146 (mem185 Elkies28.K28Q049.datum146 hm2) ⟨37163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139847

def part000 : List (Fin 149155) := [rowFin 139748, rowFin 139749, rowFin 139750, rowFin 139751, rowFin 139752, rowFin 139753, rowFin 139754, rowFin 139755, rowFin 139756, rowFin 139757]

def part001 : List (Fin 149155) := [rowFin 139758, rowFin 139759, rowFin 139760, rowFin 139761, rowFin 139762, rowFin 139763, rowFin 139764, rowFin 139765, rowFin 139766, rowFin 139767]

def part002 : List (Fin 149155) := [rowFin 139768, rowFin 139769, rowFin 139770, rowFin 139771, rowFin 139772, rowFin 139773, rowFin 139774, rowFin 139775, rowFin 139776, rowFin 139777]

def part003 : List (Fin 149155) := [rowFin 139778, rowFin 139779, rowFin 139780, rowFin 139781, rowFin 139782, rowFin 139783, rowFin 139784, rowFin 139785, rowFin 139786, rowFin 139787]

def part004 : List (Fin 149155) := [rowFin 139788, rowFin 139789, rowFin 139790, rowFin 139791, rowFin 139792, rowFin 139793, rowFin 139794, rowFin 139795, rowFin 139796, rowFin 139797]

def part005 : List (Fin 149155) := [rowFin 139798, rowFin 139799, rowFin 139800, rowFin 139801, rowFin 139802, rowFin 139803, rowFin 139804, rowFin 139805, rowFin 139806, rowFin 139807]

def part006 : List (Fin 149155) := [rowFin 139808, rowFin 139809, rowFin 139810, rowFin 139811, rowFin 139812, rowFin 139813, rowFin 139814, rowFin 139815, rowFin 139816, rowFin 139817]

def part007 : List (Fin 149155) := [rowFin 139818, rowFin 139819, rowFin 139820, rowFin 139821, rowFin 139822, rowFin 139823, rowFin 139824, rowFin 139825, rowFin 139826, rowFin 139827]

def part008 : List (Fin 149155) := [rowFin 139828, rowFin 139829, rowFin 139830, rowFin 139831, rowFin 139832, rowFin 139833, rowFin 139834, rowFin 139835, rowFin 139836, rowFin 139837]

def part009 : List (Fin 149155) := [rowFin 139838, rowFin 139839, rowFin 139840, rowFin 139841, rowFin 139842, rowFin 139843, rowFin 139844, rowFin 139845, rowFin 139846, rowFin 139847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139748.done (And.intro Row139749.done (And.intro Row139750.done (And.intro Row139751.done (And.intro Row139752.done (And.intro Row139753.done (And.intro Row139754.done (And.intro Row139755.done (And.intro Row139756.done (Row139757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139758.done (And.intro Row139759.done (And.intro Row139760.done (And.intro Row139761.done (And.intro Row139762.done (And.intro Row139763.done (And.intro Row139764.done (And.intro Row139765.done (And.intro Row139766.done (Row139767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139768.done (And.intro Row139769.done (And.intro Row139770.done (And.intro Row139771.done (And.intro Row139772.done (And.intro Row139773.done (And.intro Row139774.done (And.intro Row139775.done (And.intro Row139776.done (Row139777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139778.done (And.intro Row139779.done (And.intro Row139780.done (And.intro Row139781.done (And.intro Row139782.done (And.intro Row139783.done (And.intro Row139784.done (And.intro Row139785.done (And.intro Row139786.done (Row139787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139788.done (And.intro Row139789.done (And.intro Row139790.done (And.intro Row139791.done (And.intro Row139792.done (And.intro Row139793.done (And.intro Row139794.done (And.intro Row139795.done (And.intro Row139796.done (Row139797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139798.done (And.intro Row139799.done (And.intro Row139800.done (And.intro Row139801.done (And.intro Row139802.done (And.intro Row139803.done (And.intro Row139804.done (And.intro Row139805.done (And.intro Row139806.done (Row139807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139808.done (And.intro Row139809.done (And.intro Row139810.done (And.intro Row139811.done (And.intro Row139812.done (And.intro Row139813.done (And.intro Row139814.done (And.intro Row139815.done (And.intro Row139816.done (Row139817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139818.done (And.intro Row139819.done (And.intro Row139820.done (And.intro Row139821.done (And.intro Row139822.done (And.intro Row139823.done (And.intro Row139824.done (And.intro Row139825.done (And.intro Row139826.done (Row139827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139828.done (And.intro Row139829.done (And.intro Row139830.done (And.intro Row139831.done (And.intro Row139832.done (And.intro Row139833.done (And.intro Row139834.done (And.intro Row139835.done (And.intro Row139836.done (Row139837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139838.done (And.intro Row139839.done (And.intro Row139840.done (And.intro Row139841.done (And.intro Row139842.done (And.intro Row139843.done (And.intro Row139844.done (And.intro Row139845.done (And.intro Row139846.done (Row139847.done)))))))))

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
end Elkies28.ScalarShards.G062
